#!/usr/bin/env python3
"""Census of non-Hamiltonian graphs by toughness, orders 3 to 11.

The graphs are generated up to isomorphism by geng of nauty 2.8.9 (B. D.
McKay and A. Piperno), compiled here with the hook nonham.c, which tests
every generated graph for a Hamiltonian cycle by exhaustive search and, if
there is none, computes its toughness exactly over all vertex subsets.

For 3 <= n <= 10 all connected graphs are generated. A disconnected graph
has toughness 0, so it never attains the maximum. For n = 11 only the
2-connected graphs of minimum degree at least 3 are generated: a graph of
toughness greater than 1 is 3-connected, since a separating set of at most
2 vertices leaves at least 2 components.

Usage:  python3 census.py -n NAUTY_DIR -b BUILD_DIR [-j JOBS] [-t FILE]
                          > census.out
NAUTY_DIR is the unpacked and configured source of nauty 2.8.9 in which
`make geng` has been run. The standard output is deterministic. The run
passes only if the four numbers of every order agree with EXPECTED and the
only non-Hamiltonian graph of toughness greater than 1 is one graph of order
10 with toughness 4/3 that is the Petersen graph, listed as one line
`W 4 3 <graph6>` with an exact graph6 encoding. The measured time and the
machine go to the file named by -t (default census-time.txt beside this
script), not to the standard output.
"""
# Standard Library
import argparse
import hashlib
import os
import pathlib
import platform
import re
import resource
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
OBJECTS = ('gtoolsW.o', 'nautyW1.o', 'nautilW1.o', 'naugraphW1.o',
           'schreier.o', 'naurng.o')
LINE = re.compile(r'S (\d+) total (\d+) nonham (\d+) best (\d+)/(\d+) '
                  r'count (\d+) above1 (\d+)')
PARTS = 6
# order: (connected graphs, non-Hamiltonian ones, largest toughness, number)
EXPECTED = {
    3: (2, 1, Fraction(1, 2), 1),
    4: (6, 3, Fraction(1, 2), 2),
    5: (21, 13, Fraction(2, 3), 2),
    6: (112, 64, Fraction(2, 3), 6),
    7: (853, 470, Fraction(1), 4),
    8: (11117, 4921, Fraction(1), 44),
    9: (261080, 83997, Fraction(1), 1103),
    10: (11716571, 2411453, Fraction(4, 3), 1),
}
EXPECTED_11 = (577050233, 878099, Fraction(1), 9374)


def decode(g6):
    """Adjacency bit masks of a graph6 string of order at most 62."""
    data = [ord(c) - 63 for c in g6]
    n = data[0]
    bits = [x >> (5 - i) & 1 for x in data[1:] for i in range(6)]
    pairs = [(u, v) for v in range(n) for u in range(v)]
    adj = [0] * n
    for (u, v), b in zip(pairs, bits):
        if b:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def valid_g6(g6, n):
    """An exact graph6 encoding of a graph of order n <= 62: the order
    character, ceil(n(n - 1)/12) printable payload characters and zero
    padding bits."""
    bits = n * (n - 1) // 2
    if (len(g6) != 1 + -(-bits // 6) or g6[0] != chr(63 + n)
            or any(not 63 <= ord(c) <= 126 for c in g6)):
        return False
    tail = [ord(c) - 63 for c in g6[1:]]
    return not tail or tail[-1] & ((1 << (6 * len(tail) - bits)) - 1) == 0


def is_petersen(g6):
    """Cubic of order 10, adjacent vertices without a common neighbor,
    non-adjacent ones with exactly one: this is the Petersen graph."""
    adj = decode(g6)
    return (len(adj) == 10
            and all(bin(a).count('1') == 3 for a in adj)
            and all(bin(adj[u] & adj[v]).count('1')
                    == 1 - (adj[u] >> v & 1)
                    for u in range(10) for v in range(u)))


def accept(n, hits):
    """The non-Hamiltonian graphs of toughness greater than 1 found at
    order n (Hamiltonian graphs are never listed): none, and
    at order 10 exactly the Petersen graph with toughness 4/3."""
    if n != 10:
        return not hits
    if len(hits) != 1:
        return False
    fields = hits[0].split(' ')
    return (len(fields) == 4 and fields[:3] == ['W', '4', '3']
            and valid_g6(fields[3], 10) and is_petersen(fields[3]))


def self_test():
    """The acceptance rule rejects a second graph above toughness 1, a
    wrong fraction, a malformed line and an inexact graph6 encoding."""
    petersen = 'W 4 3 ICOf@pSb?'
    return (accept(10, [petersen]) and not accept(10, [petersen,
                                                       'W 5 4 ICOf@pSb?'])
            and not accept(10, ['W 5 4 ICOf@pSb?'])
            and not accept(10, ['W 4 3 ICOf@pSb'])
            and not accept(10, ['W 4 3 ICOf@pSb?x'])
            and not accept(10, ['W 4 3 ICOf@pSb? x'])
            and not accept(10, ['W 4 3 ICOf@pSbA'])
            and not accept(11, ['W 6 5 J???????????'])
            and accept(9, []))


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def build(nauty, outdir):
    outdir.mkdir(parents=True, exist_ok=True)
    exe = outdir / 'gengnh'
    subprocess.run(
        ['cc', '-O3', '-march=native', '-w', '-I', str(nauty),
         '-DMAXN=WORDSIZE', '-DWORDSIZE=32', '-DOUTPROC=nh_out',
         '-DSUMMARY=nh_sum', '-o', str(exe), str(nauty / 'geng.c'),
         str(HERE / 'nonham.c')] + [str(nauty / o) for o in OBJECTS],
        check=True)
    return exe


def run(exe, args):
    text = subprocess.run([str(exe)] + args, check=True, text=True,
                          stdout=subprocess.PIPE).stdout
    m = LINE.search(text)
    if not m:
        raise SystemExit('FAIL: no summary line for %r' % (args,))
    n, total, nonham, num, den, count, above = map(int, m.groups())
    hits = [x for x in text.split('\n') if x.startswith('W ')]
    assert len(hits) == above
    return n, total, nonham, Fraction(num, den), count, hits


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-n', '--nauty', required=True, type=pathlib.Path,
                    help='source folder of nauty 2.8.9, after make geng')
    ap.add_argument('-b', '--build', required=True, type=pathlib.Path,
                    help='folder for the compiled program')
    ap.add_argument('-j', '--jobs', type=int, default=6,
                    help='parallel parts of the run for n = 11')
    ap.add_argument('-t', '--timing', type=pathlib.Path,
                    default=HERE / 'census-time.txt',
                    help='file for the measured time and the machine')
    a = ap.parse_args()
    exe = build(a.nauty, a.build)
    start = time.time()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    if not self_test():
        print('CENSUS CHECK: FAIL (acceptance self-test)')
        return 1
    print('geng.c sha256 %s' % sha(a.nauty / 'geng.c'))
    print('nonham.c sha256 %s' % sha(HERE / 'nonham.c'))
    ok = True
    for n in range(3, 11):
        _, total, nonham, best, count, hits = run(exe, ['-cq', str(n)])
        print('n = %d connected %d non-Hamiltonian %d Hamiltonian %d '
              'largest toughness %s attained by %d toughness above 1: %d'
              % (n, total, nonham, total - nonham, best, count, len(hits)))
        for h in hits:
            print('    ' + h)
        ok &= (total, nonham, best, count) == EXPECTED[n]
        ok &= accept(n, hits)
    with ThreadPoolExecutor(a.jobs) as pool:
        parts = list(pool.map(
            lambda r: run(exe, ['-Cq', '-d3', '11', '%d/%d' % (r, PARTS)]),
            range(PARTS)))
    total = sum(p[1] for p in parts)
    nonham = sum(p[2] for p in parts)
    best = max(p[3] for p in parts)
    count = sum(p[4] for p in parts if p[3] == best)
    above = sum(len(p[5]) for p in parts)
    hits11 = [h for p in parts for h in p[5]]
    print('n = 11 2-connected with minimum degree >= 3: %d non-Hamiltonian '
          '%d largest toughness %s attained by %d toughness above 1: %d'
          % (total, nonham, best, count, above))
    ok &= (total, nonham, best, count) == EXPECTED_11 and accept(11, hits11)
    for h in hits11:
        print('    ' + h)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (after.ru_utime + after.ru_stime
           - before.ru_utime - before.ru_stime)
    a.timing.write_text(
        'census run after compilation: wall time %.0f s, CPU time of the '
        'generator processes %.0f s, on %s %s with %d logical CPUs, %d '
        'parallel parts at order 11\n'
        % (time.time() - start, cpu, platform.system(), platform.machine(),
           os.cpu_count(), PARTS))
    if not ok:
        print('CENSUS CHECK: FAIL')
        return 1
    print('CENSUS CHECK: PASS')
    return 0


if __name__ == '__main__':
    sys.exit(main())
