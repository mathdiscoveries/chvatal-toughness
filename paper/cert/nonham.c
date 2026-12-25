/* Hook for nauty's geng (compile geng.c with -DOUTPROC=nh_out -DSUMMARY=nh_sum).
   For every generated graph: exhaustive Hamiltonian cycle test.  For each
   non-Hamiltonian graph: exact toughness by all vertex subsets.  Prints every
   non-Hamiltonian graph of toughness greater than 1 in graph6
   with its toughness, and a histogram summary. */
#include "gtools.h"
static unsigned long long total = 0, nonham = 0;
static int best_num = 0, best_den = 1;
static unsigned long long best_count = 0;
static unsigned long long above = 0;
static unsigned adj[16];
static int N;
static int ham_dfs(int v, unsigned left)
{
    unsigned c;
    if (left == 0) return (adj[v] & 1u) != 0;
    if ((adj[0] & left) == 0) return 0;
    c = adj[v] & left;
    while (c) {
        unsigned b = c & -c;
        c ^= b;
        if (ham_dfs(__builtin_ctz(b), left ^ b)) return 1;
    }
    return 0;
}
static int comps(unsigned rest)
{
    int k = 0;
    while (rest) {
        unsigned f = rest & -rest, seen = f;
        while (f) {
            unsigned b = f & -f;
            unsigned nb = adj[__builtin_ctz(b)] & rest & ~seen;
            f ^= b; f |= nb; seen |= nb;
        }
        rest &= ~seen; ++k;
    }
    return k;
}
void nh_out(FILE *f, graph *g, int n)
{
    int i, j, num = 1000, den = 1;
    unsigned s, all;
    N = n; ++total;
    for (i = 0; i < n; ++i) {
        setword w = g[i];
        adj[i] = 0;
        for (j = 0; j < n; ++j) if (w & bit[j]) adj[i] |= 1u << j;
    }
    all = (1u << n) - 1;
    if (ham_dfs(0, all ^ 1u)) return;
    ++nonham;
    for (s = 0; s < all; ++s) {
        int k = comps(all & ~s);
        if (k >= 2) {
            int c = __builtin_popcount(s);
            if (c * den < num * k) { num = c; den = k; }
        }
    }
    {
        long long d = (long long)num * best_den - (long long)best_num * den;
        if (d > 0) { best_num = num; best_den = den; best_count = 1; }
        else if (d == 0) ++best_count;
    }
    if (num > den) {
        ++above;
        printf("W %d %d %s", num, den, ntog6(g, 1, n));
    }
}
void nh_sum(nauty_counter *counts, double cpus)
{
    printf("S %d total %llu nonham %llu best %d/%d count %llu above1 %llu\n",
           N, total, nonham, best_num, best_den, best_count, above);
}
