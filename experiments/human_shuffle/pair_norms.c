/* Squared Frobenius norms of the kernels of 1, 2, ..., R riffles of S cards on unordered pairs
   of cards: even functions, then odd ones (a pair that turns over counts -1).

   usage: pair_norms S R        prints one line "r even odd" per r; behind two_sided.PAIR_NORMS */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int S, P, *at;
static double *b;                       /* b[n S + k] = C(n, k) / 2^n */

static int pair(int i, int j) { return at[i * S + j]; }

static void one_pass(double *even, double *odd) {
    for (int i = 0; i < S; i++) for (int j = i + 1; j < S; j++) {
        double *e = even + (long)pair(i, j) * P, *o = odd + (long)pair(i, j) * P;
        int m = j - i - 1, q = S - 1 - j;
        /* z, u, w heads above, between and below places i < j; heads take the top packet */
        for (int z = 0; z <= i; z++) for (int u = 0; u <= m; u++) for (int w = 0; w <= q; w++) {
            double p = b[i * S + z] * b[m * S + u] * b[q * S + w] / 4;
            int c[4] = {pair(z, z + 1 + u), pair(i + u + w, j + w), pair(z, j + w), pair(z + u, i + 1 + u + w)};
            for (int k = 0; k < 4; k++) { e[c[k]] += p; o[c[k]] += k == 3 ? -p : p; }
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    S = atoi(argv[1]);
    int R = atoi(argv[2]);
    P = S * (S - 1) / 2;
    at = malloc(sizeof *at * S * S);
    b = calloc(S * S, sizeof *b);
    for (int i = 0, k = 0; i < S; i++) for (int j = i + 1; j < S; j++) at[i * S + j] = k++;
    for (int n = 0; n < S; n++) for (int k = 0; k <= n; k++)
        b[n * S + k] = n ? ((k ? b[(n - 1) * S + k - 1] : 0) + (k < n ? b[(n - 1) * S + k] : 0)) / 2 : 1;
    size_t size = sizeof(double) * P * P;
    double *one[2] = {calloc(1, size), calloc(1, size)}, *norm = calloc(2 * (R + 1), sizeof *norm);
    one_pass(one[0], one[1]);
    #pragma omp parallel for
    for (int kind = 0; kind < 2; kind++) {
        double *now = malloc(size), *next = malloc(size);
        memcpy(now, one[kind], size);
        for (int r = 1; r <= R; r++) {
            if (r > 1) {
                memset(next, 0, size);
                for (long i = 0; i < P; i++) for (long k = 0; k < P; k++) {
                    double x = now[i * P + k], *to = next + i * P, *row = one[kind] + k * P;
                    if (x) for (long j = 0; j < P; j++) to[j] += x * row[j];
                }
                double *t = now; now = next; next = t;
            }
            for (long i = 0; i < P; i++) {          /* by rows, or rounding adds up to 1e-11 */
                double row = 0;
                for (long j = 0; j < P; j++) row += now[i * P + j] * now[i * P + j];
                norm[2 * r + kind] += row;
            }
        }
    }
    for (int r = 1; r <= R; r++) printf("%d %.17g %.17g\n", r, norm[2 * r], norm[2 * r + 1]);
    return 0;
}
