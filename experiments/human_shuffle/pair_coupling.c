/* Distance from uniform of clumpy riffles of one pile, bounded by coupling.
 *
 *   pair_coupling n s stop most     prints a line of bounds after 1, 2, ... passes until all of them are <= stop
 *
 * The first bound is on TV.  Every line "place weight place weight ..." of the input, n pairs, adds one: the sum over i of the weight of
 * the i-th place times the mean of V over it and the places before it.
 *
 * The next letter of a word equals the last one with probability s.  Follow the inverse riffle.  V[p][q] bounds the distance after r
 * passes between two decks that differ by exchanging the cards in places p < q.  One more pass (proof: clumpy-coupling.md):
 *   same word: they differ by exchanging the places the two cards' places go to;
 *   exchange:  if the letters at p and q differ, exchange them in the second word.  This is allowed on the common part of the two
 *              words' probabilities.  Then the decks differ by q - p - 1 exchanges of neighbours, none if q = p + 1.
 * V obeys the triangle inequality through chains of exchanges, and a uniform order is a product of random ones.
 * Every number is a sum of products of numbers >= 0; the caller adds a margin for rounding. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX 64
static double N[2][MAX][MAX + 1], J[2][2][MAX][MAX + 1]; /* [first letter]([last])[letters after / between][zeros among them] */
static double V[MAX][MAX], W[MAX][MAX], sum[MAX + 1];
static double common[5][5], excess[5][5]; /* [neighbours][of them agreeing with 0 1]: least probability of 0 1 and 1 0, and the difference */
static int n;
static double s;

static double power(double x, int e) { return e ? x * power(x, e - 1) : 1; }
static double step(int a, int b) { return a == b ? s : 1 - s; }
static double min(double a, double b) { return a < b ? a : b; }

static void tables(void) {
    static double F[2][2][MAX][MAX + 1]; /* first, current letter */
    F[0][0][0][0] = F[1][1][0][0] = 1;
    for (int x = 0; x < 2; x++)
        for (int m = 0; m < n; m++)
            for (int z = 0; z <= m; z++)
                for (int a = 0; a < 2; a++) {
                    N[x][m][z] += F[x][a][m][z];
                    for (int b = 0; b < 2; b++) {
                        J[x][b][m][z] += step(a, b) * F[x][a][m][z];
                        if (m + 1 < n) F[x][b][m + 1][z + !b] += step(a, b) * F[x][a][m][z];
                    }
                }
    for (int T = 0; T < 5; T++)
        for (int e = 0; e <= T; e++) {
            double one = power(s, e) * power(1 - s, T - e), two = power(s, T - e) * power(1 - s, e);
            common[T][e] = min(one, two);
            excess[T][e] = 2 * e == T || s == .5 ? 0 : (one > two ? one - two : two - one) + 1e-15 * (one + two);
        }
}

static double pair(int p, int q) {
    int d = q - p, after = n - q - 1;
    double total = 0;
    for (int A = 0; A <= p; A++)
        for (int B = 0; B < d; B++)
            for (int C = 0; C <= after; C++) {
                int K = A + B + C, up = K + p - A;
                double same = J[0][0][d - 1][B] * N[0][p][A] * N[0][after][C] * V[A][A + B + 1]
                            + J[1][1][d - 1][B] * N[1][p][A] * N[1][after][C] * V[up][up + d - B];
                /* letters 0 1 and 1 0, with one more zero in all */
                double far[2] = {V[A][up + d - B], V[A + B][up + 1]};
                double chain = sum[A + B] - sum[A] + sum[up + d - B] - sum[up + 1];
                double swap = min(2 * chain, far[0] + far[1]);
                for (int u = 0; u < (p ? 2 : 1); u++)
                    for (int v = 0; v < (after ? 2 : 1); v++)
                        for (int a = 0; a < (d > 1 ? 2 : 1); a++)
                            for (int b = 0; b < (d > 2 ? 2 : 1); b++) {
                                int z, last = d > 2 ? b : a, T = 0, e = 0;
                                double w = 1;
                                if (p) {
                                    z = A - !u;
                                    if (z < 0) continue;
                                    w *= N[u][p - 1][z], T++, e += u == 0;
                                }
                                if (after) {
                                    z = C - !v;
                                    if (z < 0) continue;
                                    w *= N[v][after - 1][z], T++, e += v == 1;
                                }
                                if (d == 1) w *= 1 - s;
                                else {
                                    z = B - !a - (d > 2 && !b);
                                    if (z < 0) continue;
                                    w *= d > 2 ? J[a][b][d - 3][z] : z == 0;
                                    T += 2, e += (a == 0) + (last == 1);
                                }
                                if (w == 0) continue;
                                /* word 0 1 agrees with e of its T neighbours, word 1 0 with T - e */
                                same += w * (common[T][e] * swap + excess[T][e] * far[(2 * e > T) == (s < .5)]);
                            }
                total += same;
            }
    return total / 2;
}

static void triangle(void) {
    for (int again = 1; again;) {
        again = 0;
        for (int k = 0; k < n; k++)
            for (int p = 0; p < n; p++)
                for (int q = p + 1; q < n; q++) {
                    if (k == p || k == q) continue;
                    double a = V[p][k], b = V[k][q], x = a + b + min(a, b);
                    if (x < V[p][q] * (1 - 1e-9)) V[p][q] = V[q][p] = x, again = 1;
                }
    }
    for (int i = 0; i < n; i++) sum[i + 1] = i + 1 < n ? sum[i] + V[i][i + 1] : sum[i];
}

/* The card in place i goes to one of the places 0..i at random: by one exchange, or past its neighbours. */
static double insertion_bound(void) {
    double total = 0;
    for (int i = 1; i < n; i++) {
        double one = 0, many = 0;
        for (int j = 0; j < i; j++) {
            one += V[j][i];
            for (int k = j; k < i; k++) many += V[k][k + 1];
        }
        total += min(one, many) / (i + 1);
    }
    return total;
}

/* A four-cycle with side costs a,b,c,d and diagonal costs x,y in cyclic
 * order. Split along a diagonal and pay one more edge on each side,
 * or omit any one of the four sides. */
static double four(double a, double b, double c, double d, double x, double y) {
    double sides = min(min(a,b) + c + d, min(c,d) + a + b);
    return min(sides, min(x + min(a,b) + min(c,d), y + min(a,d) + min(b,c)));
}

/* Average the cost of a uniform cycle of each length. A cycle can be
 * broken into shorter cycles sharing one endpoint. Each shorter cycle
 * is uniform on distinct places, so expectations add without independence.
 * Use nested partial sums to keep each chain of additions short. */
static double cycle_bound(void) {
    double pair_sum = 0, triple_sum = 0, quad_sum = 0;
    for (int i = 0; i < n; i++) {
        double pairs = 0, triples = 0, quads = 0;
        for (int j = i + 1; j < n; j++) {
            double a = V[i][j], t = 0, q = 0;
            pairs += a;
            for (int k = j + 1; k < n; k++) {
                double b = V[j][k], x = V[i][k], u = 0;
                t += min(a+b, x+min(a,b));
                for (int l = k + 1; l < n; l++) {
                    double c = V[k][l], d = V[l][i], y = V[j][l];
                    /* Three cyclic orders up to reversal. */
                    u += four(a,b,c,d,x,y) + four(a,y,c,x,d,b) + four(x,b,y,d,a,c);
                }
                q += u;
            }
            triples += t;
            quads += q;
        }
        pair_sum += pairs;
        triple_sum += triples;
        quad_sum += quads;
    }
    int pairs = n*(n-1)/2, triples = pairs*(n-2)/3, quads = triples*(n-3)/4;
    double cost[5] = {0, 0, pair_sum / pairs, triples ? triple_sum / triples : 0,
                      quads ? quad_sum / (3*quads) : 0};
    double best[MAX] = {0}, total = 0;
    for (int k = 2; k <= n; k++) {
        best[k] = best[k-1] + cost[2];
        for (int h = 3; h <= 4 && h <= k; h++)
            best[k] = min(best[k], best[k-h+1] + cost[h]);
        total += best[k] / k;  /* mean number of k-cycles is 1/k */
    }
    return total;
}

/* Bounds that count an exchange only by the chance `weight` that later phases do not undo it. */
static double weighted(const int *place, const double *weight) {
    double total = 0;
    for (int i = 1; i < n; i++) {
        double one = 0;
        if (weight[i] == 0) continue;
        for (int j = 0; j < i; j++) one += V[place[j]][place[i]];
        total += weight[i] * one / (i + 1);
    }
    return total;
}

int main(int argc, char **argv) {
    if (argc != 5 || (n = atoi(argv[1])) < 2 || n >= MAX) return 1;
    s = atof(argv[2]);
    double stop = atof(argv[3]);
    int rules = 0, room = 0, *place = NULL, x;
    double *weight = NULL, y;
    for (int k = 0; scanf("%d %lf", &x, &y) == 2; k++) {
        if (k == room) {
            room = 2 * room + n;
            place = realloc(place, room * sizeof *place), weight = realloc(weight, room * sizeof *weight);
            if (!place || !weight) return 1;
        }
        if (x < 0 || x >= n) return 1;
        place[k] = x, weight[k] = y, rules = (k + 1) / n;
    }
    tables();
    for (int p = 0; p < n; p++)
        for (int q = 0; q < n; q++) V[p][q] = p != q;
    triangle();
    for (int r = atoi(argv[4]); r > 0; r--) {
#pragma omp parallel for schedule(dynamic, 1) num_threads(4)
        for (int p = 0; p < n; p++)
            for (int q = p + 1; q < n; q++) W[p][q] = min(1, pair(p, q));
        for (int p = 0; p < n; p++)
            for (int q = p + 1; q < n; q++) V[p][q] = V[q][p] = W[p][q];
        triangle();
        double worst = min(insertion_bound(), cycle_bound());
        printf("%.17g", worst);
        for (int k = 0; k < rules; k++) {
            double tv = weighted(place + k * n, weight + k * n);
            printf(" %.17g", tv);
            worst = tv > worst ? tv : worst;
        }
        printf("\n");
        if (worst <= stop) break;
    }
    return 0;
}
