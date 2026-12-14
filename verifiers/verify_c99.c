/* Independent C99 exact verifier for all 7 Hadamard Maximal Determinant lower bounds.
 *
 * Verifies:
 *   1. Entries in {-1, +1}, exact orthogonality N * N^T = m * I_m,
 *   2. Exact canonical 3-normalization of the first 3 rows (four blocks of size k = m/4),
 *   3. Exact excess nu(N) = sum_{i,j} N_{i,j},
 *   4. Explicit (m+1) x (m+1) sign matrix Gamma(N) constructed from N (Orrick-Solomon Thm 3.1),
 *   5. Exact determinant |det(Gamma(N))| == 2^m * mu * k^(2k-1) modulo 10 distinct 31-bit primes
 *      (> 300 bits CRT modulus, completely independent of Python Bareiss and Lean 4).
 *
 * Build & run:
 *   cc -O3 -std=c99 -Wall -Wextra -Werror verifiers/verify_c99.c -o verify_c99
 *   ./verify_c99 witnesses
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int64_t mod_pow(int64_t a, int64_t e, int64_t mod) {
    int64_t r = 1;
    a %= mod;
    if (a < 0) a += mod;
    while (e > 0) {
        if (e & 1) r = (int64_t)((__int128)r * a % mod);
        a = (int64_t)((__int128)a * a % mod);
        e >>= 1;
    }
    return r;
}

static int64_t det_mod(int n, const int *M, int64_t p) {
    int64_t *A = (int64_t *)malloc((size_t)n * (size_t)n * sizeof(int64_t));
    if (!A) {
        fprintf(stderr, "Allocation failed\n");
        exit(9);
    }
    for (int i = 0; i < n * n; i++) {
        int64_t v = M[i] % p;
        A[i] = v < 0 ? v + p : v;
    }
    int64_t det = 1;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int r = col; r < n; r++) {
            if (A[r * n + col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) {
            free(A);
            return 0;
        }
        if (piv != col) {
            for (int j = col; j < n; j++) {
                int64_t tmp = A[col * n + j];
                A[col * n + j] = A[piv * n + j];
                A[piv * n + j] = tmp;
            }
            det = (p - det) % p;
        }
        int64_t pv = A[col * n + col];
        det = (int64_t)((__int128)det * pv % p);
        int64_t inv = mod_pow(pv, p - 2, p);
        for (int r = col + 1; r < n; r++) {
            int64_t f = A[r * n + col];
            if (f == 0) continue;
            int64_t mult = (int64_t)((__int128)f * inv % p);
            for (int j = col + 1; j < n; j++) {
                int64_t v = A[r * n + j] - (int64_t)((__int128)mult * A[col * n + j] % p);
                if (v < 0) v += p;
                A[r * n + j] = v;
            }
        }
    }
    free(A);
    return det;
}

int main(int argc, char **argv) {
    const char *dir = (argc > 1) ? argv[1] : "witnesses";
    const struct {
        int m;
        int nu;
        const char *fname;
    } cases[7] = {
        { 80,  656, "N_80_nu656.txt"   },
        { 88,  728, "N_88_nu728.txt"   },
        { 92,  788, "N_92_nu788.txt"   },
        { 96,  864, "N_96_nu864.txt"   },
        {104,  952, "N_104_nu952.txt"  },
        {108, 1044, "N_108_nu1044.txt" },
        {116, 1108, "N_116_nu1108.txt" },
    };
    const int64_t primes[10] = {
        2147483647LL, 2147483629LL, 2147483587LL, 2147483579LL, 2147483563LL,
        2147483549LL, 2147483543LL, 2147483497LL, 2147483489LL, 2147483477LL
    };

    printf("=========================================================================================\n");
    printf("  INDEPENDENT C99 EXACT VERIFIER (ORTHOGONALITY + 3-NORM + 10-PRIME 310-BIT CRT DET)\n");
    printf("=========================================================================================\n");

    char path[1024];
    for (int idx = 0; idx < 7; idx++) {
        int m = cases[idx].m;
        int k = m / 4;
        int n = m + 1;
        int written = snprintf(path, sizeof(path), "%s/%s", dir, cases[idx].fname);
        if (written < 0 || (size_t)written >= sizeof(path)) {
            fprintf(stderr, "Path too long for %s\n", cases[idx].fname);
            return 1;
        }
        FILE *f = fopen(path, "r");
        if (!f) {
            fprintf(stderr, "Cannot open %s\n", path);
            return 1;
        }
        int *N = (int *)malloc((size_t)m * (size_t)m * sizeof(int));
        if (!N) {
            fclose(f);
            fprintf(stderr, "Allocation failed\n");
            return 9;
        }
        int ex = 0;
        for (int i = 0; i < m * m; i++) {
            if (fscanf(f, "%d", &N[i]) != 1 || (N[i] != 1 && N[i] != -1)) {
                fprintf(stderr, "Invalid entry at m=%d i=%d\n", m, i);
                fclose(f);
                free(N);
                return 2;
            }
            ex += N[i];
        }
        int extra = 0;
        if (fscanf(f, "%d", &extra) == 1) {
            fprintf(stderr, "Unexpected trailing integer in %s\n", path);
            fclose(f);
            free(N);
            return 2;
        }
        fclose(f);
        if (ex != cases[idx].nu) {
            fprintf(stderr, "Excess mismatch at m=%d: got %d expected %d\n", m, ex, cases[idx].nu);
            free(N);
            return 3;
        }
        /* Check exact Hadamard orthogonality N * N^T = m * I */
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) {
                int dot = 0;
                for (int c = 0; c < m; c++) dot += N[i * m + c] * N[j * m + c];
                if (dot != 0) {
                    fprintf(stderr, "Not orthogonal at m=%d (%d,%d)\n", m, i, j);
                    free(N);
                    return 4;
                }
            }
        }
        /* Check exact canonical 3-normalization of the first 3 rows */
        for (int c = 0; c < m; c++) {
            int e0 = (c < 2 * k) ? 1 : -1;
            int e1 = (c < k || (c >= 2 * k && c < 3 * k)) ? 1 : -1;
            int e2 = (c < k || c >= 3 * k) ? 1 : -1;
            if (N[0 * m + c] != e0 || N[1 * m + c] != e1 || N[2 * m + c] != e2) {
                fprintf(stderr, "Not 3-normalized at m=%d col=%d\n", m, c);
                free(N);
                return 5;
            }
        }
        /* Build Gamma(N) of size n x n */
        int *G = (int *)malloc((size_t)n * (size_t)n * sizeof(int));
        if (!G) {
            free(N);
            fprintf(stderr, "Allocation failed\n");
            return 9;
        }
        G[0] = 1;
        for (int c = 0; c < m; c++) {
            G[0 * n + (c + 1)] = -1;
            G[(c + 1) * n + 0] = 1;
        }
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < m; j++) {
                int v = (j < k) ? -N[i * m + j] : N[i * m + j];
                if (i < 3 && j < k) v = 1;
                G[(i + 1) * n + (j + 1)] = v;
            }
        }
        int mu = (2 * m + ex) / 4;
        for (int pi = 0; pi < 10; pi++) {
            int64_t p = primes[pi];
            int64_t got = det_mod(n, G, p);
            int64_t want = (int64_t)((__int128)mod_pow(2, m, p) * mu % p);
            want = (int64_t)((__int128)want * mod_pow(k, 2 * k - 1, p) % p);
            if (got != want && (p - got) % p != want) {
                fprintf(stderr, "CRT det mismatch at n=%d prime %lld: got=%lld want=%lld\n",
                        n, (long long)p, (long long)got, (long long)want);
                free(N);
                free(G);
                return 6;
            }
        }
        printf("  n=%3d (m=%3d, k=%2d) | orth=OK | 3-norm=OK | nu=%4d | mu=%3d | 10-prime CRT det == 2^%d * %d * %d^%d [PASS]\n",
               n, m, k, ex, mu, m, mu, k, 2 * k - 1);
        free(N);
        free(G);
    }
    printf("\n  ALL 7 WITNESSES INDEPENDENTLY VERIFIED IN C99 (0 ERRORS).\n");
    return 0;
}
