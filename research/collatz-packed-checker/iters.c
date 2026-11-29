// Loop-iteration statistics for the packed checker: a batch runs until its slowest lane has dropped.
// old layout: lanes b + 4 i (i < 4096), b = 3 + 16384 t;   new layout: lanes r + 65536 i for survivor residues r.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int stop(uint64_t n, u128 *mx) { u128 x = n; int t = 0; while (x >= n) { x = (x & 1) ? (3 * x + 1) >> 1 : x >> 1; t++; if (x > *mx) *mx = x; } return t; }
static int dead16(uint64_t r) { uint64_t x = r; for (int j = 0; j <= 16; j++) { if (x < r) return 1; x = (x & 1) ? (3 * x + 1) / 2 : x / 2; } return 0; }
int main(void) {
    u128 mx = 0;
    // old layout, first 1024 batches (n < 2^24)
    double sumit = 0; int maxit = 0; long lanes = 0, steps = 0;
    for (int t = 0; t < 1024; t++) { int m = 0; for (int i = 0; i < 4096; i++) { int s = stop(3 + 16384ULL * t + 4ULL * i, &mx); steps += s; if (s > m) m = s; } int it = (m + 7) / 8; sumit += it; if (it > maxit) maxit = it; lanes += 4096; }
    printf("old layout (n < 2^24):   batches 1024, lanes %ld, avg stopping time %.1f, avg iterations per batch %.1f, max %d, lane-iterations %.0f M\n", lanes, (double)steps / lanes, sumit / 1024, maxit, sumit * 4096 / 1e6);
    // new layout
    for (int split = 0; split < 3; split++) {
        int sizes[3][8] = {{4096, 512, 0}, {1024, 1024, 1024, 1024, 512, 0}, {512, 512, 512, 512, 512, 512, 512, 512}};
        int nb = split == 0 ? 2 : split == 1 ? 5 : 9;
        double sum = 0, lanesum = 0; int nres = 0, mxit = 0; long tot = 0, st = 0; u128 mx2 = 0;
        for (uint64_t r = 3; r < 65536; r += 4) { if (dead16(r)) continue; nres++;
            uint64_t m0 = 0;
            for (int b = 0; b < nb; b++) { int sz = split == 2 ? 512 : sizes[split][b]; int m = 0;
                for (int i = 0; i < sz; i++) { int s = stop(r + 65536ULL * (m0 + i), &mx2); st += s; if (s > m) m = s; }
                int it = (m + 7) / 8; sum += it; lanesum += (double)it * sz; if (it > mxit) mxit = it; m0 += sz; tot += sz; } }
        printf("new layout, batch sizes %s: residues %d, lanes %ld, avg stopping time %.1f, avg iterations per batch %.1f, max %d, lane-iterations %.0f M, max value bits %d\n",
               split == 0 ? "4096+512" : split == 1 ? "4x1024+512" : "9x512", nres, tot, (double)st / tot, sum / (nres * nb), mxit, lanesum / 1e6,
               (int)(mx2 >> 64 ? 128 : 64 - __builtin_clzll((uint64_t)mx2)));
    }
    return 0;
}
