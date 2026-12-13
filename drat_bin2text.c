/* Streaming binary-DRAT -> text DRUP converter (2026-12-13), for proofs too big to load into Python.
   Binary format: 'a' (0x61) or 'd' (0x64), then literals as unsigned LEB128 varints of 2*|v| + (v<0),
   terminated by 0. Output: "l1 l2 ... 0" or "d l1 ... 0", one per line.
   Usage: drat_bin2text IN OUT   (exit 0 on success, 2 on a malformed stream). */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: %s in out\n", argv[0]); return 1; }
    FILE *in = fopen(argv[1], "rb"), *out = fopen(argv[2], "w");
    if (!in || !out) { perror("open"); return 1; }
    static char ib[1 << 20], ob[1 << 20];
    setvbuf(in, ib, _IOFBF, sizeof ib); setvbuf(out, ob, _IOFBF, sizeof ob);
    int c; long long lines = 0;
    while ((c = getc(in)) != EOF) {
        if (c == 'd') fputs("d ", out); else if (c != 'a') { fprintf(stderr, "bad tag %d at line %lld\n", c, lines); return 2; }
        for (;;) {
            unsigned long long u = 0; int shift = 0, b;
            do { b = getc(in); if (b == EOF) { fprintf(stderr, "truncated at line %lld\n", lines); return 2; }
                 u |= (unsigned long long)(b & 0x7f) << shift; shift += 7; } while (b & 0x80);
            if (u == 0) { fputs("0\n", out); break; }
            long long lit = (long long)(u >> 1); if (u & 1) lit = -lit;
            fprintf(out, "%lld ", lit);
        }
        lines++;
    }
    fclose(out); fprintf(stderr, "converted %lld lines\n", lines); return 0;
}
