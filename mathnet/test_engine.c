/* Tests for the rules in mathnet.txt, no window needed.
 *   gcc -O2 test_engine.c -o test_engine.exe && test_engine.exe
 * Every step of every sum is also worked out numerically: a rule that changes
 * the value of anything is wrong. */
#include "engine.c"
#include <time.h>
static int bads, checks;
static char *slurp(const char *f) { FILE *h = fopen(f, "rb"); char *s; long n; if (!h) return NULL; fseek(h, 0, SEEK_END); n = ftell(h); rewind(h); s = malloc(n + 1); s[fread(s, 1, n, h)] = 0; fclose(h); return s; }

static Known at[5];
static int differs(double a, double b) { return !isnan(a) && !isnan(b) && fabs(a - b) > 1e-6 * (1 + fabs(a)); }

/* run to the end; whole or single rules */
static char *run(const char *text, int whole, int show, long *n)
{
    Reader r;
    Term *t = read_term(&r, text, 0), *u;
    Kept *k, *k2;
    int c, i;
    Rule *q;
    double v;
    clock_t t0 = clock();
    char *s;
    *n = 0;
    if (!t) { s = malloc(200); snprintf(s, 200, "ERROR %s", r.err); return s; }
    k = keep(t);
    clear_arena(&work);
    v = value_of(k->t, at, 5);
    for (i = 0; i < 100000 && (u = step(k->t, whole, &c, &q)); i++) {
        double w = value_of(u, at, 5);
        if (fuel <= 0) { bads++; printf("OUT OF FUEL %s\n", text); break; }
        if (differs(v, w)) { char *a = text_of(k->t), *b = text_of(u); bads++; printf("WRONG in %s [%s]\n   %s = %g\n   %s = %g\n", text, c >= 0 ? concepts[c].name : "yours", a, v, b, w); break; }
        if (!isnan(w)) v = w;
        k2 = keep(u); drop(k); k = k2;
        if (show) { s = text_of(k->t); printf("     %-24s %s\n", c >= 0 ? concepts[c].name : "yours", s); free(s); }
        clear_arena(&work); *n += rulesUsed;
    }
    if (clock() - t0 > CLOCKS_PER_SEC) printf("SLOW %.1f s, %d steps, %ld rules: %s\n", (double)(clock() - t0) / CLOCKS_PER_SEC, i, *n, text);
    if (i == 100000) { bads++; printf("NEVER ENDS %s\n", text); }
    s = text_of(k->t); drop(k);
    clear_arena(&work);
    return s;
}
static void is(const char *text, const char *want)
{
    long n;
    char *a = run(text, 1, 0, &n), *b = run(text, n > 1200, 0, &n);   /* long sums only in big steps */
    checks++;
    if (strcmp(a, want)) { bads++; printf("FAIL %s\n   got  %s\n   want %s\n", text, a, want); }
    else if (strcmp(a, b)) { bads++; printf("STEP SIZE MATTERS %s\n   %s\n   %s\n", text, a, b); }
    free(a); free(b);
}
static int rnd(int n) { return rand() % n; }
static void random_poly(char *s, int d)
{
    char a[400], b[400];
    if (!d || rnd(5) == 0) { if (rnd(2)) sprintf(s, "%d", rnd(5)); else strcpy(s, rnd(2) ? "x" : "y"); return; }
    random_poly(a, d - 1); random_poly(b, d - 1);
    switch (rnd(5)) { case 0: case 1: sprintf(s, "(%s + %s)", a, b); break; case 2: sprintf(s, "(%s - %s)", a, b); break;
        case 3: sprintf(s, "(%s) * (%s)", a, b); break; default: sprintf(s, "(%s)^%d", a, rnd(3)); }
}
int main(int argc, char **argv)
{
    char *net = slurp("mathnet.txt"), s[4000], w[4000], *g;
    int i, j;
    long n;
    clock_t t0 = (setvbuf(stdout, NULL, _IONBF, 0), clock());
    static const char *nm[5] = { "x", "y", "z", "t", "a" };
    static const double val[5] = { 1.37, 0.61, 2.23, 0.77, 1.91 };
    if (!net || !load_net(net)) { printf("net: %s\n", netError); return 1; }
    for (i = 0; i < 5; i++) { at[i].name = op_id(nm[i]); at[i].v = val[i]; }
    if (argc > 1) { g = run(argv[1], argc < 3, 1, &n); printf("=> %s   (%ld rules)\n", g, n); return 0; }
    printf("%d ideas, %d rules\n", nconcepts, nrules);
    for (i = 0; i < nconcepts; i++) {
        printf("%2d %-26s level %d  from:", i, concepts[i].name, concepts[i].level);
        for (j = 0; j < concepts[i].ndeps; j++) printf(" %s;", concepts[concepts[i].deps[j]].name);
        g = run(concepts[i].trial, 1, 0, &n);
        printf("\n     %s => %s\n", concepts[i].trial, g);
        free(g);
        g = run(concepts[i].trial, 0, 0, &n); free(g);
    }
    for (i = -9; i <= 9; i++) for (j = -9; j <= 9; j++) {
        sprintf(s, "(%d) + (%d)", i, j); sprintf(w, "%d", i + j); is(s, w);
        sprintf(s, "(%d) * (%d)", i, j); sprintf(w, "%d", i * j); is(s, w);
        sprintf(s, "(%d) < (%d)", i, j); is(s, i < j ? "true" : "false");
        sprintf(s, "(%d) = (%d)", i, j); is(s, i == j ? "true" : "false");
        if (j) { int a = abs(i), b = abs(j), c, sg = (i < 0) != (j < 0) ? -1 : 1; while (b) { c = a % b; a = b; b = c; }
            sprintf(s, "(%d) / (%d)", i, j);
            if (abs(j) / a == 1) sprintf(w, "%d", sg * abs(i) / a); else sprintf(w, "%d / %d", sg * abs(i) / a, abs(j) / a);
            if (i) is(s, w); }
    }
    is("999 * 99", "98901"); is("(-2)^5", "-32"); is("2^10", "1024"); is("100 mod 7", "2"); is("gcd(1071, 462)", "21"); is("prime(91)", "false"); is("6!", "720"); is("fib(10)", "55");
    is("1/2 + 1/3 - 5/6", "0"); is("(2/3)^2", "4 / 9"); is("2^(-3)", "1 / 8"); is("1/0", "undefined"); is("sqrt(12)", "surd(12)"); is("sqrt(9/4)", "3 / 2");
    is("x - x", "0"); is("2x * 3x", "6 * x^2"); is("x + y + x + y", "2 * x + 2 * y"); is("x*y*x", "x^2 * y"); is("expand((2 + 3i) * (1 + i))", "5 * i - 1");
    is("(x + y)^2 = x^2 + 2x*y + y^2", "true"); is("(x + y)*(x - y) = x^2 - y^2", "true"); is("(x+1)^3 = x^3 + 3x^2 + 3x + 1", "true"); is("(x + 1)^2 = x^2 + 1", "(x + 1)^2 = x^2 + 1");
    is("x + 1 = 2", "x + 1 = 2"); is("0 = -0", "true"); is("[0] = -[0]", "true"); is("x = 0", "x = 0"); is("x + 1 = 1 + x", "true");
    is("[1 2; 3 4] * [5 6; 7 8]", "[19, 22; 43, 50]"); is("[1 2 3; 4 5 6] * [1 0; 0 1; 2 2]", "[7, 8; 16, 17]"); is("[1 2; 3 4] + [1 2 3; 4 5 6]", "[1, 2; 3, 4] + [1, 2, 3; 4, 5, 6]");
    is("transpose([1 2 3; 4 5 6])", "[1, 4; 2, 5; 3, 6]"); is("det([2 0 1; 1 3 2; 1 1 4])", "18"); is("inverse([2 1; 5 3]) * [2 1; 5 3]", "[1, 0; 0, 1]"); is("[1 1; 1 0]^10", "[89, 55; 55, 34]");
    is("solve([2 1; 1 3], [5; 10])", "[1; 3]"); is("[a b; c d] * [x; y]", "[a * x + b * y; c * x + d * y]"); is("[1 -2; -3 4] - [1 1; 1 1]", "[0, -3; -4, 3]"); is("[1/2 0; 0 1/2] * [2 4; 6 8]", "[1, 2; 3, 4]");
    is("(reflect . reflect)((x, y))", "(x, y)"); is("(reflect . reflect)((x, y)) = (x, y)", "true"); is("area(reflect(shape((1, 1), (2, 1), (2, 2), (1, 2))))", "1"); is("area(square((1, 1), 3))", "9"); is("distance((1, 1), (4, 5))", "5");
    is("(id . reflect)((2, 1))", "(-2, 1)"); is("turn(pi/2) * (1, 0)", "(0, 1)");
    is("derivative(x^3 + 2x, x)", "3 * x^2 + 2"); is("derivative(x^2 * y, x)", "2 * (x * y)"); is("derivative(derivative(x^4, x), x)", "12 * x^2"); is("derivative(sin(x)^2, x)", "2 * (cos(x) * sin(x))"); is("derivative(x -> x^2)", "x -> 2 * x"); is("derivative(x^2, x)", "2 * x");
    is("integral(x^2, x, 0, 3)", "9"); is("integral(x^2 + 1, x)", "x^3 / 3 + x"); is("derivative(integral(x^2 + x, x), x)", "x^2 + x"); is("integral(2x, x, 1, 4)", "15"); is("integral(x^2, x, 0, 1)", "1 / 3"); is("sum(k^2, k, 1, 5)", "55"); is("sum(k, k, 1, 100)", "5050");
    is("{1, 2, 3} union {3, 4}", "{1, 2, 3, 4}"); is("{1, 2, 3} intersect {2, 3, 4}", "{2, 3}"); is("4 in {1, 2}", "false"); is("x in {1, 2}", "x in {1, 2}"); is("count({1, 2} union {2, 3})", "3");
    is("(x -> y -> x)(y)", "y_1 -> y"); is("(f -> f(f(3)))(n -> n + 1)", "5"); is("((x, y) -> x + y)((3, 4))", "7"); is("true and (1 < 2 or false)", "true");
    /* any polynomial: every step keeps its value, and multiplying out proves itself */
    if (bads > 3) { printf("%d bad\n", bads); return 1; }
    srand(getenv("SEED") ? atoi(getenv("SEED")) : 7);
    for (i = 0; i < 1500; i++) { random_poly(s, 3); free(run(s, i & 1, 0, &n)); sprintf(w, "expand(%s)", s); free(run(w, 1, 0, &n)); sprintf(w, "(%s) = expand(%s)", s, s); is(w, "true"); if (bads > 8) break; }
    printf("%d checks, %d bad, %.1f s\n", checks, bads, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return bads != 0;
}
