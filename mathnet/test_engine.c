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

/* a statement in a, b, c as eight answers, one bit for each case; -1 if it is not one */
static int cases(const Term *t)
{
    int a, b;
    if (t->op == O_TRUE && !t->n) return 255;
    if (t->op == O_FALSE && !t->n) return 0;
    if (is_sym(t)) return !strcmp(opName[t->op], "a") ? 0xF0 : !strcmp(opName[t->op], "b") ? 0xCC : !strcmp(opName[t->op], "c") ? 0xAA : -1;
    if (t->op == O_NOT && t->n == 1) return (a = cases(t->k[0])) < 0 ? -1 : 255 & ~a;
    if (t->n != 2 || (t->op != O_AND && t->op != O_OR && t->op != O_IMP)) return -1;
    a = cases(t->k[0]); b = cases(t->k[1]);
    if (a < 0 || b < 0) return -1;
    return t->op == O_AND ? a & b : t->op == O_OR ? a | b : (255 & ~a) | b;
}
static int cost(const Term *t)              /* letters and signs */
{
    if (t->op == O_TRUE || t->op == O_FALSE) return 0;
    return is_sym(t) ? 1 : t->n == 1 ? 1 + cost(t->k[0]) : 1 + cost(t->k[0]) + cost(t->k[1]);
}
static int least[256];                      /* the shortest way to write each of the 256 functions */
static void find_least(void)
{
    int i, j, n, go = 1;
    for (i = 0; i < 256; i++) least[i] = 99;
    least[0] = least[255] = 0; least[0xF0] = least[0xCC] = least[0xAA] = 1;
    while (go) for (go = i = 0; i < 256; i++) if (least[i] < 99) {
#define TRY(f, c) if ((c) < least[f]) { least[f] = c; go = 1; }
        n = 255 & ~i; TRY(n, least[i] + 1);
        for (j = 0; j < 256; j++) if (least[j] < 99 && i != 0 && i != 255 && j != 0 && j != 255) { TRY(i & j, least[i] + least[j] + 1); TRY(i | j, least[i] + least[j] + 1); TRY((255 & ~i) | j, least[i] + least[j] + 1); }
    }
}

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
        int c0 = cases(k->t), c1 = cases(u);
        if (!nmine && c0 >= 0 && c1 >= 0 && c0 != c1) { char *a = text_of(k->t), *b = text_of(u); bads++; printf("WRONG LOGIC %s\n   to %s\n", a, b); break; }
        if (nmine) v = NAN;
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
/* with rules of your own lying on the canvas, separated by | */
static void lay(const char *list)
{
    static Arena keepRules;
    char one[600];
    Arena *old = arena;
    int n;
    Reader r;
    nmine = 0;
    while (list && *list) {
        const char *net = strstr(list, "_i");
        n = (int)strcspn(list, "|"); memcpy(one, list, n); one[n] = 0; list += n + (list[n] == '|');
        while (n && one[n - 1] == ' ') one[--n] = 0;
        arena = &keepRules;
        { char *s = calloc(1, n + 1); Term *t; strcpy(s, one + strspn(one, " ")); t = read_term(&r, s, net != NULL); mine[nmine] = calloc(1, sizeof(Rule));
          if (!t || t->op != O_RULE) { bads++; printf("NOT A RULE %s: %s\n", s, r.err); } else if (make_rule(mine[nmine], t, NULL, 0, -2)) nmine++; }
        arena = old;
    }
}
static void with(const char *list, const char *text, const char *want) { lay(list); is(text, want); nmine = 0; }
/* reads, and what it writes reads back as the same thing */
static void same_again(const char *text, const char *want)
{
    Reader r;
    Term *t = read_term(&r, text, 0), *u;
    char *s = t ? text_of(t) : NULL;
    checks++;
    if (!s || strcmp(s, want)) { bads++; printf("READ AS %s\n   got  %s\n   want %s\n", text, s ? s : r.err, want); }
    else if (!(u = read_term(&r, s, 0)) || !same(t, u)) { bads++; printf("NOT THE SAME AGAIN %s\n   %s\n", s, u ? text_of(u) : r.err); }
}
static int rnd(int n);
/* random equations in x, at most squares once multiplied out */
static void random_side(char *s, int d, int deg)
{
    char a[300], b[300];
    int k;
    if (!d || rnd(5) == 0) { if (deg && rnd(3)) strcpy(s, "x"); else sprintf(s, "%d", rnd(9)); return; }
    switch (rnd(7)) {
    case 0: case 1: case 2: random_side(a, d - 1, deg); random_side(b, d - 1, deg); sprintf(s, "(%s + %s)", a, b); break;
    case 3: random_side(a, d - 1, deg); random_side(b, d - 1, deg); sprintf(s, "(%s - %s)", a, b); break;
    case 4: random_side(a, d - 1, deg); sprintf(s, "(%d * %s)", 1 + rnd(6), a); break;
    case 5: random_side(a, d - 1, deg); sprintf(s, "(%s / %d)", a, 1 + rnd(5)); break;
    default: k = deg / 2; random_side(a, d - 1, k); random_side(b, d - 1, deg - k); if (deg == 2 && rnd(3) == 0) sprintf(s, "(%s)^2", a); else sprintf(s, "(%s) * (%s)", a, b);
    }
}
static double gap(const Term *eq, double x) { Known k[3] = { { op_id("x"), 0 } }; k[0].v = x; return value_of(eq->k[0], k, 1) - value_of(eq->k[1], k, 1); }
static int roots_of(const Term *t, double *r, int *imaginary)       /* how many, or -1 if it is not a list of answers */
{
    int a, b;
    if (t->op == O_OR) { a = roots_of(t->k[0], r, imaginary); if (a < 0) return -1; b = roots_of(t->k[1], r + a, imaginary); return b < 0 ? -1 : a + b; }
    if (t->op != O_EQ || !is_sym(t->k[0]) || strcmp(opName[t->k[0]->op], "x")) return -1;
    r[0] = value_of(t->k[1], NULL, 0);
    if (isnan(r[0])) *imaginary = 1;
    return 1;
}
static void random_logic(char *s, int d)
{
    char a[900], b[900];
    if (!d || rnd(6) == 0) { strcpy(s, rnd(14) ? rnd(3) ? rnd(2) ? "a" : "b" : "c" : rnd(2) ? "true" : "false"); return; }
    random_logic(a, d - 1); random_logic(b, d - 1);
    switch (rnd(9)) { case 0: sprintf(s, "(not %s)", a); break; case 1: sprintf(s, "(%s implies %s)", a, b); break;
        case 2: case 3: case 4: case 5: sprintf(s, "(%s and %s)", a, b); break; default: sprintf(s, "(%s or %s)", a, b); }
}
static int rnd(int n) { return rand() % n; }
static void random_poly(char *s, int d)
{
    char a[400], b[400];
    if (!d || rnd(5) == 0) { if (rnd(2)) sprintf(s, "%d", rnd(5)); else strcpy(s, rnd(2) ? "x" : "y"); return; }
    random_poly(a, d - 1); random_poly(b, d - 1);
    switch (rnd(6)) { case 0: case 1: sprintf(s, "(%s + %s)", a, b); break; case 5: sprintf(s, "(%s) / %d", a, 1 + rnd(5)); break; case 2: sprintf(s, "(%s - %s)", a, b); break;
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
    if (argc > 2 && !strcmp(argv[1], "-r")) { lay(argv[2]); g = run(argv[3], 1, 1, &n); printf("=> %s   (%ld rules)\n", g, n); return 0; }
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
    for (i = 0; i < 3000; i++) {
        long long p = ((long long)rand() * 32768 + rand()) % (rnd(2) ? 1000000 : 1000), q = ((long long)rand() * 32768 + rand()) % (rnd(2) ? 1000000 : 300);
        sprintf(s, "%lld + %lld", p, q); sprintf(w, "%lld", p + q); is(s, w);
        sprintf(s, "%lld - %lld", p, q); sprintf(w, "%lld", p - q); is(s, w);
        sprintf(s, "%lld * %lld", p, q); sprintf(w, "%lld", p * q); is(s, w);
        sprintf(s, "%lld < %lld", p, q); is(s, p < q ? "true" : "false");
        if (q) { sprintf(s, "%lld mod %lld", p, q); sprintf(w, "%lld", p % q); is(s, w); sprintf(s, "%lld div %lld", p, q); sprintf(w, "%lld", p / q); is(s, w); }
        if (i % 10 == 0) { q %= 3000; sprintf(s, "sqrt(%lld)", q * q); sprintf(w, "%lld", q); is(s, w); }
        if (bads > 8) break;
    }
    is("12345 * 98765", "1219253925"); is("999 * 99", "98901"); is("(-2)^5", "-32"); is("2^10", "1024"); is("100 mod 7", "2"); is("gcd(1071, 462)", "21"); is("prime(91)", "false"); is("6!", "720"); is("fib(10)", "55");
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
    is("(x -> y -> x)(y)", "(y_1 -> y)"); is("(f -> f(f(3)))(n -> n + 1)", "5"); is("((x, y) -> x + y)((3, 4))", "7"); is("true and (1 < 2 or false)", "true");
    is("a and b or c", "a and b or c"); is("a and a", "a and a"); is("(a and b) or (a and c)", "a and b or a and c"); is("not (not a)", "not not a"); is("simplify(2x + 3x)", "5 * x"); is("simplify(a and a)", "a"); is("simplify(a and b and a)", "a and b"); is("simplify(a or (a and b))", "a"); is("simplify((a and b) or a)", "a"); is("simplify((a and b) or (a and not b) or c)", "a or c");
    is("simplify(a and not a)", "false"); is("simplify(a or not a)", "true"); is("simplify(a or (not a and b))", "a or b"); is("simplify((a and b) or (a and c))", "a and (b or c)"); is("(not (a and b)) = (not a or not b)", "true"); is("(a and b) = (a or b)", "(a and b) = (a or b)");
    is("follows({a, a implies b}, {b})", "true"); is("follows({a or b}, {a})", "false"); is("simplify(x < 3 and x < 3)", "x < 3"); is("simplify(P and (P or Q))", "P");
    is("table(a and b)", "[a, b, a and b; true, true, true; true, false, false; false, true, false; false, false, false]");
    /* signs are words, and your own rules win */
    with("truth(a) -> [true a false]", "truth(and)", "[false]"); with("truth(a) -> [true a false]", "truth(or)", "[true]"); with("truth(a) -> [true a false]", "truth(implies)", "[false]"); with("truth(a) -> true a false", "truth(and)", "false");
    with("5& -> 6", "5&", "6"); with("5& -> 6", "5&7", "6 7"); with("5& -> 6", "1 + 5 &", "7"); with("5& -> 6", "4&", "4 &"); with("5& -> 6 | a & b -> a + b", "5 & 1", "6 1"); 
    with("a & b -> a + b", "2 & 3 & 4", "9"); with("and -> or", "x and y", "x or y"); with("5 and -> 6", "5 and x", "6 * x"); with("a and b -> 7", "true and false", "7"); with("a <=> b -> a = b", "1 <=> 1", "true");
    with("f(a) -> 2 a 3", "[f(+) f(*) f(-) f(<) f(/) f(&)]", "[5, 6, -1, true, 2 / 3, 2 & 3]"); with("grid(a) -> [1 a 2; 3 a 4]", "grid(+)", "[3; 7]"); with("fold(a, x, y, z) -> a(a(x, y), z)", "fold(+, 1, 2, 3)", "6"); with("use(a) -> a(true)", "use(not)", "false");
    with("f(x) -> x + 1", "f(f(3))", "5"); with("twice(f(x)) -> f(f(x))", "twice(sin(y))", "sin(sin(y))"); with("x and y -> y", "true and (false and P)", "P");
    with("form(a) -> add(a, ?) | add(a, b) -> a + b", "form(3)", "add(3, ?)"); with("add(a, b) -> a + b", "add(1 + 1, ?)", "add(2, ?)"); is("(x -> x + x)(?)", "(x -> 2 * x)(?)"); is("1 + ?", "1 + ?"); is("[1 2] + [? 4]", "[1, 2] + [?, 4]");
    with("half(x) -> \\frac{x}{2}", "half(6)", "3"); with("pic(x) -> $\\frac{x}{2}$", "pic(1 + 2)", "$\\frac{x}{2}$(3)"); with("box(x) -> $\\boxed{x} + \\box$", "box(1 + 2)", "$\\boxed{x} + \\box$(3, ?)"); is("choose(5, 2)", "10"); is("choose(2, 5)", "0"); is("choose(?, 2)", "choose(?, 2)");
    lay("2 + 2 -> 5 | 5 -> 6"); { char *a_; for (i = 0; i < 5; i++) at[i].v = NAN; a_ = run("x * (2 + 2)", 1, 0, &n); checks++; if (strcmp(a_, "6 * x")) { bads++; printf("FAIL yours first: %s\n", a_); } for (i = 0; i < 5; i++) at[i].v = val[i]; nmine = 0; }
    same_again("and", "and"); same_again("5&", "5 &"); same_again("&5", "& 5"); same_again("truth(and)", "truth(and)"); same_again("5& -> 6", "5 & -> 6"); same_again("f(-, +, *, !, not)", "f(-, +, *, !, not)"); same_again("[true a false]", "[true, a, false]"); same_again("[true AND false]", "[true and false]");
    same_again("true and", "true and"); same_again("x and or y", "x and or y"); same_again("row + set", "row + set"); same_again("a && b", "a && b"); same_again("a & b = c", "a & b = c"); same_again("(5&) + 1", "(5 &) + 1"); same_again("[(5 &) 3]", "[(5 &), 3]"); same_again("6 7 x", "6 * (7 * x)");
    same_again("\\frac12 + \\frac{1}{3}", "1 / 2 + 1 / 3"); same_again("\\begin{bmatrix} 1 & 2 \\\\ 3 & 4 \\end{bmatrix}", "[1, 2; 3, 4]"); same_again("2\\pi \\cdot x", "2 * pi * x"); same_again("\\left\\| x \\right\\|", "$\\left\\| x \\right\\|$"); same_again("$x^2$(3)", "$x^2$(3)");
    same_again("norm(v) looks like \\left\\| v \\right\\|", "norm(v) looks like $\\left\\| v \\right\\|$"); same_again("a & b looks like $a \\otimes b$", "a & b looks like $a \\otimes b$"); same_again("f(?, 2)", "f(?, 2)"); same_again("$\\frac{?}{?}$(1, ?)", "$\\frac{?}{?}$(1, ?)");
    for (i = 0; i < 20000 && bads < 9; i++) {           /* any line with its brackets closed can be read, and written, and read again */
        static const char *bit[] = { "a", "x", "5", "12", "&", "and", "or", "not", "+", "-", "*", "/", "^", "=", "<", ">", "!", "?", "(", "[", "f(", " ", " ", " ", "&&", "->", "in", "true", "$x_?$", "\\pi", "\\frac{a}{2}", "when", "." };
        char close[40];
        int c = 0, m = 1 + rnd(9);
        Reader r;
        Term *t, *u;
        s[0] = 0;
        for (j = 0; j < m; j++) { const char *b = bit[rnd(33)]; if (!strcmp(b, "->") && c) continue; strcat(s, b); if (rnd(2)) strcat(s, " "); if (b[strlen(b) - 1] == '(') { close[c++] = ')'; strcat(s, "x"); } else if (*b == '[') { close[c++] = ']'; strcat(s, "x"); } }
        while (c) { s[strlen(s) + 1] = 0; s[strlen(s)] = close[--c]; }
        t = read_term(&r, s, 0); checks++;
        if (!t) { if (!strstr(s, "->") && !strstr(s, "..") && !strstr(s, "when") && s[strspn(s, " ")]) { bads++; printf("REFUSED %s: %s\n", s, r.err); } clear_arena(&work); continue; }
        g = text_of(t);
        if (!(u = read_term(&r, g, 0)) || !same(t, u)) { bads++; printf("NOT THE SAME AGAIN %s\n   %s\n   %s\n", s, g, u ? text_of(u) : r.err); }
        free(g);
        if (!(i % 10)) { Term *q = keep(t)->t; int by; Rule *w_; for (j = 0; j < 20 && q && size_of(q, 999) < 999; j++) q = step(q, 1, &by, &w_); }
        clear_arena(&work);
    }
    is("x/2 + x/3", "5 * x / 6"); is("x + 6 + 7/5", "x + 37 / 5"); is("(x + 1)/2 = x/2 + 1/2", "true"); is("y + x/2 - x/2", "y");
    is("solve(2x + 3 = 11, x)", "x = 4"); is("solve(5x + 2 = 2x + 11, x)", "x = 3"); is("solve(3(x + 1) = 2x, x)", "x = -3"); is("solve(x / 3 = 5, x)", "x = 15"); is("solve(6 / x = 2, x)", "x = 3"); is("solve(11 = 1 - 2x, x)", "x = -5");
    is("solve(x^2 - 5x + 6 = 0, x)", "x = 3 or x = 2"); is("solve(2x^2 + 3x - 2 = 0, x)", "x = 1 / 2 or x = -2"); is("solve(x^2 = 9, x)", "x = 3 or x = -3"); is("solve(x^2 = 2, x)", "x = surd(2) or x = -surd(2)"); is("solve(x^2 + 1 = 0, x)", "x = i or x = -i");
    is("solve((x - 1) * (x - 2) = 0, x)", "x = 1 or x = 2"); is("solve(a * x + b = c, x)", "x = (c - b) / a"); is("solve(a * x + b * x = c, x)", "x = c / (a + b)"); is("solve(x = x + 1, x)", "false"); is("solve((x + 1)^2 = x^2 + 2x + 1, x)", "true");
    is("solve(sqrt(x + 1) = 3, x)", "x = 8"); is("solve(exp(x) = 1, x)", "x = 0"); is("solve(x^2 + 2x + 1 = 0, x)", "x = -1"); is("solve(x + sin(x) = 0, x)", "unsolved(x + sin(x) = 0, x)"); is("solve(y = m * x + c, x)", "x = (y - c) / m");
    {
        int tried = 0, linear = 0, square = 0, none = 0, every = 0;
        Reader r;
        srand(getenv("SEED") ? atoi(getenv("SEED")) : 7);
        for (i = 0; i < 500 && bads < 9; i++) {
            char l1[600], l2[600];
            Term *eq, *u;
            double A, B, C, D, at_[8];
            int imag = 0, m;
            random_side(l1, 3, 2); random_side(l2, 2, 2);
            sprintf(w, "%s = %s", l1, l2); sprintf(s, "solve(%s, x)", w);
            eq = keep(read_term(&r, w, 0))->t;
            C = gap(eq, 0); A = (gap(eq, 1) + gap(eq, -1)) / 2 - C; B = (gap(eq, 1) - gap(eq, -1)) / 2; D = B * B - 4 * A * C;
            g = run(s, 1, 0, &n);
            if (n < 500 && i % 4 == 0) { char *one = run(s, 0, 0, &n); if (strcmp(g, one)) { bads++; printf("STEP SIZE MATTERS %s\n   %s\n   %s\n", s, g, one); } free(one); }
            u = read_term(&r, g, 0);
            checks++; tried++;
            m = roots_of(u, at_, &imag);
            if (fabs(A) < 1e-9 && fabs(B) < 1e-9) {
                if (strcmp(g, fabs(C) < 1e-9 ? "true" : "false")) { bads++; printf("WRONG ANSWER %s => %s\n", s, g); }
                if (fabs(C) < 1e-9) every++; else none++;
            } else if (m < 0) { bads++; printf("NOT SOLVED %s => %s\n", s, g); }
            else if (imag) { if (fabs(A) < 1e-9 || D > -1e-9 || m != 2) { bads++; printf("WRONG ANSWER %s => %s\n", s, g); } square++; }
            else {
                double lo = 1e99, hi = -1e99;
                for (j = 0; j < m; j++) { if (fabs(gap(eq, at_[j])) > 1e-6 * (1 + fabs(A) * at_[j] * at_[j] + fabs(B * at_[j]) + fabs(C))) { bads++; printf("WRONG ANSWER %s => %s\n", s, g); break; } if (at_[j] < lo) lo = at_[j]; if (at_[j] > hi) hi = at_[j]; }
                if (fabs(A) > 1e-9 && D > 1e-6 && hi - lo < 1e-7) { bads++; printf("ANSWER MISSING %s => %s\n", s, g); }
                if (fabs(A) > 1e-9) square++; else linear++;
            }
            free(g); clear_arena(&work);
        }
        printf("equations: %d tried, %d linear, %d with squares, %d true for every x, %d for none\n", tried, linear, square, every, none);
    }
    {
        int shortest = 0, all = 0, extra = 0, c0, was;
        Reader r;
        find_least();
        srand(getenv("SEED") ? atoi(getenv("SEED")) : 7);
        for (i = 0; i < 1500 && bads < 9; i++) {
            Term *t, *u;
            random_logic(w, 4); t = read_term(&r, w, 0); sprintf(s, "simplify(%s)", w); c0 = cases(t); was = cost(t);
            g = run(s, i & 1, 0, &n); u = read_term(&r, g, 0);
            checks++; all++;
            if (cases(u) != c0) { bads++; printf("WRONG LOGIC %s => %s\n", s, g); }
            if ((c0 == 0 || c0 == 255) && cost(u)) { bads++; printf("NOT SEEN TO BE CONSTANT %s => %s\n", s, g); }
            if (cost(u) > was) { bads++; printf("LONGER %s => %s\n", s, g); }
            if (cost(u) == least[c0]) shortest++; else { extra += cost(u) - least[c0]; if (getenv("SHOW")) printf("could be %d shorter: %s => %s\n", cost(u) - least[c0], s, g); }
            free(g); clear_arena(&work);
        }
        printf("logic: %d of %d as short as can be, %d signs too many in all\n", shortest, all, extra);
    }
    /* any polynomial: every step keeps its value, and multiplying out proves itself */
    if (bads > 3) { printf("%d bad\n", bads); return 1; }
    srand(getenv("SEED") ? atoi(getenv("SEED")) : 7);
    for (i = 0; i < 1500; i++) { random_poly(s, 3); free(run(s, i & 1, 0, &n)); sprintf(w, "expand(%s)", s); free(run(w, 1, 0, &n)); sprintf(w, "(%s) = expand(%s)", s, s); is(w, "true"); if (bads > 8) break; }
    /* rules added to the net come before the rest of it as well */
    {
        char *old = slurp("mathnet.txt"), *all = malloc(strlen(old) + 400);
        strcpy(all, old); strcat(all, "\n# mine\n\"Your own idea.\"\nfirst\nrule 5 & -> 6\n2 + 2 -> 5\nrule truth(a) -> [true, a, false]\nglue(a, b) looks like $a \\star b$\n");
        for (i = 0; i < 5; i++) at[i].v = NAN;
        if (!load_net(all)) { bads++; printf("FAIL net with more: %s\n", netError); }
        is("5 & 7", "6 7"); is("truth(and)", "[false]"); is("glue(1, 2)", "glue(1, 2)"); is("3 * 3", "9");
        nmine = 0; checks++; { char *v = NULL; Reader r; Term *t = read_term(&r, "x * (2 + 2)", 0); int c; Rule *q; t = step(t, 1, &c, &q); v = text_of(t); if (strcmp(v, "x * 5")) { bads++; printf("FAIL first: %s\n", v); } }
        free(old);
    }
    printf("%d checks, %d bad, %.1f s\n", checks, bads, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return bads != 0;
}
