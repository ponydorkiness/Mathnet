/* engine.c - MathNet's rewriting engine. No windows, no mathematics.
 *
 * An object is a tree: an operation with parts. The only thing that ever
 * changes one is a rule, "left -> right". Everything mathematical is in
 * mathnet.txt; this file only knows how to read, match and rewrite.
 *
 * Built in, and nothing else:
 *   - a number n is short for S(S(...S(0))), so S(b) fits 5 with b = 4
 *   - tens(a, b) is how a number is written: 47 is tens(4, 7)
 *   - (x -> body)(input) puts the input in place of x
 *   - "..i" repeats a part over an index, which is how one rule fits every size
 *   - a sign such as + or and can stand alone, like any other word
 *   - ? is an empty box, and $...$ is a picture written in LaTeX
 *   - before(a, b): dictionary order, so that y x and x y can be written one way
 *   - kinds of thing a letter may stand for (natural, number, symbol, ...)
 */
#include <ctype.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct Term Term;
struct Term { int op, n; long long v; Term *k[]; };

/* ------------------------------------------------------------ operations */

enum { O_NUM, O_VAR, O_ELL, O_SEQ, O_ADD, O_SUB, O_MUL, O_DIV, O_POW, O_NEG, O_S,
       O_TUPLE, O_SET, O_MATRIX, O_ROW, O_FN, O_RULE, O_APPLY, O_COMP, O_EQ, O_LT, O_IN,
       O_UNION, O_INTER, O_AND, O_OR, O_NOT, O_IMP, O_MOD, O_QUOT, O_FACT, O_TRUE, O_FALSE, O_UNDEF, O_BEFORE, O_TENS, O_WORD, O_HOLE, O_TEX,
       O_FIRSTNAME };
#define MAXOPS 4096
static char *opName[MAXOPS] = { "number", "var", "..", "seq", "+", "-", "*", "/", "^", "neg", "S",
       "tuple", "set", "matrix", "row", "function", "rule", "apply", ".", "=", "<", "in",
       "union", "intersect", "and", "or", "not", "implies", "mod", "div", "factorial", "true", "false", "undefined", "before", "tens", "a word", "a box", "a picture" };
static int nops = O_FIRSTNAME;

static int op_id(const char *s)
{
    int i;
    for (i = O_ADD; i < nops; i++) if (!strcmp(opName[i], s)) return i;
    if (nops == MAXOPS) return O_UNDEF;
    opName[nops] = malloc(strlen(s) + 1);
    strcpy(opName[nops], s);
    return nops++;
}

/* a name as typed: "row" or "set" is not the thing the program calls that inside */
static int name_id(const char *s)
{
    int i = op_id(s);
    if (i >= O_FIRSTNAME || i == O_S || (i >= O_NOT && i <= O_TENS && i != O_IMP && i != O_MOD && i != O_QUOT)) return i;
    for (i = O_FIRSTNAME; i < nops; i++) if (!strcmp(opName[i], s)) return i;
    if (nops == MAXOPS) return O_UNDEF;
    opName[nops] = malloc(strlen(s) + 1);
    strcpy(opName[nops], s);
    return nops++;
}

static char **texts;                    /* the LaTeX of every picture */
static int ntexts;
static int text_id(const char *s, int n)
{
    int i;
    for (i = 0; i < ntexts; i++) if (!strncmp(texts[i], s, n) && !texts[i][n]) return i;
    if (!(ntexts & 63)) texts = realloc(texts, (ntexts + 64) * sizeof *texts);
    texts[ntexts] = malloc(n + 1); memcpy(texts[ntexts], s, n); texts[ntexts][n] = 0;
    return ntexts++;
}

static int sign_char(int c) { return c && !isalnum(c) && !strchr(" \t\r\n()[]{},;+-*/^.=<>!?$", c); }
static int is_sign(int op) { return op >= O_FIRSTNAME && (sign_char((unsigned char)opName[op][0]) || opName[op][0] == '>'); }     /* a sign nobody defined, like & */

/* ---------------------------------------------------------------- memory */

/* Terms never change once made. Working terms live in an arena that is thrown
 * away after each step; terms worth keeping are copied into one block. */
#define CHUNK (1 << 20)
typedef struct Chunk { struct Chunk *next; size_t used, size; double align; } Chunk;
typedef struct { Chunk *top; size_t total; } Arena;
static Arena work, *arena = &work;

static size_t a_size(size_t total) { return total < 2048 ? 2048 : total > CHUNK ? CHUNK : total; }       /* starts small, doubles */

static void *take(size_t n)
{
    Chunk *c = arena->top;
    void *p;
    n = (n + 7) & ~(size_t)7;
    if (!c || c->used + n > c->size) {
        size_t size = a_size(arena->total);
        if (size < n) size = n;
        c = malloc(sizeof *c + size);
        if (!c) { fprintf(stderr, "out of memory\n"); exit(1); }
        c->next = arena->top; c->used = 0; c->size = size;
        arena->top = c; arena->total += size;
    }
    p = (char *)(c + 1) + c->used;
    c->used += n;
    return p;
}

static void clear_arena(Arena *a)
{
    while (a->top) { Chunk *c = a->top; a->top = c->next; free(c); }
    a->total = 0;
}

static Term *raw(int op, int n)
{
    Term *t = take(sizeof *t + n * sizeof(Term *));
    t->op = op; t->n = n; t->v = 0;
    return t;
}

static Term *num(long long v) { Term *t = raw(O_NUM, 0); t->v = v; return t; }
static Term *sym(const char *s) { return raw(op_id(s), 0); }
static Term *mk1(int op, Term *a) { Term *t = raw(op, 1); t->k[0] = a; return t; }
static Term *mk2(int op, Term *a, Term *b) { Term *t = raw(op, 2); t->k[0] = a; t->k[1] = b; return t; }

static int size_of(const Term *t, int cap)      /* parts, counting no further than cap */
{
    int i, n = 1;
    for (i = 0; i < t->n && n < cap; i++) n += size_of(t->k[i], cap - n);
    return n;
}

typedef struct { int ref; Term *t; Arena mem, look; void *box; long id, stamp; } Kept;    /* box, look: how it is drawn */

static Term *copy(const Term *t)
{
    Term *c = raw(t->op, t->n);
    int i;
    c->v = t->v;
    for (i = 0; i < t->n; i++) c->k[i] = copy(t->k[i]);
    return c;
}

static size_t bytes_of(const Term *t)
{
    size_t n = sizeof *t + t->n * sizeof(Term *) + 8;
    int i;
    for (i = 0; i < t->n; i++) n += bytes_of(t->k[i]);
    return n;
}

static Kept *keep(const Term *t)
{
    Kept *k = calloc(1, sizeof *k);
    Arena *old = arena;
    size_t n = bytes_of(t);
    static long serial;
    k->ref = 1; k->id = ++serial;
    k->mem.top = malloc(sizeof(Chunk) + n);
    k->mem.top->next = NULL; k->mem.top->used = 0; k->mem.top->size = n;
    arena = &k->mem;
    k->t = copy(t);
    arena = old;
    return k;
}

static Kept *again(Kept *k) { k->ref++; return k; }
static void drop(Kept *k) { if (k && !--k->ref) { clear_arena(&k->mem); clear_arena(&k->look); free(k); } }

static int same(const Term *a, const Term *b)
{
    int i;
    if (a == b) return 1;
    if (a->op != b->op || a->n != b->n || a->v != b->v) return 0;
    for (i = 0; i < a->n; i++) if (!same(a->k[i], b->k[i])) return 0;
    return 1;
}

/* a name on its own, like x or theta, that is not one of the built-in words */
static int is_sym(const Term *t) { return t->n == 0 && t->op >= O_FIRSTNAME; }

static int has_hole(const Term *t) { int i; if (t->op == O_HOLE) return 1; for (i = 0; i < t->n; i++) if (has_hole(t->k[i])) return 1; return 0; }

/* --------------------------------------------------------------- phrases */

/* Signs are words. When a word such as "and" ends up between two things it
 * joins them; until then the pieces just stand in a row, a phrase. */
static Term *word(int op) { Term *t = raw(O_WORD, 0); t->v = op; return t; }
static int is_bare(const Term *t) { return t->op == O_WORD; }

static int op_level(int op)                     /* how tightly it holds together */
{
    switch (op) {
    case O_SEQ: case O_RULE: case O_FN: return 0;
    case O_IMP: return 1; case O_OR: return 2; case O_AND: return 3; case O_NOT: return 4;
    case O_EQ: case O_LT: case O_IN: return 5;
    case O_UNION: case O_INTER: return 6;
    case O_ADD: case O_SUB: return 7;
    case O_MUL: case O_DIV: case O_MOD: case O_QUOT: return 8;
    case O_NEG: return 9; case O_COMP: return 10; case O_POW: return 11;
    case O_FACT: return 12;
    default: return !is_sign(op) ? 20 : opName[op][0] == '>' ? 5 : 6;
    }
}
static int level_of(const Term *t) { return !t->n || (t->op >= O_FIRSTNAME && t->n != 2) ? 20 : op_level(t->op); }
static int is_binary(int op) { return is_sign(op) || (op != O_SEQ && op != O_RULE && op != O_FN && op != O_NOT && op != O_NEG && op != O_FACT && op_level(op) < 20); }

static Term *between(int op, Term *a, Term *b)
{
    if (op == O_SUB) return mk2(O_ADD, a, mk1(O_NEG, b));
    if (op >= O_FIRSTNAME && !strcmp(opName[op], ">")) return mk2(O_LT, b, a);
    return mk2(op, a, b);
}

static int leads_digit(const Term *t) { return t->op == O_NUM || (t->op == O_FACT && t->n && leads_digit(t->k[0])); }

/* join what can be joined, tightest first. row: the pieces are entries of a matrix */
static int reduce(Term **k, int n, int row)
{
    for (;;) {
        int i, l = 0, at = -1, how = 0, top = -1;
        for (i = 0; i < n; i++) {
            int left = i > 0 && !is_bare(k[i - 1]), right = i + 1 < n && !is_bare(k[i + 1]), h = 0, v = (int)k[i]->v;
            if (is_bare(k[i])) {
                if (left && right && is_binary(v)) { h = 2; l = op_level(v); }
                else if (right && (v == O_NOT || (v == O_SUB && !left))) { h = 1; l = v == O_NOT ? 4 : 9; }
                else if (left && v == O_FACT) { h = 3; l = 12; }
            } else if (!row && right && !(level_of(k[i + 1]) >= 12 && leads_digit(k[i + 1]))) { h = 4; l = 8; }     /* 2 x is a product */
            if (h && (l > top || (l == top && (l == 11 || l == 1)))) { top = l; at = i; how = h; }
        }
        if (at < 0) return n;
        i = at;
        if (how == 1) { k[i] = mk1(k[i]->v == O_NOT ? O_NOT : O_NEG, k[i + 1]); memmove(k + i + 1, k + i + 2, (n - i - 2) * sizeof *k); n--; }
        else if (how == 2) { k[i - 1] = between((int)k[i]->v, k[i - 1], k[i + 1]); memmove(k + i, k + i + 2, (n - i - 2) * sizeof *k); n -= 2; }
        else if (how == 3) { k[i - 1] = mk1(O_FACT, k[i - 1]); memmove(k + i, k + i + 1, (n - i - 1) * sizeof *k); n--; }
        else { k[i] = mk2(O_MUL, k[i], k[i + 1]); memmove(k + i + 1, k + i + 2, (n - i - 2) * sizeof *k); n--; }
    }
}

static Term *phrase(Term **k, int n)
{
    Term **w, *t;
    int i, j, m = 0;
    for (i = 0; i < n; i++) m += k[i]->op == O_SEQ ? k[i]->n : 1;
    w = take((m + 1) * sizeof *w);
    for (i = m = 0; i < n; i++) if (k[i]->op == O_SEQ) for (j = 0; j < k[i]->n; j++) w[m++] = k[i]->k[j]; else w[m++] = k[i];
    m = reduce(w, m, 0);
    if (m == 1) return w[0];
    t = raw(O_SEQ, m);
    memcpy(t->k, w, m * sizeof *w);
    return t;
}

static int seq_level(const Term *t, int i)      /* what a piece of a phrase needs brackets below */
{
    int l = 0, j, m;
    if (is_bare(t->k[i])) return 0;
    for (j = i - 1; j <= i + 1; j += 2) if (j >= 0 && j < t->n) {
        m = is_bare(t->k[j]) ? op_level((int)t->k[j]->v) + (j < i) : 12;
        if (m > l) l = m;
    }
    return l;
}

/* the line as it is written, piece by piece: 5 & 7 is three pieces */
#define MAXFLAT 512
static void flat(Term *t, Term **o, int *n, int level)
{
    int l = level_of(t), i;
    if (*n >= MAXFLAT - 2) { *n = MAXFLAT; return; }
    if (t->n && l >= level && l < 20) {
        if (t->op == O_SEQ) { for (i = 0; i < t->n; i++) flat(t->k[i], o, n, seq_level(t, i)); return; }
        if (t->op == O_NEG || t->op == O_NOT) { o[(*n)++] = word(t->op == O_NEG ? O_SUB : O_NOT); flat(t->k[0], o, n, l); return; }
        if (t->op == O_FACT) { flat(t->k[0], o, n, 13); if (*n < MAXFLAT) o[(*n)++] = word(O_FACT); return; }
        if (t->n == 2 && is_binary(t->op)) {
            int minus = t->op == O_ADD && t->k[1]->op == O_NEG;
            flat(t->k[0], o, n, l == 1 || l == 11 ? l + 1 : l);
            if (*n < MAXFLAT) o[(*n)++] = word(minus ? O_SUB : t->op);
            flat(minus ? t->k[1]->k[0] : t->k[1], o, n, l == 1 || l == 11 ? l : l + 1);
            return;
        }
    }
    if (*n < MAXFLAT) o[(*n)++] = t;
}

/* The letters and empty boxes of a piece of LaTeX, in order. Each is a part of
 * the picture that a rule can fill in. */
static int tex_word(const char *s, char *out)   /* length of the command at s, a backslash */
{
    int n = 1;
    while (isalpha((unsigned char)s[n]) && n < 30) { out[n - 1] = s[n]; n++; }
    out[n - 1] = 0;
    return n == 1 && s[1] ? 2 : n;
}
static int tex_plain(const char *c) { static const char *w[] = { "text", "mathrm", "operatorname", "mbox", "textbf", "textit", "mathbb", "begin", "end" }; int i; for (i = 0; i < 9; i++) if (!strcmp(c, w[i])) return 1; return 0; }
#define MAXSLOTS 60
static int tex_slots(const char *s, char *out)
{
    int n = 0;
    char c[32];
    while (*s && n < MAXSLOTS) {
        if (*s == '\\') {
            s += tex_word(s, c);
            if (!strcmp(c, "box") || !strcmp(c, "square")) out[n++] = '?';
            if (tex_plain(c)) { while (*s == ' ') s++; if (*s == '{') while (*s && *s != '}') s++; }
        } else { if (*s == '?' || (isalpha((unsigned char)*s) && !memchr(out, *s, n))) out[n++] = *s; s++; }
    }
    out[n] = 0;
    return n;
}
static Term *slot_term(char c) { char s[2] = { c, 0 }; return c == '?' ? raw(O_HOLE, 0) : raw(name_id(s), 0); }
static Term *picture(const char *s, int len)
{
    char slot[MAXSLOTS + 1];
    int i, id = text_id(s, len), n = tex_slots(texts[id], slot);
    Term *t = raw(O_TEX, n);
    t->v = id;
    for (i = 0; i < n; i++) t->k[i] = slot_term(slot[i]);
    return t;
}

/* --------------------------------------------------------------- reading */

/* While reading a rule from the net, a_ij means the letter a with indices i
 * and j, and [a_ij] means a matrix of any size with those entries. */
typedef struct {
    const char *s, *p;
    char err[160];
    int grid;                           /* inside [ ]: a space separates entries */
    int indexed;                        /* a_ij is an indexed letter, not a name */
    int left;                           /* still left of the arrow */
    int inside;                         /* how many brackets deep */
    int fatal;                          /* no other way of reading will help */
    int used, order[2];                 /* indices seen, and those of the last letter */
} Reader;

static Term *read_arrow(Reader *r);
static Term *apply(Term *f, Term **k, int n);
static Term *read_postfix(Reader *r);
static int looks_like(Reader *r);

static void fail(Reader *r, const char *fmt, ...)
{
    va_list a;
    if (r->err[0]) return;
    va_start(a, fmt);
    vsnprintf(r->err, sizeof r->err, fmt, a);
    va_end(a);
}

#define bad(r, ...) (fail(r, __VA_ARGS__), (void)((r)->fatal = 1))

static void blanks(Reader *r) { while (*r->p == ' ' || *r->p == '\t') r->p++; }

static int word_at(Reader *r, const char *w)
{
    size_t n = strlen(w), i;
    blanks(r);
    if (strncmp(r->p, w, n)) {              /* AND, OR, NOT, IMPLIES may be shouted */
        if (strcmp(w, "and") && strcmp(w, "or") && strcmp(w, "not") && strcmp(w, "implies")) return 0;
        for (i = 0; i < n; i++) if (r->p[i] != toupper((unsigned char)w[i])) return 0;
    }
    return !isalnum((unsigned char)r->p[n]) && r->p[n] != '_';
}

static int take_word(Reader *r, const char *w)
{
    if (!word_at(r, w)) return 0;
    r->p += strlen(w);
    return 1;
}

/* "when" is only special after the arrow of a rule; elsewhere it is a name like any other */
static int ends_rule(Reader *r) { return !r->left && !r->inside && word_at(r, "when"); }

static int keyword(Reader *r)
{
    static const char *w[] = { "implies", "or", "and", "in", "union", "intersect", "mod", "div", "not" };
    int i;
    for (i = 0; i < 9; i++) if (word_at(r, w[i])) return op_id(w[i]);
    return ends_rule(r) ? -1 : 0;
}

static Term *from_list(int op, Term **k, int n)
{
    Term *t = raw(op, n);
    memcpy(t->k, k, n * sizeof *k);
    return t;
}

#define MAXPARTS 256

static int read_parts(Reader *r, char close, Term **k)
{
    int n = 0;
    blanks(r);
    if (*r->p == close) { r->p++; return 0; }
    while (!r->err[0]) {
        Term *t = read_arrow(r);
        blanks(r);
        while (r->p[0] == '.' && r->p[1] == '.' && r->p[2] >= 'i' && r->p[2] <= 'n') {
            t = mk1(O_ELL, t);
            t->v = r->p[2] - 'a';
            r->used &= ~(1 << t->v);
            r->p += 3;
            blanks(r);
        }
        if (n < MAXPARTS) k[n++] = t; else bad(r, "That has too many parts.");
        if (*r->p == ',') { r->p++; continue; }
        if (*r->p == close) { r->p++; break; }
        bad(r, *r->p ? "Expected , or %c before \"%.12s\"." : "A %c is missing.", close, r->p);
    }
    return n;
}

static Term *ell(Term *t, int index) { t = mk1(O_ELL, t); t->v = index; return t; }

static Term *read_matrix(Reader *r)
{
    Term *rows[MAXPARTS], *cells[MAXPARTS];
    int n = 0, m = 0, width = -1, grid = r->grid, inside = r->inside, before = r->used, i, first = -1, second = -1;
    r->grid = 1; r->used = 0; r->inside++;
    for (;;) {
        blanks(r);
        if (r->err[0]) break;
        if (*r->p == ']' || *r->p == ';') {
            if (m && width >= 0 && m != width) { bad(r, "Every row of a matrix needs the same number of entries."); break; }
            if (m) { width = m; if (n < MAXPARTS) rows[n++] = from_list(O_ROW, cells, m); m = 0; }
            if (*r->p++ == ']') break;
            continue;
        }
        if (*r->p == ',') { r->p++; continue; }
        if (!*r->p) { bad(r, "A ] is missing."); break; }
        if (m == MAXPARTS) { bad(r, "That row is too long."); break; }
        cells[m++] = read_arrow(r);
    }
    r->grid = grid; r->inside = inside;
    if (r->indexed && !r->err[0] && n == 1 && width == 1 && r->used) {
        if (r->left) { first = r->order[0]; second = r->order[1]; }
        else for (i = 0; i < 26; i++) if (r->used >> i & 1) { if (first < 0) first = i; else if (second < 0) second = i; }
        rows[0] = second >= 0 ? mk1(O_ROW, ell(rows[0]->k[0], second)) : rows[0];
        r->used = before;
        return mk1(O_MATRIX, ell(rows[0], first));
    }
    r->used |= before;
    return from_list(O_MATRIX, rows, n);
}

/* past one {...}, one command or one character of LaTeX */
static const char *tex_skip(const char *p)
{
    int d = 0;
    char c[32];
    while (*p == ' ') p++;
    if (*p == '\\') return p + tex_word(p, c);
    if (*p != '{') return *p ? p + 1 : p;
    for (; *p; p++) { if (*p == '\\' && p[1]) p++; else if (*p == '{') d++; else if (*p == '}' && !--d) return p + 1; }
    return p;
}

/* LaTeX outside $...$: a fraction or a root is the real thing, the rest a picture */
static Term *read_command(Reader *r)
{
    char c[32];
    const char *s = r->p, *p = s + tex_word(s, c);
    int two = !strcmp(c, "frac") || !strcmp(c, "dfrac") || !strcmp(c, "tfrac"), i, d, grid = r->grid, inside = r->inside;
    if (two || (!strcmp(c, "sqrt") && *p == '{')) {
        Term *k[MAXPARTS], *a[2] = { NULL, NULL };
        r->grid = 0; r->inside++;
        for (i = 0, r->p = p; i <= two && !r->err[0]; i++) {
            blanks(r);
            if (*r->p == '{') { r->p++; if (read_parts(r, '}', k) != 1) bad(r, "Each { } of \\%s holds one thing.", c); a[i] = k[0]; }
            else if (isdigit((unsigned char)*r->p)) a[i] = num(*r->p++ - '0');
            else if (isalpha((unsigned char)*r->p)) a[i] = slot_term(*r->p++);
            else if (*r->p == '?') a[i] = raw(O_HOLE, 0), r->p++;
            else bad(r, "\\%s needs { }.", c);
        }
        r->grid = grid; r->inside = inside;
        return r->err[0] ? num(0) : two ? mk2(O_DIV, a[0], a[1]) : mk1(op_id("sqrt"), a[0]);
    }
    if (!strcmp(c, "left") || !strcmp(c, "begin")) {
        int left = c[0] == 'l';
        for (d = 0, p = s; *p;) {
            if (*p != '\\') { p++; continue; }
            p += tex_word(p, c);
            d += !strcmp(c, left ? "left" : "begin") - !strcmp(c, left ? "right" : "end");
            if (!d) { p = tex_skip(p); break; }
        }
        if (d) { bad(r, "A \\%s is missing.", left ? "right" : "end"); return num(0); }
    } else {
        int big = !strcmp(c, "sum") || !strcmp(c, "prod") || !strcmp(c, "int") || !strcmp(c, "lim") || !strcmp(c, "bigcup") || !strcmp(c, "bigcap");
        for (;;) {
            if (*p == '{' || *p == '[') { if (*p == '{') p = tex_skip(p); else if (strcmp(c, "sqrt") || !strchr(p, ']')) break; else p = strchr(p, ']') + 1; }
            else if (*p == '_' || (*p == '^' && big)) p = tex_skip(p + 1);
            else break;
        }
    }
    r->p = p;
    return picture(s, (int)(p - s));
}

static Term *read_primary(Reader *r)
{
    blanks(r);
    if (looks_like(r)) { fail(r, "Something is missing before \"looks like\"."); return num(0); }
    if (isdigit((unsigned char)*r->p)) {
        long long v = 0;
        int digits = 0;
        while (isdigit((unsigned char)*r->p)) {
            v = v * 10 + (*r->p++ - '0');
            if (++digits > 15) { bad(r, "Numbers can have at most 15 digits."); break; }
        }
        return num(v);
    }
    if (isalpha((unsigned char)*r->p)) {
        char name[64];
        int n = 0, i;
        if (keyword(r)) { fail(r, "Something is missing before \"%.12s\".", r->p); return num(0); }
        while ((isalnum((unsigned char)*r->p) || (*r->p == '_' && !(r->indexed && n == 1))) && n < 40) name[n++] = *r->p++;
        name[n] = 0;
        if (r->indexed && n == 1 && *r->p == '_') {
            long long code = 0;
            Term *t;
            r->order[0] = r->order[1] = -1;
            for (r->p++, i = 0; *r->p >= 'i' && *r->p <= 'n'; r->p++, i++) {
                r->used |= 1 << (*r->p - 'a');
                if (i < 2) r->order[i] = *r->p - 'a';
                code |= (long long)(*r->p - 'a' + 1) << (5 * i);
            }
            t = raw(name_id(name), 0);
            t->v = code;                        /* which indices, in the order written */
            return t;
        }
        return raw(name_id(name), 0);
    }
    if (*r->p == '?') { r->p++; return raw(O_HOLE, 0); }
    if (*r->p == '$') {                         /* $...$ is LaTeX; $...$(a, b) says what goes in it */
        const char *e = strchr(r->p + 1, '$');
        Term *t, *k[MAXPARTS];
        int n, grid = r->grid, inside = r->inside;
        if (!e) { bad(r, "A $ is missing."); return num(0); }
        t = picture(r->p + 1, (int)(e - r->p - 1));
        r->p = e + 1;
        if (*r->p == '(' && t->n) {
            r->p++; r->grid = 0; r->inside++;
            n = read_parts(r, ')', k);
            r->grid = grid; r->inside = inside;
            if (n == t->n) memcpy(t->k, k, n * sizeof *k);
            else t = mk2(O_MUL, t, n == 1 && k[0]->op != O_ELL ? k[0] : from_list(O_TUPLE, k, n));      /* not meant for the letters, then */
        }
        return t;
    }
    if (*r->p == '\\' && isalpha((unsigned char)r->p[1])) return read_command(r);
    if (*r->p == '(') {
        Term *k[MAXPARTS];
        int n, grid = r->grid, inside = r->inside;
        r->p++; r->grid = 0; r->inside++;
        n = read_parts(r, ')', k);
        r->grid = grid; r->inside = inside;
        if (n == 1 && k[0]->op != O_ELL) return k[0];
        return from_list(O_TUPLE, k, n);
    }
    if (*r->p == '{') {
        Term *k[MAXPARTS];
        int n, grid = r->grid, inside = r->inside;
        r->p++; r->grid = 0; r->inside++;
        n = read_parts(r, '}', k);
        r->grid = grid; r->inside = inside;
        return from_list(O_SET, k, n);
    }
    if (*r->p == '[') { r->p++; return read_matrix(r); }
    if (*r->p) fail(r, "I cannot read \"%.12s\".", r->p); else fail(r, "Something is missing at the end.");
    return num(0);
}

static Term *apply(Term *f, Term **k, int n)
{
    Term *t;
    if (is_bare(f)) {                           /* and(a, b) */
        Term *w[2] = { f, n ? k[0] : NULL };
        if (n == 2 && is_binary((int)f->v)) return between((int)f->v, k[0], k[1]);
        if (n == 1 && f->v == O_FACT) return mk1(O_FACT, k[0]);
        if (n == 1) return phrase(w, 2);
        if (n && f->v >= O_FIRSTNAME) return from_list((int)f->v, k, n);
    }
    if (f->n == 0 && (f->op >= O_FIRSTNAME || f->op == O_S || f->op == O_NOT || f->op == O_FACT || f->op == O_BEFORE || f->op == O_TENS)) return from_list(f->op, k, n);
    t = raw(O_APPLY, n + 1);
    t->k[0] = f;
    memcpy(t->k + 1, k, n * sizeof *k);
    return t;
}

static Term *read_postfix(Reader *r)
{
    int bracket, plain;
    Term *t;
    blanks(r);
    bracket = *r->p == '('; plain = isdigit((unsigned char)*r->p);
    t = read_primary(r);
    while (!r->err[0]) {
        if (*r->p == '(' && !plain && (bracket || t->n == 0 || t->op == O_APPLY || t->op >= O_FIRSTNAME)) {
            Term *k[MAXPARTS];
            int n, grid = r->grid, inside = r->inside;
            r->p++; r->grid = 0; r->inside++;
            n = read_parts(r, ')', k);
            r->grid = grid; r->inside = inside;
            t = apply(t, k, n);
            bracket = 1;
        } else if (*r->p == '!') { r->p++; t = mk1(O_FACT, t); }
        else break;
    }
    return t;
}

static Term *read_power(Reader *r)
{
    Term *t = read_postfix(r);
    blanks(r);
    if (*r->p == '^') {
        r->p++; blanks(r);
        if (*r->p == '-') { r->p++; return mk2(O_POW, t, mk1(O_NEG, read_power(r))); }
        return mk2(O_POW, t, read_power(r));
    }
    return t;
}

static Term *read_compose(Reader *r)
{
    Term *t = read_power(r);
    for (blanks(r); r->p[0] == '.' && r->p[1] != '.' && !r->err[0]; blanks(r)) { r->p++; t = mk2(O_COMP, t, read_power(r)); }
    return t;
}

static Term *read_unary(Reader *r)
{
    blanks(r);
    if (r->p[0] == '-' && r->p[1] != '>') { r->p++; return mk1(O_NEG, read_unary(r)); }
    return read_compose(r);
}

static Term *read_product(Reader *r)
{
    Term *t = read_unary(r);
    while (!r->err[0]) {
        blanks(r);
        if (*r->p == '*') { r->p++; t = mk2(O_MUL, t, read_unary(r)); }
        else if (*r->p == '/') { r->p++; t = mk2(O_DIV, t, read_unary(r)); }
        else if (take_word(r, "mod")) t = mk2(O_MOD, t, read_unary(r));
        else if (take_word(r, "div")) t = mk2(O_QUOT, t, read_unary(r));
        else if (!(r->grid && r->p > r->s && r->p[-1] == ' ') && (isalpha((unsigned char)*r->p) || strchr("([?$", *r->p ? *r->p : ' ') || (*r->p == '\\' && isalpha((unsigned char)r->p[1]))) && !keyword(r) && !looks_like(r))
            t = mk2(O_MUL, t, read_compose(r));         /* 2x, 3(x + 1) */
        else break;
    }
    return t;
}

static Term *read_sum(Reader *r)
{
    Term *t = read_product(r), *left;
    while (!r->err[0]) {
        char c;
        blanks(r);
        c = *r->p;
        if ((c != '+' && c != '-') || (c == '-' && r->p[1] == '>')) break;
        if (r->grid && r->p[-1] == ' ' && r->p[1] != ' ') break;       /* [1 -2] is two entries */
        r->p++;
        left = t;
        t = read_product(r);
        t = mk2(O_ADD, left, c == '+' ? t : mk1(O_NEG, t));
    }
    return t;
}

static int read_sign(Reader *r)                 /* a run of signs is one sign: && */
{
    char s[32];
    int n = 0;
    while (n < 31 && sign_char((unsigned char)*r->p) && !(n && *r->p == '\\')) s[n++] = *r->p++;
    s[n] = 0;
    return name_id(s);
}

static Term *read_union(Reader *r)
{
    Term *t = read_sum(r);
    while (!r->err[0])
        if (take_word(r, "union")) t = mk2(O_UNION, t, read_sum(r));
        else if (take_word(r, "intersect")) t = mk2(O_INTER, t, read_sum(r));
        else if (sign_char((unsigned char)*r->p) && !(*r->p == '\\' && isalpha((unsigned char)r->p[1]))) { int op = read_sign(r); t = mk2(op, t, read_sum(r)); }
        else break;
    return t;
}

static Term *read_compare(Reader *r)
{
    Term *t = read_union(r);
    while (!r->err[0]) {
        blanks(r);
        if (*r->p == '=') { r->p++; t = mk2(O_EQ, t, read_union(r)); }
        else if (*r->p == '<') { r->p++; t = mk2(O_LT, t, read_union(r)); }
        else if (*r->p == '>') { r->p++; t = mk2(O_LT, read_union(r), t); }
        else if (take_word(r, "in")) t = mk2(O_IN, t, read_union(r));
        else break;
    }
    return t;
}

static Term *read_not(Reader *r) { return take_word(r, "not") ? mk1(O_NOT, read_not(r)) : read_compare(r); }
static Term *read_and(Reader *r)
{
    Term *t = read_not(r);
    while (!r->err[0] && take_word(r, "and")) t = mk2(O_AND, t, read_not(r));
    return t;
}
static Term *read_or(Reader *r)
{
    Term *t = read_and(r);
    while (!r->err[0] && take_word(r, "or")) t = mk2(O_OR, t, read_and(r));
    return t;
}
static Term *read_implies(Reader *r)
{
    Term *t = read_or(r);
    return !r->err[0] && take_word(r, "implies") ? mk2(O_IMP, t, read_implies(r)) : t;
}

static int looks_like(Reader *r) { const char *p = r->p; int yes = take_word(r, "looks") && take_word(r, "like"); r->p = p; return yes; }

static int stops(Reader *r)                     /* nothing more can follow on this side */
{
    blanks(r);
    return !*r->p || strchr(")]},;\r\n", *r->p) || (r->p[0] == '-' && r->p[1] == '>') || (r->p[0] == '.' && r->p[1] == '.') || ends_rule(r) || looks_like(r);
}
static int next_cell(Reader *r) { return r->grid && r->p > r->s && r->p[-1] == ' '; }

static int readTries;
/* One side of an arrow, or one entry. What the grammar has no place for, such
 * as "and" on its own or "5 &", is read piece by piece instead of refused. */
static Term *read_side(Reader *r)
{
    Reader was = *r, first;
    Term *t = read_implies(r), *k[MAXPARTS];
    int n = 0, op;
    if (!r->err[0]) { int end = stops(r); if (end || next_cell(r)) return t; }
    if (r->fatal) return t;
    if (++readTries > 5000) { bad(r, "That is too tangled to read."); return t; }
    first = *r; *r = was;
    while (!r->err[0]) {
        int end = stops(r);
        if (n && next_cell(r)) break;
        if (end && !(!n && ends_rule(r))) break;
        if (n == MAXPARTS) { bad(r, "That has too many parts."); break; }
        op = keyword(r);
        if (op == -1) { r->p += 4; k[n++] = raw(name_id("when"), 0); continue; }
        if (op) r->p += strlen(opName[op]);
        else if (strchr("+-*/^.=<!>", *r->p)) {
            static const char s[] = "+-*/^.=<!";
            static const int o[] = { O_ADD, O_SUB, O_MUL, O_DIV, O_POW, O_COMP, O_EQ, O_LT, O_FACT };
            const char *at = strchr(s, *r->p++);
            op = at ? o[at - s] : name_id(">");
        } else if (sign_char((unsigned char)*r->p) && !(*r->p == '\\' && isalpha((unsigned char)r->p[1]))) op = read_sign(r);
        if (!op) { k[n++] = read_postfix(r); continue; }
        k[n] = word(op);
        if (!n && *r->p == '(') {               /* and(a, b) */
            Term *a[MAXPARTS];
            int m, grid = r->grid, inside = r->inside;
            r->p++; r->grid = 0; r->inside++;
            m = read_parts(r, ')', a);
            r->grid = grid; r->inside = inside;
            if (!r->err[0] && m == 1) k[++n] = a[0];
            else if (!r->err[0]) k[n] = apply(k[n], a, m);
        }
        n++;
    }
    if (r->err[0]) return t;
    if (!n) { *r = first; if (!r->err[0]) fail(r, "Something is missing here."); r->fatal = 1; return t; }
    n = reduce(k, n, 0);
    return n == 1 ? k[0] : from_list(O_SEQ, k, n);
}

static Term *read_arrow(Reader *r)
{
    Term *t = read_side(r);
    blanks(r);
    if (r->err[0] || r->p[0] != '-' || r->p[1] != '>') return t;
    r->p += 2;
    return mk2(O_FN, t, read_arrow(r));
}

static int mentions(const Term *t, const Term *part)
{
    int i;
    if (same(t, part)) return 1;
    for (i = 0; i < t->n; i++) if (mentions(t->k[i], part)) return 1;
    return 0;
}

/* LaTeX words that mean something here become what they mean */
static const char *from_tex(const char *s)
{
    static const char *w[][2] = { { "times", "*" }, { "cdot", "*" }, { "ast", "*" }, { "div", "/" }, { "land", " and " }, { "wedge", " and " }, { "lor", " or " }, { "vee", " or " },
        { "lnot", " not " }, { "neg", " not " }, { "implies", " implies " }, { "Rightarrow", " implies " }, { "cup", " union " }, { "cap", " intersect " }, { "in", " in " }, { "bmod", " mod " },
        { "to", " -> " }, { "rightarrow", " -> " }, { "mapsto", " -> " }, { "quad", " " }, { "infty", " infinity" }, { "sin", " sin" }, { "cos", " cos" }, { "ln", " ln" }, { "exp", " exp" }, { "det", " det" },
        { "pi", " pi" }, { "theta", " theta" }, { "alpha", " alpha" }, { "beta", " beta" }, { "gamma", " gamma" }, { "delta", " delta" }, { "epsilon", " epsilon" }, { "lambda", " lambda" }, { "mu", " mu" },
        { "phi", " phi" }, { "psi", " psi" }, { "omega", " omega" }, { "sigma", " sigma" }, { "rho", " rho" }, { "tau", " tau" } };
    char *o, c[32];
    int n = 0, i, grid = 0, len;
    if (!strchr(s, '\\')) return s;
    o = take(strlen(s) * 6 + 16);
    while (*s) {
        if (*s == '$') { do o[n++] = *s++; while (*s && *s != '$'); if (*s) o[n++] = *s++; continue; }
        if (!strncmp(s, "looks like", 10)) { while (*s) o[n++] = *s++; break; }
        if (grid && *s == '&') { o[n++] = ','; s++; continue; }
        if (*s != '\\') { o[n++] = *s++; continue; }
        len = tex_word(s, c);
        if (!c[0] && grid && s[1] == '\\') { o[n++] = ';'; s += 2; continue; }
        if (!c[0] && s[1] && strchr(",;: !", s[1])) { o[n++] = ' '; s += 2; continue; }
        if (!strncmp(s, "\\begin{", 7)) {
            const char *e = strchr(s, '}');
            if (e && (!strncmp(s + 7, "bmatrix}", 8) || !strncmp(s + 7, "pmatrix}", 8) || !strncmp(s + 7, "matrix}", 7))) { o[n++] = '['; s = e + 1; grid++; continue; }
        }
        if (grid && !strcmp(c, "end") && strchr(s, '}')) { o[n++] = ']'; s = strchr(s, '}') + 1; grid--; continue; }
        if ((!strcmp(c, "left") && (s[len] == '(' || s[len] == '[')) || (!strcmp(c, "right") && (s[len] == ')' || s[len] == ']'))) { s += len; continue; }
        for (i = 0; i < (int)(sizeof w / sizeof *w) && strcmp(w[i][0], c); i++) ;
        if (i < (int)(sizeof w / sizeof *w)) { strcpy(o + n, w[i][1]); n += (int)strlen(w[i][1]); }
        else { memcpy(o + n, s, len); n += len; }
        s += len;
    }
    o[n] = 0;
    return o;
}

/* Read a line. A bare arrow makes a rule, except x -> something with x, which
 * can only mean a function. Returns NULL with r->err set if it makes no sense. */
static Term *read_term(Reader *r, const char *s, int net)
{
    Term *t, *b;
    memset(r, 0, sizeof *r);
    readTries = 0;
    r->s = r->p = from_tex(s); r->indexed = net; r->left = 1;
    t = read_side(r);
    blanks(r);
    if (!r->err[0] && looks_like(r)) {              /* only how it is drawn; it stays what it is */
        int n;
        take_word(r, "looks"); take_word(r, "like"); blanks(r);
        if (*r->p == '$') b = read_primary(r);
        else { n = (int)strcspn(r->p, "\r\n"); while (n && r->p[n - 1] == ' ') n--; b = picture(r->p, n); r->p += n; if (!n) fail(r, "Write how it looks, in LaTeX."); }
        t = mk2(O_RULE, t, b);
        t->v = 1;
    }
    if (!r->err[0] && r->p[0] == '-' && r->p[1] == '>') {
        r->p += 2; r->left = 0; r->used = 0;
        b = read_arrow(r);
        if (!r->err[0] && take_word(r, "when")) {
            Term *c = read_side(r), *k[3];
            k[0] = t; k[1] = b; k[2] = c;
            t = from_list(O_RULE, k, 3);
        } else t = mk2(!net && is_sym(t) && mentions(b, t) ? O_FN : O_RULE, t, b);
    }
    blanks(r);
    if (*r->p && *r->p != '\n' && *r->p != '\r') fail(r, "I cannot read \"%.12s\".", r->p);
    return r->err[0] ? NULL : t;
}

/* --------------------------------------------------------------- writing */

typedef struct { char *s; int n, cap; } Text;
static void put_str(Text *o, const char *s)
{
    int k = (int)strlen(s);
    if (o->n + k + 1 > o->cap) { o->cap = (o->n + k + 1) * 2; o->s = realloc(o->s, o->cap); }
    memcpy(o->s + o->n, s, k + 1);
    o->n += k;
}

static const char *word_text(int op) { return op == O_FACT ? "!" : opName[op]; }

static void write_term(Text *o, const Term *t, int level);
static void write_parts(Text *o, const Term *t, int from, const char *sep, const char *close)
{
    int i;
    for (i = from; i < t->n; i++) { if (i > from) put_str(o, sep); write_term(o, t->k[i], 0); }
    put_str(o, close);
}

static void write_term(Text *o, const Term *t, int level)
{
    char b[40];
    int l = level == 30 ? 29 : level_of(t), i;           /* 30: brackets whatever it is */
    if (l < level) put_str(o, "(");
    if (level == 30) { write_term(o, t, 0); put_str(o, ")"); return; }
    switch (t->op) {
    case O_NUM: snprintf(b, sizeof b, "%lld", t->v); put_str(o, b); break;
    case O_TUPLE: put_str(o, "("); write_parts(o, t, 0, ", ", ")"); break;
    case O_SET: put_str(o, "{"); write_parts(o, t, 0, ", ", "}"); break;
    case O_MATRIX:
        put_str(o, "[");
        for (i = 0; i < t->n; i++) {
            int j;
            const Term *row = t->k[i];
            if (i) put_str(o, "; ");
            if (row->op == O_ELL) row = row->k[0];          /* [a_ij], any size */
            if (row->op == O_ROW && row->n == 1 && row->k[0]->op == O_ELL) { write_term(o, row->k[0]->k[0], 0); continue; }
            if (row->op != O_ROW) { write_term(o, row, 0); continue; }
            for (j = 0; j < row->n; j++) {
                int neg = row->k[j]->op == O_NEG, loose = row->k[j]->op == O_SEQ;
                if (j) put_str(o, ", ");
                write_term(o, row->k[j], neg ? 9 : loose);
            }
        }
        put_str(o, "]");
        break;
    case O_ELL: write_term(o, t->k[0], 1); snprintf(b, sizeof b, " ..%c", (char)('a' + t->v)); put_str(o, b); break;
    case O_RULE: case O_FN:
        write_term(o, t->k[0], t->k[0]->op == O_SEQ ? 0 : 1); put_str(o, t->op == O_RULE && t->v ? " looks like " : " -> "); write_term(o, t->k[1], mentions(t->k[1], raw(name_id("when"), 0)) ? 30 : 0);
        if (t->n == 3) { put_str(o, " when "); write_term(o, t->k[2], 0); }
        break;
    case O_WORD: put_str(o, word_text((int)t->v)); break;
    case O_HOLE: put_str(o, "?"); break;
    case O_SEQ: for (i = 0; i < t->n; i++) { if (i) put_str(o, " "); write_term(o, t->k[i], seq_level(t, i)); } break;
    case O_TEX: {
        char slot[MAXSLOTS + 1];
        int plain = 1;
        tex_slots(texts[t->v], slot);
        put_str(o, "$"); put_str(o, texts[t->v]); put_str(o, "$");
        for (i = 0; i < t->n; i++) if (!same(t->k[i], slot_term(slot[i]))) plain = 0;
        if (!plain) { put_str(o, "("); write_parts(o, t, 0, ", ", ")"); }
        break;
    }
    case O_NEG: put_str(o, "-"); write_term(o, t->k[0], 9); break;
    case O_ADD:
        write_term(o, t->k[0], l);
        if (t->k[1]->op == O_NEG) { put_str(o, " - "); write_term(o, t->k[1]->k[0], l + 1); }
        else if (t->k[1]->op == O_MUL && t->k[1]->k[0]->op == O_NEG && t->k[1]->k[0]->k[0]->op == O_NUM && t->k[1]->k[0]->k[0]->v == 1 && t->k[1]->k[1]->op != O_NUM) { put_str(o, " - "); write_term(o, t->k[1]->k[1], l + 1); }
        else { put_str(o, " + "); write_term(o, t->k[1], l + 1); }
        break;
    case O_MUL:
        if (t->k[0]->op == O_NEG && t->k[0]->k[0]->op == O_NUM && t->k[0]->k[0]->v == 1 && t->k[1]->op != O_NUM) {
            put_str(o, "-"); write_term(o, t->k[1], 9);     /* (-1)x is written -x */
            break;
        }
        write_term(o, t->k[0], l); put_str(o, " * "); write_term(o, t->k[1], l + 1);
        break;
    case O_NOT: if (!t->n) goto plain; put_str(o, "not "); write_term(o, t->k[0], 4); break;
    case O_FACT: if (!t->n) goto plain; write_term(o, t->k[0], 13); put_str(o, "!"); break;
    case O_POW: write_term(o, t->k[0], 12); put_str(o, "^"); write_term(o, t->k[1], 11); break;
    case O_APPLY:
        put_str(o, "("); write_term(o, t->k[0], 0); put_str(o, ")(");
        write_parts(o, t, 1, ", ", ")");
        break;
    default:
        if (t->n == 2 && l < 20) {
            write_term(o, t->k[0], t->op == O_IMP ? l + 1 : l);
            put_str(o, " "); put_str(o, opName[t->op]); put_str(o, " ");
            write_term(o, t->k[1], t->op == O_IMP ? l : l + 1);
            break;
        }
    plain:
        put_str(o, opName[t->op]);
        if (t->op >= O_FIRSTNAME && t->v) {
            long long c = t->v;
            put_str(o, "_");
            for (; c; c >>= 5) { snprintf(b, sizeof b, "%c", (char)('a' + (c & 31) - 1)); put_str(o, b); }
        }
        if (t->n) { put_str(o, "("); write_parts(o, t, 0, ", ", ")"); }
    }
    if (l < level) put_str(o, ")");
}

/* a function standing alone keeps its brackets if it would otherwise read as a rule */
static char *text_of(const Term *t) { Text o = { 0 }; write_term(&o, t, t->op == O_FN && !(is_sym(t->k[0]) && mentions(t->k[1], t->k[0]))); return o.s; }

/* ----------------------------------------------------------------- rules */

enum { K_ANY, K_NATURAL, K_NUMBER, K_RATIONAL, K_SYMBOL, K_SCALAR, K_UNKNOWN, K_KNOWN, K_STATEMENT, K_FINISHED, K_NUMERAL, K_LETTERED, K_ITSELF, NKINDS };
static const char *kindName[NKINDS] = { "anything", "natural", "number", "rational", "symbol", "scalar", "unknown", "known", "statement", "finished", "numeral", "lettered", "itself" };

#define MAXVARS 26
typedef struct {
    Term *src;                          /* as written, for showing */
    Term *lhs, *rhs, *cond;             /* with letters replaced by O_VAR */
    int nv, concept, used;
    int look, yours, loose;             /* only a way of drawing; comes first; fits part of a line */
    struct { int op, kind, nidx, idx[3]; } var[MAXVARS];
} Rule;

typedef struct {
    char name[64], also[160], says[400], trial[400];
    int firstRule, nrules, ndeps, deps[24], level, made, first;
    int nwith; char with[8][64]; char allow[128];
    double x, y;                        /* place in the net view */
} Concept;

#define MAXRULES 1024
#define MAXCONCEPTS 128
static Rule *rules[MAXRULES];
static Concept concepts[MAXCONCEPTS];
static int nrules, nconcepts;
static int owner[MAXOPS];               /* concept that introduced an operation, from 1 */
static char isFn[MAXOPS], isHelper[MAXOPS], isBinder[MAXOPS], isScalarOp[MAXOPS];
static Rule *mine[400];                 /* rules lying on the canvas; they come first */
static int nmine;
static Rule *firsts[MAXRULES], *looses[MAXRULES], *netLooks[MAXRULES];     /* rules of the net that come first, that fit part of a line, that draw */
static int nfirsts, nlooses, nNetLooks, nFirstLooks;
static int holesOpen;                   /* the object at hand has an empty box in it */
static int functionConcept = -1, rulesSorted;

static int var_of(const Rule *r, int op) { int i; for (i = 0; i < r->nv; i++) if (r->var[i].op == op) return i; return -1; }

static int one_letter(const char *s) { return islower((unsigned char)s[0]) && (!s[1] || (isdigit((unsigned char)s[1]) && !s[2])); }

typedef struct { int op, kind; } Let;

/* collect the letters on the left, with the indices they are under */
static int find_vars(Rule *r, const Term *t, const Let *let, int nlet, int *idx, int nidx)
{
    int i, v;
    if (t->op >= O_FIRSTNAME) {
        int kind = one_letter(opName[t->op]) ? K_ANY : K_ITSELF;
        for (i = 0; i < nlet; i++) if (let[i].op == t->op) kind = let[i].kind;
        if (kind != K_ITSELF) {
            v = var_of(r, t->op);
            if (v < 0) {
                if (r->nv == MAXVARS) return 0;
                v = r->nv++;
                r->var[v].op = t->op; r->var[v].kind = kind; r->var[v].nidx = nidx;
                for (i = 0; i < nidx; i++) r->var[v].idx[i] = idx[i];
            }
        }
    }
    if (t->op == O_ELL) { if (nidx == 3) return 0; idx[nidx++] = (int)t->v; }
    for (i = 0; i < t->n; i++) if (!find_vars(r, t->k[i], let, nlet, idx, nidx)) return 0;
    return 1;
}

static Term *put_vars(const Rule *r, const Term *t)
{
    int i, v = t->op >= O_FIRSTNAME ? var_of(r, t->op) : -1;
    Term *c;
    if (v >= 0) {
        Term *f = raw(O_VAR, 0);
        f->v = v | t->v << 8;
        if (!t->n) return f;
        c = raw(O_APPLY, t->n + 1);             /* f(x) with f a letter */
        c->k[0] = f;
        for (i = 0; i < t->n; i++) c->k[i + 1] = put_vars(r, t->k[i]);
        return c;
    }
    c = raw(t->op, t->n);
    c->v = t->v;
    for (i = 0; i < t->n; i++) c->k[i] = put_vars(r, t->k[i]);
    return c;
}

/* t must stay alive as long as the rule; so must the arena in use */
static int make_rule(Rule *r, Term *t, const Let *let, int nlet, int concept)
{
    int idx[4];
    memset(r, 0, sizeof *r);
    r->src = t; r->concept = concept;
    /* a letter alone on the left is a definition: x -> 3 */
    if (t->k[0]->n && t->k[0]->op >= O_FIRSTNAME) {     /* f(x) -> ... is about f, whatever f is called */
        int i;
        for (i = 0; i < t->k[0]->n; i++) if (!find_vars(r, t->k[0]->k[i], let, nlet, idx, 0)) return 0;
    } else if (!is_sym(t->k[0]) && !find_vars(r, t->k[0], let, nlet, idx, 0)) return 0;
    r->lhs = put_vars(r, t->k[0]);
    r->rhs = put_vars(r, t->k[1]);
    r->cond = t->n == 3 ? put_vars(r, t->k[2]) : NULL;
    r->look = (int)t->v; r->loose = r->lhs->op == O_SEQ || r->lhs->op == O_WORD;
    return r->lhs->op != O_VAR;
}

/* -------------------------------------------------------------- matching */

typedef struct { Term *slot[MAXVARS]; int len[26]; } Binds;

static int is_number(const Term *t) { return t->op == O_NUM || (t->op == O_NEG && t->k[0]->op == O_NUM && t->k[0]->v); }

static int is_scalar(const Term *t, int *symbols)
{
    int i;
    if (t->op == O_NUM) return 1;
    if (is_sym(t)) {
        (*symbols)++;
        return !isFn[t->op] && !(isupper((unsigned char)opName[t->op][0]));
    }
    if (!isScalarOp[t->op]) return 0;
    for (i = 0; i < t->n; i++) if (!is_scalar(t->k[i], symbols)) return 0;
    return 1;
}

static int is_known(const Term *t)              /* a finished value with nothing open in it */
{
    int i;
    if (is_number(t) || ((t->op == O_TRUE || t->op == O_FALSE) && !t->n)) return 1;
    if (t->op == O_DIV && is_number(t->k[0]) && t->k[1]->op == O_NUM) {
        long long a = t->k[0]->op == O_NUM ? t->k[0]->v : t->k[0]->k[0]->v, b = t->k[1]->v, c;
        while (b) { c = a % b; a = b; b = c; }
        return a == 1 && t->k[1]->v > 1;
    }
    if (t->op != O_TUPLE && t->op != O_MATRIX && t->op != O_ROW) return 0;
    for (i = 0; i < t->n; i++) if (!is_known(t->k[i])) return 0;
    return 1;
}

static int has_letter(const Term *t)
{
    int i;
    if (is_sym(t)) return !isFn[t->op];
    for (i = 0; i < t->n; i++) if (has_letter(t->k[i])) return 1;
    return 0;
}

static int is_statement(const Term *t)          /* letters and comparisons joined by and, or, not, implies */
{
    int i;
    if (is_sym(t)) return !isFn[t->op];
    if ((t->op == O_TRUE || t->op == O_FALSE) && !t->n) return 1;
    if (t->op == O_EQ || t->op == O_LT || t->op == O_IN) return has_letter(t);
    if ((t->op != O_AND && t->op != O_OR && t->op != O_NOT && t->op != O_IMP) || !t->n) return 0;
    for (i = 0; i < t->n; i++) if (!is_statement(t->k[i])) return 0;
    return 1;
}

static int is_finished(Term *t);

static int starts_with_digit(const Term *t)     /* as it is written: 2, 2x, 2^n */
{
    if (t->op == O_NUM || t->op == O_DIV) return 1;
    return (t->op == O_MUL || t->op == O_POW || t->op == O_FACT) && t->n && level_of(t->k[0]) >= level_of(t) && starts_with_digit(t->k[0]);
}

static int is_kind(Term *t, int kind)
{
    int symbols = 0;
    switch (kind) {
    case K_NATURAL: return t->op == O_NUM;
    case K_NUMBER: return is_number(t);
    case K_RATIONAL: return is_number(t) || (t->op == O_DIV && is_known(t));
    case K_SYMBOL: return is_sym(t) && !isFn[t->op];
    case K_SCALAR: return is_scalar(t, &symbols);
    case K_UNKNOWN: return is_scalar(t, &symbols) && symbols;
    case K_KNOWN: return is_known(t);
    case K_STATEMENT: return is_statement(t);
    case K_FINISHED: return is_finished(t);
    case K_NUMERAL: return starts_with_digit(t);
    case K_LETTERED: return !starts_with_digit(t);
    }
    return 1;
}

static int match(const Rule *r, const Term *p, Term *t, Binds *b);

static void vars_in(const Term *p, char *seen)
{
    int i;
    if (p->op == O_VAR) seen[p->v & 255] = 1;
    for (i = 0; i < p->n; i++) vars_in(p->k[i], seen);
}

static int match_repeat(const Rule *r, const Term *p, Term **t, int n, Binds *b)
{
    char seen[MAXVARS] = { 0 };
    Term *before[MAXVARS], *seq[MAXVARS];
    int i, v, ix = (int)p->v;
    if (b->len[ix] >= 0 && b->len[ix] != n) return 0;
    b->len[ix] = n;
    vars_in(p->k[0], seen);
    for (v = 0; v < r->nv; v++) if (seen[v]) { before[v] = b->slot[v]; seq[v] = raw(O_SEQ, n); }
    for (i = 0; i < n; i++) {
        for (v = 0; v < r->nv; v++) if (seen[v]) b->slot[v] = NULL;
        if (!match(r, p->k[0], t[i], b)) return 0;
        for (v = 0; v < r->nv; v++) if (seen[v]) seq[v]->k[i] = b->slot[v];
    }
    for (v = 0; v < r->nv; v++) if (seen[v]) {
        if (before[v] && !same(before[v], seq[v])) return 0;
        b->slot[v] = seq[v];
    }
    return 1;
}

static int match(const Rule *r, const Term *p, Term *t, Binds *b)
{
    int i, e = -1, more, v;
    if (p->op == O_VAR) {
        v = (int)(p->v & 255);
        if (b->slot[v]) return same(b->slot[v], t);
        if (holesOpen && has_hole(t)) return 0;         /* rules wait until the boxes are filled */
        if (!is_kind(t, r->var[v].kind)) return 0;
        b->slot[v] = t;
        return 1;
    }
    if (p->op == O_S && p->n == 1 && t->op == O_NUM) return t->v > 0 && match(r, p->k[0], num(t->v - 1), b);
    if (p->op == O_TENS && p->n == 2 && t->op == O_NUM) return t->v > 9 && match(r, p->k[0], num(t->v / 10), b) && match(r, p->k[1], num(t->v % 10), b);
    if (p->op == O_APPLY && p->k[0]->op == O_VAR && t->op >= O_FIRSTNAME && t->n && t->n == p->n - 1) {     /* f(x) inside a rule fits sin(y) */
        if (!match(r, p->k[0], raw(t->op, 0), b)) return 0;
        for (i = 0; i < t->n; i++) if (!match(r, p->k[i + 1], t->k[i], b)) return 0;
        return 1;
    }
    if (p->op != t->op || p->v != t->v) return 0;
    for (i = 0; i < p->n; i++) if (p->k[i]->op == O_ELL) e = i;
    if (e < 0) {
        if (p->n != t->n) return 0;
        for (i = 0; i < p->n; i++) if (!match(r, p->k[i], t->k[i], b)) return 0;
        return 1;
    }
    more = t->n - (p->n - 1);
    if (more < 0) return 0;
    for (i = 0; i < e; i++) if (!match(r, p->k[i], t->k[i], b)) return 0;
    for (i = e + 1; i < p->n; i++) if (!match(r, p->k[i], t->k[i + more - 1], b)) return 0;
    return match_repeat(r, p->k[e], t->k + e, more, b);
}

static long fuel, rulesUsed;            /* rules left to try before giving up; rules used */
static int tooBig;

static int loose_end(const Term *t, int right) { return is_bare(t) || (t->op == O_SEQ && is_bare(t->k[right ? t->n - 1 : 0])); }

/* a matrix whose entries may have become words: [true and false] has one entry */
static Term *joined(Term **k, int n)
{
    Term **rows, *c[MAXPARTS];
    int i, j, m, any = 0, width = -1;
    for (i = 0; i < n; i++) { if (k[i]->op != O_ROW || k[i]->n > MAXPARTS) return from_list(O_MATRIX, k, n); for (j = 0; j < k[i]->n; j++) { if (k[i]->k[j]->op == O_ELL) return from_list(O_MATRIX, k, n); any |= is_bare(k[i]->k[j]); } }
    if (!any) return from_list(O_MATRIX, k, n);
    rows = take(n * sizeof *rows);
    for (i = 0; i < n; i++) {
        memcpy(c, k[i]->k, k[i]->n * sizeof *c);
        m = reduce(c, k[i]->n, 1);
        if (width >= 0 && m != width) return from_list(O_MATRIX, k, n);
        width = m;
        rows[i] = from_list(O_ROW, c, m);
    }
    return from_list(O_MATRIX, rows, n);
}

/* build an operation, keeping the abbreviations in shape */
static Term *build(int op, Term **k, int n)
{
    if (op == O_S && n == 1 && k[0]->op == O_NUM) return num(k[0]->v + 1);
    if (op == O_TENS && n == 2 && k[0]->op == O_NUM && k[1]->op == O_NUM && k[1]->v < 10) {
        if (k[0]->v < 100000000000000000LL) return num(k[0]->v * 10 + k[1]->v);
        tooBig = 1; fuel = 0;                   /* more than 18 digits */
    }
    if (op == O_APPLY && k[0]->n == 0 && (k[0]->op >= O_FIRSTNAME || is_bare(k[0]))) return apply(k[0], k + 1, n - 1);
    if (op == O_SEQ || (op == O_MUL && n == 2 && (loose_end(k[0], 1) || loose_end(k[1], 0)))) return phrase(k, n);
    if (op == O_MATRIX) return joined(k, n);
    return from_list(op, k, n);
}
static Term *rebuilt(const Term *p, Term **k, int n)
{
    Term *t = build(p->op, k, n);
    if (t->op == p->op && (t->op == O_TEX || t->op == O_RULE || t->op == O_ELL)) t->v = p->v;
    return t;
}

/* How far an index runs on the right: as far as the side of the matrix it is
 * used for. That is all there is to a transpose. */
static int range_of(const Rule *r, const Term *p, int ix, const Binds *b)
{
    int i, m;
    if (p->op == O_VAR) {
        long long code = p->v >> 8;
        for (i = 0; code; i++, code >>= 5)
            if ((code & 31) == ix + 1 && i < r->var[p->v & 255].nidx) return b->len[r->var[p->v & 255].idx[i]];
        return -1;
    }
    for (i = 0; i < p->n; i++) if ((m = range_of(r, p->k[i], ix, b)) >= 0) return m;
    return -1;
}

/* the right side with the letters filled in; NULL if sizes do not agree */
static Term *fill(const Rule *r, const Term *p, const Binds *b, int *at)
{
    Term *small[8], **k = small, *t;
    int i, j, n = 0, cap = 8;
    if (p->op == O_VAR) {
        int v = (int)(p->v & 255);
        long long code = p->v >> 8;
        t = b->slot[v];
        for (i = 0; t && i < r->var[v].nidx; i++, code >>= 5) {
            j = at[code ? (int)(code & 31) - 1 : r->var[v].idx[i]];
            if (j < 0 || j >= t->n) return NULL;
            t = t->k[j];
        }
        return t;
    }
    if (!p->n) { if (p->op == O_HOLE) holesOpen = 1; return (Term *)p; }
    for (i = 0; i < p->n; i++) {
        const Term *q = p->k[i];
        int m = 1;
        if (q->op == O_ELL && (m = range_of(r, q->k[0], (int)q->v, b)) < 0) m = b->len[q->v];
        if (m < 0) return NULL;
        if (n + m > cap) {
            Term **big = take((n + m) * 2 * sizeof *big);
            memcpy(big, k, n * sizeof *k);
            k = big; cap = (n + m) * 2;
        }
        if (q->op == O_ELL) {
            int was = at[q->v];
            for (j = 0; j < m; j++) { at[q->v] = j; if (!(k[n++] = fill(r, q->k[0], b, at))) return NULL; }
            at[q->v] = was;
        } else if (!(k[n++] = fill(r, q, b, at))) return NULL;
    }
    return rebuilt(p, k, n);
}

/* ------------------------------------------------------------- rewriting */

static int depth;
#define ready(t, rules_, seconds) (allow(rules_, seconds), (void)(holesOpen = has_hole(t)))
static clock_t deadline;                /* and no longer than this */
static void allow(long rules_, double seconds) { tooBig = 0; fuel = rules_; depth = 0; rulesUsed = 0; deadline = clock() + (clock_t)(seconds * CLOCKS_PER_SEC); }
#define MAXDEPTH 4000

static Term *settle(Term *t);

static int free_in(const Term *t, int name)
{
    int i;
    if (t->op == name && !t->n) return 1;
    if (t->op == O_FN && free_in(t->k[0], name)) return 0;
    for (i = 0; i < t->n; i++) if (free_in(t->k[i], name)) return 1;
    return 0;
}

/* t with the names replaced; inner functions keep their own letters */
static Term *swap_names(Term *t, const int *name, Term **with, int n)
{
    Term *c;
    int i, j, live[MAXVARS], m = 0;
    Term *w[MAXVARS];
    if (is_sym(t)) { for (i = 0; i < n; i++) if (t->op == name[i]) return with[i]; return t; }
    if (!t->n) return t;
    if (t->op == O_FN) {
        Term *in = t->k[0], *body = t->k[1];
        for (i = 0; i < n; i++) if (!free_in(in, name[i]) && free_in(body, name[i])) { live[m] = name[i]; w[m++] = with[i]; }
        if (!m) return t;
        if (is_sym(in)) for (j = 0; j < m; j++) if (free_in(w[j], in->op)) {
            char fresh[80];                     /* the input uses the same letter: rename ours */
            int k, old = in->op, clash = 1;
            Term *nw = NULL;
            for (k = 1; clash; k++) {
                snprintf(fresh, sizeof fresh, "%.60s_%d", opName[old], k);
                nw = sym(fresh);
                for (clash = free_in(body, nw->op), i = 0; i < m; i++) clash |= free_in(w[i], nw->op);
            }
            body = swap_names(body, &old, &nw, 1);
            in = nw;
            break;
        }
        return mk2(O_FN, in, swap_names(body, live, w, m));
    }
    c = raw(t->op, t->n);
    c->v = t->v;
    for (i = 0; i < t->n; i++) c->k[i] = swap_names(t->k[i], name, with, n);
    for (i = 0; i < n; i++) if (c->op == name[i]) return apply(with[i], c->k, c->n);
    return rebuilt(t, c->k, c->n);
}

static int fit_input(const Term *p, Term *t, int *name, Term **with, int *n)
{
    int i;
    if (is_sym(p)) {
        for (i = 0; i < *n; i++) if (name[i] == p->op) return same(with[i], t);
        if (*n == MAXVARS) return 0;
        name[*n] = p->op; with[(*n)++] = t;
        return 1;
    }
    if (p->op != t->op || p->n != t->n || p->v != t->v) return 0;
    for (i = 0; i < p->n; i++) if (!fit_input(p->k[i], t->k[i], name, with, n)) return 0;
    return 1;
}

static int order_of(const Term *a, const Term *b)      /* symbols first, then the rest by name */
{
    int i, c;
    if (is_sym(a) != is_sym(b)) return is_sym(a) ? -1 : 1;
    if (a->op != b->op) return strcmp(opName[a->op], opName[b->op]);
    if (a->v != b->v) return a->v < b->v ? -1 : 1;
    for (i = 0; i < a->n && i < b->n; i++) if ((c = order_of(a->k[i], b->k[i])) != 0) return c;
    return a->n - b->n;
}

static Term *try_rule(Rule *r, Term *t)
{
    Binds b;
    int at[26], i;
    Term *c;
    if (r->lhs->op != t->op) return NULL;
    memset(b.slot, 0, sizeof b.slot);
    for (i = 0; i < 26; i++) b.len[i] = at[i] = -1;
    if (!match(r, r->lhs, t, &b)) return NULL;
    if (r->cond) {
        if (!(c = fill(r, r->cond, &b, at)) || (c = settle(c))->op != O_TRUE) return NULL;
        for (i = 0; i < 26; i++) at[i] = -1;
    }
    return fill(r, r->rhs, &b, at);
}

/* a rule such as 5& -> 6 fits any stretch of a written line: 5 & 7 becomes 6 7 */
static Term *try_loose(Rule *r, Term *t)
{
    Term *p[MAXFLAT + 2], *w[MAXFLAT + 2], *c, **k;
    int np = 0, n = 0, i, j, at[26];
    Binds b;
    if (level_of(t) == 20 && !is_bare(t)) return NULL;
    flat(r->lhs, p, &np, 0); flat(t, w, &n, 0);
    if (np >= MAXFLAT || n >= MAXFLAT) return NULL;
    for (i = 0; i + np <= n; i++) {
        memset(b.slot, 0, sizeof b.slot);
        for (j = 0; j < 26; j++) b.len[j] = at[j] = -1;
        for (j = 0; j < np && match(r, p[j], w[i + j], &b); j++) ;
        if (j < np) continue;
        if (r->cond && (!(c = fill(r, r->cond, &b, at)) || settle(c)->op != O_TRUE)) continue;
        for (j = 0; j < 26; j++) at[j] = -1;
        if (!(c = fill(r, r->rhs, &b, at))) continue;
        k = take((n + 1) * sizeof *k);
        memcpy(k, w, i * sizeof *k); k[i] = c; memcpy(k + i + 1, w + i + np, (n - i - np) * sizeof *k);
        return phrase(k, n - np + 1);
    }
    return NULL;
}
static Term *try_any(Rule *r, Term *t) { return r->loose ? try_loose(r, t) : try_rule(r, t); }

/* your own rules: those on the canvas, then those you added to the net */
static Term *by_yours(Term *t, int *concept, Rule **which)
{
    int i;
    Term *c;
    for (i = 0; i < nmine; i++) if ((c = try_any(mine[i], t)) != NULL) { *concept = -2; *which = mine[i]; return c; }
    for (i = 0; i < nfirsts; i++) if ((c = try_any(firsts[i], t)) != NULL) { *concept = firsts[i]->concept; *which = firsts[i]; return c; }
    return NULL;
}

/* The first rule that fits t itself, not its parts. concept: where it came from,
 * -2 for a rule on the canvas. */
static Term *rewrite(Term *t, int *concept, Rule **which)
{
    static int from[MAXOPS + 1], order[MAXRULES];
    int i;
    Term *c;
    static unsigned turns;
    if (fuel <= 0) return NULL;
    if (!(++turns & 1023) && clock() > deadline) { fuel = 0; return NULL; }
    if ((c = by_yours(t, concept, which)) != NULL) goto done;
    if (t->op == O_NUM) return NULL;
    for (i = 0; i < nlooses; i++) if ((c = try_loose(looses[i], t)) != NULL) { *concept = looses[i]->concept; *which = looses[i]; goto done; }
    if (!rulesSorted) {                      /* rules by the operation they start with */
        int n = 0, op;
        for (op = 0; op < MAXOPS; op++) { from[op] = n; for (i = 0; i < nrules; i++) if (rules[i]->lhs->op == op && !rules[i]->look && !rules[i]->yours && !rules[i]->loose) order[n++] = i; }
        from[MAXOPS] = n;
        rulesSorted = 1;
    }
    for (i = from[t->op]; i < from[t->op + 1]; i++)
        if ((c = try_rule(rules[order[i]], t)) != NULL) { *which = rules[order[i]]; *concept = (*which)->concept; goto done; }
    if (t->op == O_BEFORE && t->n == 2) {
        c = raw(order_of(t->k[0], t->k[1]) < 0 ? O_TRUE : O_FALSE, 0);
        *concept = owner[O_BEFORE] - 1; *which = NULL;
        goto done;
    }
    if (t->op == O_APPLY && t->k[0]->op == O_FN && t->n == 2 && !(holesOpen && has_hole(t->k[1]))) {
        int name[MAXVARS], n = 0;
        Term *with[MAXVARS];
        if (fit_input(t->k[0]->k[0], t->k[1], name, with, &n)) {
            c = swap_names(t->k[0]->k[1], name, with, n);
            *concept = functionConcept; *which = NULL;
            goto done;
        }
    }
    return NULL;
done:
    fuel--; rulesUsed++;
    return c;
}

/* x is only a stand-in inside x -> ..., derivative(.., x) and the like */
static int stands_in(const Term *t, int i)
{
    int j;
    if (t->op == O_FN) return i == 0;
    if (isBinder[t->op] && is_sym(t->k[i])) return 1;
    if (isBinder[t->op]) for (j = 0; j < nmine; j++)
        if (is_sym(mine[j]->lhs) && mentions(t->k[t->n > 1 ? 1 : 0], mine[j]->lhs)) return 1;
    return 0;
}

static Term *with_part(Term *t, int i, Term *part)
{
    Term *c = raw(t->op, t->n);
    c->v = t->v;
    memcpy(c->k, t->k, t->n * sizeof *t->k);
    c->k[i] = part;
    return rebuilt(t, c->k, c->n);
}

/* the outermost place where one of your own rules fits: they never wait for the net */
static Term *find_yours(Term *t, int *concept, Rule **r)
{
    int i;
    Term *c;
    long f = fuel, u = rulesUsed;
    if (!nmine && !nfirsts) return NULL;
    c = by_yours(t, concept, r);
    if (fuel > 0) { fuel = f; rulesUsed = u; }
    if (c) return t;
    if (depth > MAXDEPTH) return NULL;
    depth++;
    for (i = 0, c = NULL; i < t->n && !c; i++) if (!stands_in(t, i)) c = find_yours(t->k[i], concept, r);
    depth--;
    return c;
}
static Term *replace_at(Term *t, const Term *spot, Term *with);

static int allowed(int concept, int only) { return concept == only || (concept >= 0 && only >= 0 && concepts[only].allow[concept]); }

/* rewrite until nothing fits, with the rules of one concept (or all, if -1) */
static Term *settle_by(Term *t, int only)
{
    int i, concept, changed;
    Rule *r;
    Term *c;
    if (++depth > MAXDEPTH) { fuel = 0; depth--; return t; }
    do {
        while ((c = find_yours(t, &concept, &r)) != NULL && fuel > 0) {
            if (only != -1) { depth--; return t; }
            t = replace_at(t, c, rewrite(c, &concept, &r));
        }
        while ((c = rewrite(t, &concept, &r)) != NULL) {
            if (only != -1 && !allowed(concept, only)) { rulesUsed--; break; }
            t = c;
            if ((nmine || nfirsts) && find_yours(t, &concept, &r)) break;
        }
        if (c && (nmine || nfirsts) && find_yours(t, &concept, &r)) { changed = 1; continue; }
        changed = 0;
        for (i = 0; i < t->n && fuel > 0; i++) {
            if (stands_in(t, i)) continue;
            c = settle_by(t->k[i], only);
            if (c != t->k[i]) { t = with_part(t, i, c); changed = 1; if (i >= t->n) break; }
        }
    } while (changed && fuel > 0);
    depth--;
    return t;
}

static Term *settle(Term *t)                    /* used for conditions */
{
    long used = rulesUsed;
    t = settle_by(t, -1);
    rulesUsed = used;
    return t;
}

/* the outermost, leftmost place where a rule fits */
static Term *find_any(Term *t, int *concept, Rule **r)
{
    int i;
    Term *c;
    long f = fuel, u = rulesUsed;
    if ((c = rewrite(t, concept, r)) != NULL) { fuel = f; rulesUsed = u; return t; }
    if (depth > MAXDEPTH) return NULL;
    depth++;
    for (i = 0, c = NULL; i < t->n && !c; i++) if (!stands_in(t, i)) c = find_any(t->k[i], concept, r);
    depth--;
    return c;
}
static Term *find_next(Term *t, int *concept, Rule **r) { Term *c = find_yours(t, concept, r); return c ? c : find_any(t, concept, r); }

static int is_finished(Term *t) { int c; Rule *r; return !find_next(t, &c, &r) && fuel > 0; }       /* no rule fits anywhere in it */

/* everywhere one concept fits, outermost first, and let it run to its end there */
static Term *sweep(Term *t, int only)
{
    int i, concept;
    Rule *r;
    Term *c = rewrite(t, &concept, &r);
    if (c && concept == only) return settle_by(c, only);
    if (c) rulesUsed--;
    if (++depth > MAXDEPTH) { depth--; return t; }
    for (i = 0; i < t->n && fuel > 0; i++) if (!stands_in(t, i)) {
        c = sweep(t->k[i], only);
        if (c != t->k[i]) t = with_part(t, i, c);
        if (i >= t->n) break;
    }
    depth--;
    return t;
}

static Term *replace_at(Term *t, const Term *spot, Term *with)
{
    int i;
    Term *c;
    if (t == spot) return with;
    for (i = 0; i < t->n; i++) if ((c = replace_at(t->k[i], spot, with)) != t->k[i]) return with_part(t, i, c);
    return t;
}

/* One step. whole: let one idea finish everywhere it applies, instead of using
 * a single rule once. Returns NULL if nothing fits. */
static Term *step(Term *t, int whole, int *concept, Rule **r)
{
    Term *spot, *c;
    int k;
    Rule *q;
    ready(t, 5000000, 2);
    spot = find_next(t, concept, r);
    if (!spot) return NULL;
    if (whole && *concept != -2 && !(*r && (*r)->yours)) return sweep(t, *concept);
    c = rewrite(spot, &k, &q);
    return replace_at(t, spot, c);
}

/* --------------------------------------------------------------- the net */

static char netError[300];

static void trim(char *s)
{
    int n = (int)strlen(s);
    while (n && isspace((unsigned char)s[n - 1])) s[--n] = 0;
}

static void note_ops(const Term *t, int concept, int *dep, int trial)
{
    int i;
    int op = t->op;
    if (op == O_ROW) op = O_MATRIX;
    if (op == O_APPLY) op = O_FN;
    if (op == O_NUM || op == O_TENS) op = O_S;
    if (op == O_WORD) op = t->v == O_SUB ? O_ADD : (int)t->v;
    if (op != O_HOLE && op != O_TEX && op != O_VAR && op != O_ELL && op != O_RULE && op != O_SEQ && !(is_sym(t) && !owner[op] && !trial)) {
        if (t->n && op >= O_FIRSTNAME) isFn[op] = 1;
        if (!(is_sym(t) && one_letter(opName[op]))) {
            if (!owner[op]) owner[op] = concept + 1;
            if (!trial) dep[owner[op] - 1] = 1;
        }
    }
    for (i = 0; i < t->n; i++) note_ops(t->k[i], concept, dep, trial);
}

/* Read the net. The format is described at the top of mathnet.txt. */
static int load_net(char *text)
{
    static Arena forever;
    Arena *old = arena;
    Let let[64];
    int nlet = 0, line = 0, i, j, d, dep[MAXCONCEPTS];
    char *p = text, *e;
    Concept *c = NULL;
    clear_arena(&forever);
    arena = &forever;
    for (i = 0; i < nrules; i++) free(rules[i]);
    nrules = nconcepts = 0; netError[0] = 0;
    memset(owner, 0, sizeof owner); memset(isFn, 0, sizeof isFn); memset(isHelper, 0, sizeof isHelper);
    memset(isBinder, 0, sizeof isBinder); memset(isScalarOp, 0, sizeof isScalarOp);
    memset(concepts, 0, sizeof concepts); memset(dep, 0, sizeof dep);
    functionConcept = -1; rulesSorted = 0; nfirsts = nlooses = nNetLooks = nFirstLooks = 0;

    for (; *p && !netError[0]; p = e) {
        Reader r;
        Term *t;
        for (e = p; *e && *e != '\n'; e++) ;
        if (*e) *e++ = 0;
        line++;
        trim(p);
        while (*p == ' ' || *p == '\t') p++;
        if (!*p || !strncmp(p, "//", 2)) continue;
        if (*p == '#') {
            char *bar;
            if (nconcepts == MAXCONCEPTS) { snprintf(netError, sizeof netError, "Line %d: too many ideas.", line); break; }
            c = &concepts[nconcepts++];
            c->firstRule = nrules; nlet = 0;
            memset(dep, 0, sizeof dep);
            for (p++; *p == ' '; p++) ;
            if ((bar = strchr(p, '|')) != NULL) { snprintf(c->also, sizeof c->also, "%s", bar + 1); *bar = 0; trim(p); }
            snprintf(c->name, sizeof c->name, "%s", p);
            continue;
        }
        if (!c) { snprintf(netError, sizeof netError, "Line %d: start with a line like \"# name\".", line); break; }
        if (*p == '"') {
            snprintf(c->says, sizeof c->says, "%s", p + 1);
            if ((p = strrchr(c->says, '"')) != NULL) *p = 0;
            continue;
        }
        if (!strncmp(p, "with ", 5)) {
            char *w = strtok(p + 5, ",");
            for (; w && c->nwith < 8; w = strtok(NULL, ",")) {
                while (*w == ' ') w++;
                trim(w);
                snprintf(c->with[c->nwith++], sizeof c->with[0], "%s", w);
            }
        } else if (!strncmp(p, "try ", 4) || !strncmp(p, "make ", 5)) {
            c->made = *p == 'm';                /* make: put the finished thing on the canvas */
            p = strchr(p, ' ') + 1;
            snprintf(c->trial, sizeof c->trial, "%s", p);
            t = read_term(&r, p, 0);
            if (!t) { snprintf(netError, sizeof netError, "Line %d: %s", line, r.err); break; }
            note_ops(t, nconcepts - 1, dep, 1);
        } else if (!strncmp(p, "let ", 4)) {
            char *w = strtok(p + 4, " \t"), *names[32];
            int n = 0, kind = -1;
            for (; w && strcmp(w, "be"); w = strtok(NULL, " \t")) if (n < 32) names[n++] = w;
            if (w) w = strtok(NULL, " \t");
            for (i = 0; w && i < NKINDS; i++) if (!strcmp(w, kindName[i])) kind = i;
            if (kind < 0) { snprintf(netError, sizeof netError, "Line %d: write it like \"let m n be number\".", line); break; }
            for (i = 0; i < n && nlet < 64; i++) { let[nlet].op = op_id(names[i]); let[nlet++].kind = kind; }
        } else if (!strncmp(p, "helper ", 7) || !strncmp(p, "binder ", 7) || !strncmp(p, "scalar ", 7)) {
            char *flag = *p == 'h' ? isHelper : *p == 'b' ? isBinder : isScalarOp, *w;
            for (w = strtok(p + 7, " \t"); w; w = strtok(NULL, " \t")) flag[op_id(w)] = 1;
        } else if (!strcmp(p, "first")) c->first = 1;       /* these rules come before all others */
        else {
            Rule *q;
            if (!strncmp(p, "rule ", 5)) p += 5;
            t = read_term(&r, p, 1);
            if (!t || t->op != O_RULE) { snprintf(netError, sizeof netError, "Line %d: %s", line, t ? "this is not a rule; it needs an arrow." : r.err); break; }
            if (nrules == MAXRULES) { snprintf(netError, sizeof netError, "Line %d: too many rules.", line); break; }
            q = malloc(sizeof *q);
            if (!make_rule(q, t, let, nlet, nconcepts - 1)) { free(q); snprintf(netError, sizeof netError, "Line %d: the left side of that rule fits everything.", line); break; }
            rules[nrules++] = q; c->nrules++;
            if (q->look) {                      /* a way of drawing is not what an idea is built from */
                int to = c->first ? nFirstLooks++ : nNetLooks;
                memmove(netLooks + to + 1, netLooks + to, (nNetLooks++ - to) * sizeof *netLooks);
                netLooks[to] = q;
                if (q->lhs->op >= O_FIRSTNAME && q->lhs->n && !owner[q->lhs->op] && strcmp(c->name, "notation")) { owner[q->lhs->op] = nconcepts; isFn[q->lhs->op] = 1; }
                continue;
            }
            if (c->first) { q->yours = 1; firsts[nfirsts++] = q; }
            else if (q->loose) looses[nlooses++] = q;
            note_ops(q->lhs, nconcepts - 1, dep, 0); note_ops(q->rhs, nconcepts - 1, dep, 0);
            if (q->cond) note_ops(q->cond, nconcepts - 1, dep, 0);
        }
        /* what this idea is built from: whoever introduced the operations it uses */
        c->ndeps = 0;
        for (i = 0; i < nconcepts - 1; i++) if (dep[i] && c->ndeps < 24) c->deps[c->ndeps++] = i;
    }
    for (i = 0; i < nconcepts; i++) {
        Concept *q = &concepts[i];
        char all[MAXCONCEPTS] = { 0 };
        if (!strcmp(q->name, "function")) functionConcept = i;
        for (j = 0; j < q->nwith; j++) {
            for (d = 0; d < nconcepts && strcmp(concepts[d].name, q->with[j]); d++) ;
            if (d == nconcepts) snprintf(netError, sizeof netError, "%.60s: there is no idea called \"%.60s\".", q->name, q->with[j]);
            else q->allow[d] = 1;
        }
        /* leave out what another ingredient already brings along */
        for (j = 0; j < q->ndeps; j++) {
            int a, b;
            char reach[MAXCONCEPTS] = { 0 };
            reach[q->deps[j]] = 1;
            for (a = q->deps[j]; a >= 0; a--) if (reach[a]) for (b = 0; b < concepts[a].ndeps; b++) reach[concepts[a].deps[b]] = 1;
            for (a = 0; a < nconcepts; a++) if (reach[a] && a != q->deps[j]) all[a] = 1;
        }
        for (j = d = 0; j < q->ndeps; j++) if (!all[q->deps[j]]) q->deps[d++] = q->deps[j];
        q->ndeps = d;
        if (!d && i) { q->deps[0] = 0; q->ndeps = 1; }          /* everything is made of symbols */
        q->level = 0;
        for (j = 0; j < q->ndeps; j++) if (concepts[q->deps[j]].level >= q->level) q->level = concepts[q->deps[j]].level + 1;
    }
    arena = old;
    return !netError[0];
}

static int find_concept(const char *name) { int i; for (i = 0; i < nconcepts; i++) if (!strcmp(concepts[i].name, name)) return i; return -1; }

/* ------------------------------------------------------- numeric values */

/* For drawing shapes and curves, and for the tests. Never used to rewrite. */
typedef struct { int name; double v; } Known;
static double value_of(const Term *t, const Known *k, int nk)
{
    int i;
    double a, b;
    if (t->op == O_NUM) return (double)t->v;
    if (is_sym(t)) {
        for (i = 0; i < nk; i++) if (k[i].name == t->op) return k[i].v;
        if (!strcmp(opName[t->op], "pi")) return 3.14159265358979323846;
        if (!strcmp(opName[t->op], "e")) return 2.71828182845904523536;
        return NAN;
    }
    if (t->n == 1) {
        a = value_of(t->k[0], k, nk);
        if (t->op == O_NEG) return -a;
        if (t->op == O_S) return a + 1;
        if (!strcmp(opName[t->op], "sqrt") || !strcmp(opName[t->op], "surd")) return sqrt(a);
        if (!strcmp(opName[t->op], "sin")) return sin(a);
        if (!strcmp(opName[t->op], "cos")) return cos(a);
        if (!strcmp(opName[t->op], "exp")) return exp(a);
        if (!strcmp(opName[t->op], "ln")) return log(a);
        if (!strcmp(opName[t->op], "expand")) return a;
        return NAN;
    }
    if (t->n == 2) {
        a = value_of(t->k[0], k, nk); b = value_of(t->k[1], k, nk);
        switch (t->op) {
        case O_ADD: return a + b;
        case O_SUB: return a - b;
        case O_MUL: return a * b;
        case O_DIV: return a / b;
        case O_POW: return pow(a, b);
        }
    }
    return NAN;
}
