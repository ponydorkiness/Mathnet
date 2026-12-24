/* latex.c - lays out LaTeX, and finds the LaTeX for everything there is.
 * Included by look.c. The letters and empty boxes in it are parts of the term,
 * so they can be clicked, typed over and rewritten like anything else. A command
 * it does not know is drawn as its name; nothing is ever refused. */

enum { A_ORD, A_KID, A_BIN, A_REL, A_OPEN, A_CLOSE, A_PUNCT, A_BIG, A_INT, A_WORD, A_GAP };
typedef struct { int cls; Box *b, *up, *low; const Term *kid; double gap; int minus, need, fence, frac, fake; } Atom;
typedef struct {
    const char *p, *slot;               /* where we are; the letters that stand for something */
    const Term *arg[MAXSLOTS];          /* what each of them is; NULL: only a letter */
    int nidx[MAXSLOTS], need[MAXSLOTS]; /* a_i, a_ij: a list or a grid of things; needs brackets below this level */
    char fake[MAXSLOTS];                /* not a part of the object */
    const Term *whole;
    int at[2], holes, deep;
} Tex;

static const struct { const char *name; WCHAR c; char cls; } signs[] = {
    { "alpha", 0x3B1, A_ORD }, { "beta", 0x3B2, A_ORD }, { "gamma", 0x3B3, A_ORD }, { "delta", 0x3B4, A_ORD }, { "epsilon", 0x3B5, A_ORD }, { "varepsilon", 0x3B5, A_ORD }, { "zeta", 0x3B6, A_ORD },
    { "eta", 0x3B7, A_ORD }, { "theta", 0x3B8, A_ORD }, { "iota", 0x3B9, A_ORD }, { "kappa", 0x3BA, A_ORD }, { "lambda", 0x3BB, A_ORD }, { "mu", 0x3BC, A_ORD }, { "nu", 0x3BD, A_ORD }, { "xi", 0x3BE, A_ORD },
    { "pi", 0x3C0, A_ORD }, { "rho", 0x3C1, A_ORD }, { "sigma", 0x3C3, A_ORD }, { "tau", 0x3C4, A_ORD }, { "upsilon", 0x3C5, A_ORD }, { "phi", 0x3C6, A_ORD }, { "varphi", 0x3C6, A_ORD }, { "chi", 0x3C7, A_ORD },
    { "psi", 0x3C8, A_ORD }, { "omega", 0x3C9, A_ORD }, { "Gamma", 0x393, A_ORD }, { "Delta", 0x394, A_ORD }, { "Theta", 0x398, A_ORD }, { "Lambda", 0x39B, A_ORD }, { "Xi", 0x39E, A_ORD }, { "Pi", 0x3A0, A_ORD },
    { "Sigma", 0x3A3, A_ORD }, { "Phi", 0x3A6, A_ORD }, { "Psi", 0x3A8, A_ORD }, { "Omega", 0x3A9, A_ORD }, { "infty", 0x221E, A_ORD }, { "partial", 0x2202, A_ORD }, { "nabla", 0x2207, A_ORD },
    { "emptyset", 0x2205, A_ORD }, { "varnothing", 0x2205, A_ORD }, { "forall", 0x2200, A_ORD }, { "exists", 0x2203, A_ORD }, { "neg", 0xAC, A_ORD }, { "lnot", 0xAC, A_ORD }, { "hbar", 0x210F, A_ORD }, { "ell", 0x2113, A_ORD },
    { "ldots", 0x2026, A_ORD }, { "dots", 0x2026, A_ORD }, { "cdots", 0x22EF, A_ORD }, { "vdots", 0x22EE, A_ORD }, { "ddots", 0x22F1, A_ORD }, { "angle", 0x2220, A_ORD }, { "triangle", 0x25B3, A_ORD }, { "degree", 0xB0, A_ORD }, { "top", 0x22A4, A_ORD }, { "bot", 0x22A5, A_ORD },
    { "star", 0x22C6, A_BIN }, { "ast", 0x2217, A_BIN }, { "bullet", 0x2022, A_BIN }, { "circ", 0x2218, A_BIN }, { "cdot", 0x22C5, A_BIN }, { "times", 0xD7, A_BIN }, { "div", 0xF7, A_BIN }, { "pm", 0xB1, A_BIN }, { "mp", 0x2213, A_BIN },
    { "oplus", 0x2295, A_BIN }, { "ominus", 0x2296, A_BIN }, { "otimes", 0x2297, A_BIN }, { "odot", 0x2299, A_BIN }, { "cup", 0x222A, A_BIN }, { "cap", 0x2229, A_BIN }, { "land", 0x2227, A_BIN }, { "wedge", 0x2227, A_BIN },
    { "lor", 0x2228, A_BIN }, { "vee", 0x2228, A_BIN }, { "setminus", 0x2216, A_BIN }, { "diamond", 0x22C4, A_BIN },
    { "leq", 0x2264, A_REL }, { "le", 0x2264, A_REL }, { "geq", 0x2265, A_REL }, { "ge", 0x2265, A_REL }, { "neq", 0x2260, A_REL }, { "ne", 0x2260, A_REL }, { "approx", 0x2248, A_REL }, { "equiv", 0x2261, A_REL }, { "sim", 0x223C, A_REL },
    { "simeq", 0x2243, A_REL }, { "cong", 0x2245, A_REL }, { "propto", 0x221D, A_REL }, { "in", 0x2208, A_REL }, { "notin", 0x2209, A_REL }, { "ni", 0x220B, A_REL }, { "subset", 0x2282, A_REL }, { "subseteq", 0x2286, A_REL },
    { "supset", 0x2283, A_REL }, { "supseteq", 0x2287, A_REL }, { "to", 0x2192, A_REL }, { "rightarrow", 0x2192, A_REL }, { "leftarrow", 0x2190, A_REL }, { "leftrightarrow", 0x2194, A_REL }, { "mapsto", 0x21A6, A_REL },
    { "Rightarrow", 0x21D2, A_REL }, { "implies", 0x21D2, A_REL }, { "Leftarrow", 0x21D0, A_REL }, { "Leftrightarrow", 0x21D4, A_REL }, { "iff", 0x21D4, A_REL }, { "vdash", 0x22A2, A_REL }, { "models", 0x22A8, A_REL },
    { "perp", 0x22A5, A_REL }, { "parallel", 0x2225, A_REL }, { "mid", '|', A_REL }, { "uparrow", 0x2191, A_REL }, { "downarrow", 0x2193, A_REL }, { "ll", 0x226A, A_REL }, { "gg", 0x226B, A_REL },
    { "sum", 0x2211, A_BIG }, { "prod", 0x220F, A_BIG }, { "bigcup", 0x22C3, A_BIG }, { "bigcap", 0x22C2, A_BIG }, { "int", 0x222B, A_INT }, { "iint", 0x222C, A_INT }, { "oint", 0x222E, A_INT },
    { "langle", 0x27E8, A_OPEN }, { "rangle", 0x27E9, A_CLOSE }, { "lfloor", 0x230A, A_OPEN }, { "rfloor", 0x230B, A_CLOSE }, { "lceil", 0x2308, A_OPEN }, { "rceil", 0x2309, A_CLOSE }, { "|", 0x2016, A_ORD } };

/* the letters of a bracket: N is a double bar, < > angles, f F floor, c C ceiling */
static int tex_fence(Tex *x)
{
    static const struct { const char *n; char c; } f[] = { { "|", 'N' }, { "Vert", 'N' }, { "lVert", 'N' }, { "rVert", 'N' }, { "vert", '|' }, { "lvert", '|' }, { "rvert", '|' }, { "{", '{' }, { "}", '}' }, { "lbrace", '{' }, { "rbrace", '}' },
        { "langle", '<' }, { "rangle", '>' }, { "lfloor", 'f' }, { "rfloor", 'F' }, { "lceil", 'c' }, { "rceil", 'C' } };
    char c[32];
    int i, n;
    while (*x->p == ' ') x->p++;
    if (!*x->p) return '.';
    if (*x->p != '\\') return *x->p++;
    n = tex_word(x->p, c);
    if (!c[0]) { c[0] = x->p[1]; c[1] = 0; }
    x->p += n;
    for (i = 0; i < (int)(sizeof f / sizeof *f); i++) if (!strcmp(f[i].n, c)) return f[i].c;
    return '.';
}

static int tex_at(const Tex *x, const char *w) { size_t n = strlen(w); return !strncmp(x->p, w, n) && !isalpha((unsigned char)x->p[n]); }
static int tex_stop(const Tex *x, const char *stop)
{
    return !*x->p || *x->p == '}' || (*x->p != '\\' && strchr(stop, *x->p)) || *x->p == '&' || (x->p[0] == '\\' && x->p[1] == '\\') || tex_at(x, "\\right") || tex_at(x, "\\end");
}

static Box *tex_row(Tex *x, double size, const char *stop, int *level);
static int tex_atom(Tex *x, double size, Atom *a);

static Box *atom_box(Atom *a, double size, int level)
{
    Box *b;
    if (!a->kid) return a->b;
    b = typeset(a->kid, size, level && a->need >= 0 ? a->need : level);
    if (a->fake) b->t = NULL;
    return b;
}

/* the letter with this number, a_ij being the one for the row and column we are at */
static int tex_kid(Tex *x, int i, Atom *a)
{
    const Term *t = x->arg[i];
    int d;
    if (x->nidx[i]) while (*x->p == ' ') x->p++;
    if (x->nidx[i] && *x->p == '_') { x->p++; if (*x->p == '{') while (*x->p && *x->p++ != '}') ; else if (*x->p) x->p++; }
    for (d = 0; d < x->nidx[i] && d < 2 && x->at[d] >= 0; d++) { if (x->at[d] >= t->n) return 0; t = t->k[x->at[d]]; }
    a->cls = A_KID; a->kid = t; a->fake = x->fake[i]; a->need = x->need[i];
    if (x->nidx[i]) a->need = x->whole && x->whole->op == O_SEQ && x->at[0] >= 0 && x->at[0] < x->whole->n ? seq_level(x->whole, x->at[0]) : 1;
    return 1;
}
static int tex_indexed(const Tex *x)            /* the number of the letter here if it is a list, or -1 */
{
    const char *at = isalpha((unsigned char)*x->p) ? strchr(x->slot, *x->p) : NULL;
    return at && x->arg[at - x->slot] && x->nidx[at - x->slot] ? (int)(at - x->slot) : -1;
}
static int tex_dots(const Tex *x) { return tex_at(x, "\\dots") ? 5 : tex_at(x, "\\ldots") || tex_at(x, "\\cdots") || tex_at(x, "\\vdots") ? 6 : 0; }

static Box *tex_arg(Tex *x, double size)        /* {...}, or the one thing that follows */
{
    Atom a;
    Box *b;
    while (*x->p == ' ') x->p++;
    if (*x->p == '{') { x->p++; b = tex_row(x, size, "", NULL); if (*x->p == '}') x->p++; return b; }
    if (tex_stop(x, "") || !tex_atom(x, size, &a)) return box(B_GROUP, size);
    return atom_box(&a, size, 0);
}

static void tex_text(Tex *x, char *out, int cap)       /* the words inside { } */
{
    int n = 0;
    while (*x->p == ' ') x->p++;
    if (*x->p == '{') { for (x->p++; *x->p && *x->p != '}'; x->p++) if (n < cap - 1) out[n++] = *x->p; if (*x->p) x->p++; }
    out[n] = 0;
}

static Box *over_line(Box *in, double size, int below)
{
    Box *g = box(B_GROUP, size), *l = box(B_LINE, size);
    add(g, in, 0);
    l->w = in->w; l->a = l->d = 0.03 * size;
    put_at(g, l, 0, below ? in->d + 0.08 * size : -in->a - 0.02 * size);
    return g;
}

#define MAXGRID 64
static Box *tex_grid(Tex *x, double size, const char *env)
{
    Box **cell = malloc(MAXGRID * MAXGRID * sizeof *cell), *g = box(B_GROUP, size);
    double cw[MAXGRID] = { 0 }, ra[MAXGRID], rd[MAXGRID], h = 0, y, w;
    int cols[MAXGRID] = { 0 }, n = 0, i, j, m = 0, cases = !strcmp(env, "cases"), many;
    char name[32];
    const char *f, *from;
#define CELL(i, j) cell[(i) * MAXGRID + (j)]
    while (*x->p == ' ') x->p++;
    if (x->at[0] < 0 && (many = tex_indexed(x)) >= 0) {     /* a_{ij} & \dots \\ \dots: as many as there are */
        const Term *t = x->arg[many];
        int grid = x->nidx[many] > 1, across = 0, r, c;
        from = x->p;
        for (f = x->p; *f && strncmp(f, "\\end", 4) && strncmp(f, "\\\\", 2); f++) across |= *f == '&';
        r = grid || !across ? t->n : 1; c = grid ? r ? t->k[0]->n : 0 : across ? t->n : 1;
        if (r > MAXGRID) r = MAXGRID;
        if (c > MAXGRID) c = MAXGRID;
        for (n = 0; n < r; n++) for (j = 0; j < c; j++) {
            x->p = from; x->at[0] = !grid && across ? j : n; x->at[1] = j;
            CELL(n, cols[n]++) = tex_row(x, size, "", NULL);
        }
        x->at[0] = x->at[1] = -1;
        while (*x->p && !tex_at(x, "\\end")) x->p++;
    } else {
        for (;;) {
            Box *b = tex_row(x, size, "", NULL);
            if (cols[n] < MAXGRID) CELL(n, cols[n]++) = b;
            if (*x->p == '&') { x->p++; continue; }
            if (x->p[0] == '\\' && x->p[1] == '\\') { x->p += 2; if (n < MAXGRID - 1) n++; while (*x->p == ' ') x->p++; if (tex_at(x, "\\end")) break; continue; }
            if (*x->p == '}') { x->p++; continue; }
            if (tex_at(x, "\\right")) { x->p += 6; continue; }
            break;
        }
        if (cols[n]) n++;
    }
    if (tex_at(x, "\\end")) { x->p += 4; tex_text(x, name, sizeof name); }
    for (i = 0; i < n; i++) {
        ra[i] = ASC * size * 0.9; rd[i] = DSC * size * 0.9;
        for (j = 0; j < cols[i]; j++) {
            if (CELL(i, j)->w > cw[j]) cw[j] = CELL(i, j)->w;
            if (CELL(i, j)->a > ra[i]) ra[i] = CELL(i, j)->a;
            if (CELL(i, j)->d > rd[i]) rd[i] = CELL(i, j)->d;
        }
        if (cols[i] > m) m = cols[i];
        h += ra[i] + rd[i] + (i ? 0.32 * size : 0);
    }
    for (i = 0, y = -AXIS * size - h / 2; i < n; i++) {
        y += ra[i];
        for (j = 0, w = 0; j < cols[i]; j++) { put_at(g, CELL(i, j), cases ? w : w + (cw[j] - CELL(i, j)->w) / 2, y); w += cw[j] + 0.75 * size; }
        y += rd[i] + 0.32 * size;
    }
    free(cell);
    for (j = 0, w = -0.75 * size; j < m; j++) w += cw[j] + 0.75 * size;
    if (w > g->w) g->w = w;
    f = cases ? "{." : !strcmp(env, "pmatrix") ? "()" : !strcmp(env, "vmatrix") ? "||" : !strcmp(env, "Vmatrix") ? "NN" : !strcmp(env, "Bmatrix") ? "{}" : !strcmp(env, "bmatrix") ? "[]" : NULL;
    return f ? fenced(g, f[0], f[1], size) : g;
}

/* one thing of the line; 0 if there was only a space */
static int tex_atom(Tex *x, double size, Atom *a)
{
    char c[32], s[64];
    int i, n;
    const char *at;
    memset(a, 0, sizeof *a);
    a->need = -1;
    while (*x->p == ' ') x->p++;
    if (tex_stop(x, "")) return 0;
    if (*x->p == '{') { a->b = tex_arg(x, size); return 1; }
    if (*x->p == '?') {
    hole:
        if (*x->p == '?') x->p++;
        for (i = 0, n = x->holes++; x->slot[i]; i++) if (x->slot[i] == '?' && !n--) break;
        return x->slot[i] && x->arg[i] && tex_kid(x, i, a);
    }
    if (isalpha((unsigned char)*x->p)) {
        at = strchr(x->slot, *x->p++);
        if (at && x->arg[at - x->slot]) return tex_kid(x, (int)(at - x->slot), a);
        s[0] = x->p[-1]; s[1] = 0; a->b = words(s, F_ITALIC, size);
        return 1;
    }
    if (isdigit((unsigned char)*x->p)) {
        for (n = 0; (isdigit((unsigned char)*x->p) || (*x->p == '.' && isdigit((unsigned char)x->p[1]))) && n < 40; ) s[n++] = *x->p++;
        s[n] = 0; a->b = words(s, F_ROMAN, size);
        return 1;
    }
    if (*x->p == '(' || *x->p == '[' || *x->p == '|') {         /* as tall as what is inside, if it is closed */
        Tex was = *x;
        char open = *x->p++, close = open == '(' ? ')' : open == '[' ? ']' : '|', stop[2] = { close, 0 };
        if (x->deep < 12) {
            Box *b;
            x->deep++;
            b = tex_row(x, size, stop, NULL);
            x->deep--;
            if (*x->p == close && b->kid) { x->p++; a->b = fenced(b, open, close, size); a->fence = 1; return 1; }
            *x = was; x->p++;
        }
        s[0] = open; s[1] = 0; a->b = words(s, F_ROMAN, size); a->cls = open == '|' ? A_REL : A_OPEN;
        return 1;
    }
    if (*x->p != '\\') {
        WCHAR w[2] = { (unsigned char)*x->p, 0 };
        char k = *x->p++;
        if (k == '-') { w[0] = 0x2212; a->minus = 1; }
        if (k == '*') w[0] = 0x2217;
        if (k == '\'') w[0] = 0x2032;
        a->b = wide(w, F_ROMAN, size);
        a->cls = strchr("+-*/", k) ? A_BIN : strchr("=<>:", k) ? A_REL : strchr(",;", k) ? A_PUNCT : k == ')' || k == ']' ? A_CLOSE : A_ORD;
        if (k == '/') a->cls = A_ORD;
        return 1;
    }
    n = tex_word(x->p, c);
    if (!c[0]) { c[0] = x->p[1]; c[1] = 0; }
    x->p += n;
    if (!strcmp(c, "box") || !strcmp(c, "square")) goto hole;
    if (!strcmp(c, "frac") || !strcmp(c, "dfrac") || !strcmp(c, "tfrac") || !strcmp(c, "binom")) {
        Box *g = box(B_GROUP, size), *u = tex_arg(x, size * 0.92), *d = tex_arg(x, size * 0.92), *l;
        double w = (u->w > d->w ? u->w : d->w) + 0.2 * size;
        put_at(g, u, (w - u->w) / 2 + 0.06 * size, -AXIS * size - 0.13 * size - u->d);
        put_at(g, d, (w - d->w) / 2 + 0.06 * size, -AXIS * size + 0.1 * size + d->a);
        if (c[0] != 'b') { l = box(B_LINE, size); l->w = w; l->a = l->d = 0.03 * size; put_at(g, l, 0.06 * size, -AXIS * size); g->w = w + 0.12 * size; }
        a->b = c[0] == 'b' ? fenced(g, '(', ')', size) : g; a->frac = c[0] != 'b';
        return 1;
    }
    if (!strcmp(c, "sqrt")) {
        Box *g = box(B_GROUP, size), *in, *b, *root = NULL;
        while (*x->p == ' ') x->p++;
        if (*x->p == '[') { x->p++; root = tex_row(x, size * 0.55, "]", NULL); if (*x->p == ']') x->p++; }
        in = tex_arg(x, size);
        b = box(B_ROOT, size); b->w = 0.62 * size + in->w; b->a = (in->a > ASC * size ? in->a : ASC * size) + 0.16 * size; b->d = in->d;
        if (root) { put_at(g, root, 0, -0.42 * size); g->w = root->w > 0.24 * size ? root->w - 0.24 * size : 0; }
        { double at_ = g->w; put_at(g, b, at_, 0); put_at(g, in, at_ + 0.56 * size, 0); }
        g->w += 0.06 * size; a->b = g;
        return 1;
    }
    if (!strcmp(c, "left")) {
        int open = tex_fence(x), close = '.', lv;
        Box *b = tex_row(x, size, "", &lv);
        while (*x->p && !tex_at(x, "\\right")) { if (*x->p == '\\' && x->p[1]) x->p++; x->p++; }
        if (*x->p) { x->p += 6; close = tex_fence(x); }
        a->b = fenced(b, (char)open, (char)close, size); a->fence = 1;
        return 1;
    }
    if (!strcmp(c, "begin")) { tex_text(x, s, sizeof s); a->b = tex_grid(x, size, s); return 1; }
    if (!strcmp(c, "mathbb")) {
        static const char from[] = "CHNPQRZ";
        static const WCHAR to[] = { 0x2102, 0x210D, 0x2115, 0x2119, 0x211A, 0x211D, 0x2124 };
        tex_text(x, s, sizeof s);
        if (s[0] && !s[1] && (at = strchr(from, s[0])) != NULL) { WCHAR w[2] = { to[at - from], 0 }; a->b = wide(w, F_ROMAN, size); } else a->b = words(s, F_ROMAN, size);
        return 1;
    }
    if (tex_plain(c)) { tex_text(x, s, sizeof s); a->b = words(s, !strcmp(c, "textit") ? F_ITALIC : F_ROMAN, size); a->cls = !strcmp(c, "operatorname") ? A_WORD : A_ORD; return 1; }
    if (!strcmp(c, "mathbf") || !strcmp(c, "mathcal") || !strcmp(c, "mathit") || !strcmp(c, "displaystyle")) { if (c[0] == 'd') return 0; a->b = tex_arg(x, size); return 1; }
    if (!strcmp(c, "overline") || !strcmp(c, "bar") || !strcmp(c, "underline")) { a->b = over_line(tex_arg(x, size), size, c[0] == 'u'); return 1; }
    if (!strcmp(c, "hat") || !strcmp(c, "vec") || !strcmp(c, "tilde") || !strcmp(c, "dot") || !strcmp(c, "ddot")) {
        WCHAR w[3] = { c[0] == 'h' ? '^' : c[0] == 'v' ? 0x2192 : c[0] == 't' ? '~' : '.', c[1] == 'd' ? '.' : 0, 0 };
        Box *g = box(B_GROUP, size), *in = tex_arg(x, size), *h = wide(w, F_ROMAN, size * (c[0] == 'v' ? 0.6 : 0.8));
        add(g, in, 0);
        h->a = h->d = 0; put_at(g, h, (in->w - h->w) / 2 + 0.04 * size, -in->a + (c[0] == 'h' ? 0.36 : c[0] == 'v' ? 0.06 : c[0] == 't' ? 0.2 : -0.02) * size);
        if (g->w < in->w) g->w = in->w;
        g->a += 0.16 * size; a->b = g;
        return 1;
    }
    if (!strcmp(c, "boxed")) {
        Box *in = tex_arg(x, size), *g = box(B_GROUP, size), *f = box(B_FRAME, size);
        f->w = in->w + 0.4 * size; f->a = in->a + 0.16 * size; f->d = in->d + 0.16 * size;
        add(g, f, 0.04 * size); put_at(g, in, 0.24 * size, 0); g->w += 0.04 * size; a->b = g;
        return 1;
    }
    if (!strcmp(c, "Box")) { Box *g = box(B_GROUP, size), *f = box(B_FRAME, size); f->w = 0.62 * size; f->a = 0.64 * size; f->d = 0.1 * size; add(g, f, 0.05 * size); g->w += 0.05 * size; a->b = g; return 1; }
    if (!strcmp(c, "bmod")) { a->b = words("mod", F_ROMAN, size); a->cls = A_BIN; return 1; }
    if (!strcmp(c, "overset") || !strcmp(c, "stackrel") || !strcmp(c, "underset")) {
        Box *u = tex_arg(x, size * 0.62), *in = tex_arg(x, size), *g = box(B_GROUP, size);
        double w = u->w > in->w ? u->w : in->w;
        put_at(g, in, (w - in->w) / 2, 0); put_at(g, u, (w - u->w) / 2, c[0] == 'u' ? in->d + u->a + 0.05 * size : -in->a - u->d - 0.02 * size);
        g->w = w; a->b = g; a->cls = A_REL;
        return 1;
    }
    if (strchr(",:;! ", c[0]) && !c[1]) { a->cls = A_GAP; a->gap = c[0] == ',' ? 0.17 : c[0] == '!' ? -0.12 : 0.28; return 1; }
    if (!strcmp(c, "quad") || !strcmp(c, "qquad")) { a->cls = A_GAP; a->gap = c[1] == 'q' ? 2 : 1; return 1; }
    if (!strcmp(c, "lim") || !strcmp(c, "max") || !strcmp(c, "min") || !strcmp(c, "sup") || !strcmp(c, "inf")) { a->b = words(c, F_ROMAN, size); a->cls = A_BIG; return 1; }
    if (!strcmp(c, "{") || !strcmp(c, "}")) { a->b = words(c, F_ROMAN, size); a->cls = c[0] == '{' ? A_OPEN : A_CLOSE; return 1; }
    for (i = 0; i < (int)(sizeof signs / sizeof *signs); i++) if (!strcmp(signs[i].name, c)) {
        WCHAR w[2] = { signs[i].c, 0 };
        a->cls = signs[i].cls;
        a->b = wide(w, a->cls == A_ORD && w[0] >= 0x3B1 && w[0] <= 0x3C9 ? F_ITALIC : F_ROMAN, a->cls == A_BIG ? size * 1.6 : a->cls == A_INT ? size * 1.7 : size);
        if (a->cls == A_BIG) { a->b->a = 1.02 * size; a->b->d = 0.42 * size; }
        if (a->cls == A_INT) { a->b->a = 1.2 * size; a->b->d = 0.6 * size; }
        return 1;
    }
    a->b = words(c, F_ROMAN, size); a->cls = isalpha((unsigned char)c[0]) ? A_WORD : A_ORD;      /* \sin, \gcd, or one nobody knows */
    return 1;
}

static int opens(const Atom *a) { return a->cls == A_OPEN || a->cls == A_PUNCT || a->cls == A_GAP; }

typedef struct { Atom *a; int n, cap; } Atoms;
static Atom *one_more(Atoms *l)
{
    if (l->n == l->cap) { Atom *a = take(2 * l->cap * sizeof *a); memcpy(a, l->a, l->n * sizeof *a); l->a = a; l->cap *= 2; }
    return &l->a[l->n];
}

/* a_i, \dots is the whole list, with what is written between a_i and the dots between its parts */
static void tex_list(Tex *x, double size, Atoms *l, int which)
{
    const char *here = x->p + 1, *from = here, *end, *after;
    int j, n = x->arg[which]->n, in = 0, d = 0;
    while (*from == ' ') from++;
    if (*from == '_') { from++; if (*from == '{') while (*from && *from++ != '}') ; else if (*from) from++; } else from = here;
    after = end = from;                         /* no dots: nothing in between */
    for (x->p = from; *x->p; x->p++) {
        if (!in && (d = tex_dots(x)) != 0) { end = x->p; after = end + d; break; }
        if (!in && (*x->p == '}' || tex_at(x, "\\right") || tex_at(x, "\\end"))) break;
        in += (*x->p == '{') - (*x->p == '}');
        if (*x->p == '\\' && x->p[1]) x->p++;
    }
    while (end > from && end[-1] == ' ') end--;
    for (j = 0; j < n && j < 2000; j++) {
        Atom *a;
        x->at[0] = -1;
        for (x->p = from; j && x->p < end; ) { const char *was = x->p; a = one_more(l); if (tex_atom(x, size, a)) l->n++; if (x->p == was) break; }
        x->p = here; x->at[0] = j;
        a = one_more(l);
        memset(a, 0, sizeof *a);
        if (tex_kid(x, which, a)) l->n++;
    }
    x->at[0] = -1;
    x->p = after;
}

/* a line of LaTeX; *level says how loosely it holds together */
static Box *tex_row(Tex *x, double size, const char *stop, int *level)
{
    Atoms l_ = { NULL, 0, 8 };
    Atom *a;
    Box *g = box(B_GROUP, size);
    int n, i, loosest = 20, solid = 0;
    if (++x->deep > 40) { x->deep--; x->p += strlen(x->p); return g; }
    l_.a = take(l_.cap * sizeof *a);
    for (;;) {
        n = l_.n; a = l_.a;
        while (*x->p == ' ') x->p++;
        if (tex_stop(x, stop)) break;
        if ((*x->p == '^' || *x->p == '_') && n) {
            int up = *x->p++ == '^';
            Box *b = tex_arg(x, size * 0.68 > 0.4 ? size * 0.68 : size);
            if (up) a[n - 1].up = b; else a[n - 1].low = b;
            continue;
        }
        if (*x->p == '^' || *x->p == '_') { x->p++; continue; }
        if (*x->p == '\'' && n) { x->p++; a[n - 1].up = wide(L"\x2032", F_ROMAN, size * 0.8); continue; }
        if (n > 8000) { x->p++; continue; }
        if (x->at[0] < 0 && (i = tex_indexed(x)) >= 0) { tex_list(x, size, &l_, i); continue; }
        if (tex_atom(x, size, one_more(&l_))) l_.n++;
    }
    x->deep--;
    for (i = 0; i < n; i++) solid += a[i].cls != A_GAP;
    if (solid > 1) loosest = 8;
    if (solid == 2 && n == 2 && a[1].fence && !a[1].up && (a[0].cls == A_KID || a[0].cls == A_ORD || a[0].cls == A_WORD)) loosest = 20;     /* f(x) */
    if (n == 1 && (a[0].up || a[0].frac)) loosest = 11;
    for (i = 0; i < n; i++) {
        Atom *p = i ? &a[i - 1] : NULL, *q = i + 1 < n ? &a[i + 1] : NULL, *lp_ = p, *lq_ = q;
        Box *b;
        double gap = 0.03 * size;
        int sign = a[i].cls == A_BIN && (!p || p->cls == A_BIN || p->cls == A_REL || opens(p)), l;
        if (a[i].cls == A_GAP) { g->w += a[i].gap * size; continue; }
        if (a[i].cls == A_REL && loosest > 5) loosest = 5;
        if (a[i].cls == A_BIN && !sign && loosest > 7) loosest = 7;
        /* a part that was filled in gets brackets if what is next to it holds tighter */
        while (lp_ && lp_->cls == A_GAP && lp_->gap < 0.9) lp_ = lp_ > a ? lp_ - 1 : NULL;
        while (lq_ && lq_->cls == A_GAP && lq_->gap < 0.9) lq_ = lq_ < a + n - 1 ? lq_ + 1 : NULL;
        if (a[i].up || a[i].low) l = 13;
        else {
            int lp = !lp_ || opens(lp_) ? 0 : lp_->cls == A_REL ? 6 : lp_->cls == A_BIN || lp_->cls == A_BIG || lp_->cls == A_INT ? 8 : 9;
            int lq = !lq_ || lq_->cls == A_CLOSE || lq_->cls == A_PUNCT || lq_->cls == A_GAP ? 0 : lq_->cls == A_REL ? 6 : lq_->cls == A_BIN ? 7 : lq_->fence ? 9 : 8;
            l = lp > lq ? lp : lq;
        }
        b = atom_box(&a[i], size, l);
        if (a[i].cls == A_BIG) {
            Box *s = box(B_GROUP, size);
            double m = b->w, drop_ = b->size > size ? 0.18 * size : 0;
            if (a[i].low && a[i].low->w > m) m = a[i].low->w;
            if (a[i].up && a[i].up->w > m) m = a[i].up->w;
            put_at(s, b, (m - b->w) / 2, drop_);
            if (a[i].low) put_at(s, a[i].low, (m - a[i].low->w) / 2, b->d + drop_ + a[i].low->a + 0.02 * size);
            if (a[i].up) put_at(s, a[i].up, (m - a[i].up->w) / 2, -b->a + drop_ - a[i].up->d - 0.04 * size);
            s->w = m; b = s;
        } else if (a[i].up || a[i].low) {
            Box *s = box(B_GROUP, size);
            double y = b->a - 0.32 * size, w;
            int in = a[i].cls == A_INT;
            if (y < 0.36 * size) y = 0.36 * size;
            put_at(s, b, 0, in ? 0.2 * size : 0);
            w = s->w;
            if (a[i].low) put_at(s, a[i].low, w + (in ? -0.05 : 0.03) * size, in ? 0.72 * size : b->d + 0.02 * size > 0.2 * size ? b->d + 0.02 * size : 0.2 * size);
            if (a[i].up) put_at(s, a[i].up, w + (in ? 0.08 : 0.05) * size, in ? -0.95 * size : -y);
            b = s;
        } else if (a[i].cls == A_INT) { Box *s = box(B_GROUP, size); put_at(s, b, 0, 0.2 * size); b = s; }
        if (a[i].cls == A_REL || (p && p->cls == A_REL)) gap = 0.28 * size;
        else if ((a[i].cls == A_BIN && !sign) || (p && p->cls == A_BIN && !(i < 2 || a[i - 2].cls == A_BIN || a[i - 2].cls == A_REL || opens(&a[i - 2])))) gap = 0.22 * size;
        else if (p && p->cls == A_PUNCT) gap = 0.2 * size;
        else if (p && (p->cls == A_BIG || p->cls == A_INT || p->cls == A_WORD)) gap = 0.14 * size;
        else if (a[i].cls == A_WORD && p) gap = 0.14 * size;
        else if (p && a[i].kid && p->kid) gap = (starts_with_digit(a[i].kid) ? 0.3 : 0.1) * size;
        if (!p || a[i].cls == A_PUNCT) gap = 0;
        add(g, b, gap);
    }
    if (!n) { g->a = ASC * size; g->d = DSC * size; }
    if (n == 1 && a[0].kid && !a[0].up && !a[0].low && g->kid && g->kid->level) loosest = g->kid->level - 1;
    if (level) *level = loosest;
    return g;
}

static Box *tex_lay(Tex *x, double size)
{
    Box *g = box(B_GROUP, size);
    int level = 20, l;
    x->at[0] = x->at[1] = -1;
    for (;;) {                                  /* a stray } or & does no harm */
        add(g, tex_row(x, size, "", &l), 0);
        if (l < level) level = l;
        if (!*x->p) break;
        x->p += *x->p == '\\' && x->p[1] ? 2 : 1;
    }
    g->level = level + 1;
    return g;
}

static Box *tex_words(const char *s, double size)       /* LaTeX with nothing in it to fill in */
{
    Tex x = { 0 };
    x.p = s; x.slot = "";
    return tex_lay(&x, size);
}

static Box *tex_box(const Term *t, double size)         /* $...$ */
{
    char slot[MAXSLOTS + 1];
    Tex x = { 0 };
    int i;
    tex_slots(texts[t->v], slot);
    x.p = texts[t->v]; x.slot = slot;
    for (i = 0; i < t->n && i < MAXSLOTS; i++) { x.arg[i] = t->k[i]; x.need[i] = -1; }
    return tex_lay(&x, size);
}

/* ------------------------------------------------------------- notations */

/* How everything looks is a line "left looks like LATEX": those on the canvas
 * come first, then those of the net. What has no line of its own is shown
 * through one of these, which are lines in mathnet.txt like all the others. */
enum { W_APPLY, W_INFIX, W_PREFIX, W_POSTFIX, W_SUBSCRIPT, W_PHRASE, W_REPEATED, W_TOTALS, W_RULE, W_NOTATION, NWRAPS };
static int wrap_op(int w)
{
    static const char *name[NWRAPS] = { "apply", "infix", "prefix", "postfix", "subscript", "phrase", "repeated", "totals", "rule", "notation" };
    static int op[NWRAPS];
    if (!op[w]) op[w] = name_id(name[w]);
    return op[w];
}

static Rule *myLooks[400];
static int nMyLooks;
static const Term *plainRoot;           /* shown as it is typed: the left side of "looks like" */

/* a part held more loosely than this gets brackets, if anything is next to it */
static int child_level(const Term *t, int i)
{
    int l = level_of(t);
    switch (t->op) {
    case O_RULE: case O_FN: return i || t->k[0]->op == O_SEQ ? 0 : 1;
    case O_ELL: return 1;
    case O_APPLY: return i ? 1 : t->k[0]->n ? 21 : 0;
    case O_NEG: return 9;
    case O_NOT: return 6;
    case O_FACT: return 13;
    case O_POW: return i ? 11 : 12;
    case O_IMP: return i ? l : l + 1;
    }
    return t->n == 2 && is_binary(t->op) ? l + i : -1;
}

static const Term *open_matrix(const Term *t)           /* [a_ij], of any size, is shown with one entry */
{
    const Term *row, *e;
    Term *r;
    if (t->op != O_MATRIX || !t->n) return t;
    row = t->k[0];
    if (row->op != O_ELL && !(row->n && row->k[0]->op == O_ELL)) return t;
    while (row->op == O_ELL) row = row->k[0];
    if (row->op != O_ROW || !row->n) return t;
    for (e = row->k[0]; e->op == O_ELL; ) e = e->k[0];
    r = mk1(O_ROW, (Term *)e);
    return mk1(O_MATRIX, r);
}

static int part_of(const Term *whole, const Term *p)
{
    int i;
    for (i = 0; i < whole->n; i++) if (whole->k[i] == p || (whole->k[i]->op == O_ELL && whole->k[i]->k[0] == p)) return 1;
    return 0;
}

static Rule *look_at(int i) { return i < nMyLooks ? myLooks[i] : netLooks[i - nMyLooks]; }
#define YOURS (nMyLooks + nFirstLooks)
#define LOOKS (nMyLooks + nNetLooks)

/* t drawn by the first of the lines from..to that fits, or NULL. whole is the
 * thing itself if t only stands in for it, with wrap the way it does */
static Box *by_look(const Term *t, const Term *whole, int wrap, double size, int from, int to)
{
    int i, j, c, at[26], open = holesOpen;
    const Term *opened = t->n && t->op != O_MATRIX ? with_part((Term *)t, 0, (Term *)open_matrix(t->k[0])) : open_matrix(t);
    for (i = from; i < to; i++) {
        Rule *r = look_at(i);
        const Term *l = r->lhs, *w = r->rhs;
        char slot[MAXSLOTS + 1];
        Binds b;
        Tex x = { 0 };
        Box *g;
        if (l->op != t->op) continue;
        memset(b.slot, 0, sizeof b.slot);
        for (j = 0; j < 26; j++) b.len[j] = at[j] = -1;
        holesOpen = 0;
        j = match(r, l, (Term *)(l->op == O_MATRIX || (l->n && l->k[0]->op == O_MATRIX) ? opened : t), &b);
        holesOpen = open;
        if (!j) continue;
        if (w->op != O_TEX) {
            Term *u = fill(r, w, &b, at);
            holesOpen = open;
            if (!u) continue;
            g = typeset(u, size, 0); g->t = NULL;
            return g;
        }
        tex_slots(texts[w->v], slot);
        x.p = texts[w->v]; x.slot = slot; x.whole = whole;
        for (j = 0; j < w->n && j < MAXSLOTS; j++) {
            const Term *k = w->k[j];
            x.need[j] = -1;
            if (k->op == O_VAR) {
                int v = (int)(k->v & 255);
                x.arg[j] = b.slot[v]; x.nidx[j] = r->var[v].nidx;
                if (!x.arg[j]) x.nidx[j] = 0;
                if (!x.nidx[j] && x.arg[j]) {
                    x.fake[j] = wrap >= 0 && !part_of(whole, x.arg[j]);
                    for (c = 0; c < l->n; c++) if (l->k[c]->op == O_VAR && (l->k[c]->v & 255) == v && !x.fake[j] && wrap != W_TOTALS)
                        x.need[j] = child_level(whole, wrap == W_INFIX ? c / 2 : wrap == W_PREFIX ? 0 : c);
                }
            } else if (k->n || k->op == O_HOLE || k->op == O_NUM) { x.arg[j] = fill(r, k, &b, at); x.fake[j] = 1; holesOpen = open; }
        }
        g = tex_lay(&x, size);
        if (g->level - 1 < 11 && level_of(whole) < 20) g->level = level_of(whole) + 1;
        return g;
    }
    return NULL;
}

static Box *draw_as(int wrap, Term **k, int n, const Term *whole, double size)
{
    return by_look(from_list(wrap_op(wrap), k, n), whole, wrap, size, 0, LOOKS);
}

/* a name is a letter, or upright if it is longer. x12 and a_ij have an index */
static Box *name_box(const Term *t, double size)
{
    const char *s = opName[t->op];
    char head[2] = { s[0], 0 }, tail[44] = "";
    int i;
    Term *k[2];
    Box *b;
    if (t->op >= O_FIRSTNAME) {
        for (i = 1; isdigit((unsigned char)s[i]) || s[i] == '_'; i++) ;
        if (s[1] && !s[i]) snprintf(tail, sizeof tail, "%.42s", s + 1 + (s[1] == '_'));
        k[0] = raw(tail[0] ? name_id(head) : t->op, 0);
        if (t->v) {
            long long c = t->v;
            for (i = 0; c; c >>= 5) tail[i++] = (char)('a' + (c & 31) - 1);
            tail[i] = 0;
        }
        if (tail[0]) {
            k[1] = picture(tail, (int)strlen(tail));
            if ((b = draw_as(W_SUBSCRIPT, k, 2, t, size)) != NULL) return b;
        }
    }
    return words(s, s[1] || t->op < O_FIRSTNAME ? F_ROMAN : F_ITALIC, size);
}

static Box *body(const Term *t, double size)
{
    Box *g, *b;
    Term *k[3], **all;
    char s[40];
    int i, how = -1, call = t->n && t->op >= O_FIRSTNAME && !(t->n == 2 && is_sign(t->op)), plain = plainRoot == t;
    PtF p[64];
    if (t->op == O_TEX) return tex_box(t, size);
    if (t->op == O_NUM) { snprintf(s, sizeof s, "%lld", t->v); return words(s, F_ROMAN, size); }

    /* a op b, op a and a op can be shown with the sign you gave to op */
    if (t->n == 2 && is_binary(t->op)) { how = W_INFIX; k[0] = t->k[0]; k[1] = word(t->op); k[2] = t->k[1]; }
    else if (t->n == 1 && (t->op == O_NEG || t->op == O_NOT)) { how = W_PREFIX; k[0] = word(t->op == O_NEG ? O_SUB : O_NOT); k[1] = t->k[0]; }
    else if (t->n == 1 && t->op == O_FACT) { how = W_POSTFIX; k[0] = t->k[0]; k[1] = word(O_FACT); }

    if (!plain) {
        if ((b = by_look(t, t, -1, size, 0, nMyLooks)) != NULL) return b;
        if (shape_points(t, p, 64) || is_plot(t)) {             /* a graph: the one thing that is not LaTeX */
            g = box(B_GROUP, size);
            g->kind = B_PLANE; g->t = t;
            g->w = 7.4 * size; g->a = 3.7 * size + AXIS * size; g->d = 3.7 * size - AXIS * size;
            return g;
        }
        if (how < 0 || !by_look(k[how != W_PREFIX], k[how != W_PREFIX], -1, size, 0, YOURS))
            if ((b = by_look(t, t, -1, size, nMyLooks, LOOKS)) != NULL) return b;
    } else if (how < 0 && t->n && !call && t->op != O_APPLY) {
        char *q = text_of(t);
        b = words(q, F_ROMAN, size);
        free(q);
        return b;
    }
    b = NULL;
    if (how >= 0) b = draw_as(how, k, how == W_INFIX ? 3 : 2, t, size);
    else if (t->op == O_WORD) return words(word_text((int)t->v), F_ROMAN, size);
    else if (t->op == O_HOLE) return words("?", F_ROMAN, size);
    else if (!t->n) return name_box(t, size);
    else if (t->op == O_SEQ) b = draw_as(W_PHRASE, (Term **)t->k, t->n, t, size);
    else if (t->op == O_ELL) b = draw_as(W_REPEATED, (Term **)t->k, 1, t, size);
    else if (t->op == O_RULE) {
        const Term *was = plainRoot;
        if (t->v) plainRoot = t->k[0];
        b = draw_as(t->v ? W_NOTATION : W_RULE, (Term **)t->k, t->n, t, size);
        plainRoot = was;
    } else if (is_op(t, "total", 1) && t->k[0]->op == O_ELL) {
        s[0] = (char)('a' + t->k[0]->v); s[1] = 0;
        k[0] = t->k[0]->k[0]; k[1] = raw(name_id(s), 0);
        b = draw_as(W_TOTALS, k, 2, t, size);
    } else if (t->op == O_APPLY) b = draw_as(W_APPLY, (Term **)t->k, t->n, t, size);
    if (!b && t->op != O_APPLY && t->op != wrap_op(W_APPLY) && how < 0) {
        all = take((t->n + 1) * sizeof *all);
        all[0] = raw(t->op, 0); all[0]->v = t->v;
        memcpy(all + 1, t->k, t->n * sizeof *all);
        b = draw_as(W_APPLY, all, t->n + 1, t, size);
    }
    if (b) return b;
    g = box(B_GROUP, size);                     /* mathnet.txt says nothing about it at all */
    add(g, words(opName[t->op], F_ROMAN, size), 0);
    for (i = 0; i < t->n; i++) add(g, typeset(t->k[i], size, 20), 0.3 * size);
    return g;
}

static Box *typeset(const Term *t, double size, int level)
{
    Box *b, *g = box(B_GROUP, size);
    int l;
    if (depth > 300) { add(g, wide(L"\x2026", F_ROMAN, size), 0); g->t = t; return g; }
    depth++;
    b = body(t, size);
    depth--;
    l = b->level ? b->level - 1 : level_of(t);
    if (l < level) b = fenced(b, '(', ')', size); else g->level = l + 1;
    add(g, b, 0);
    g->t = t;
    return g;
}
