/* look.c - turns a term into something that looks like a textbook.
 * typeset() gives a tree of boxes; draw_box() paints it at any size. */

/* the few GDI+ calls used, for smooth lines; its own headers want C++ */
typedef struct { float X, Y; } PtF;
typedef struct { UINT32 v; void *cb; BOOL a, b; } GpStart;
int WINAPI GdiplusStartup(ULONG_PTR *, const GpStart *, void *);
int WINAPI GdipCreateFromHDC(HDC, void **);
int WINAPI GdipDeleteGraphics(void *);
int WINAPI GdipSetSmoothingMode(void *, int);
int WINAPI GdipCreatePen1(DWORD, float, int, void **);
int WINAPI GdipSetPenDashStyle(void *, int);
int WINAPI GdipDeletePen(void *);
int WINAPI GdipCreateSolidFill(DWORD, void **);
int WINAPI GdipDeleteBrush(void *);
int WINAPI GdipDrawLines(void *, void *, const PtF *, int);
int WINAPI GdipDrawPolygon(void *, void *, const PtF *, int);
int WINAPI GdipDrawBezier(void *, void *, float, float, float, float, float, float, float, float);
int WINAPI GdipFillPolygon(void *, void *, const PtF *, int, int);
int WINAPI GdipFillEllipse(void *, void *, float, float, float, float);
int WINAPI GdipSetClipRect(void *, float, float, float, float, int);

enum { F_ROMAN, F_ITALIC, F_UI, F_BOLD, NFACES };
static HDC dc;                          /* what is being drawn on */
static void *gp;
static COLORREF ink;

static HFONT font_of(int face, int px)
{
    static struct { int face, px; HFONT f; } c[96];
    static int n, next;
    int i;
    if (px < 1) px = 1;
    for (i = 0; i < n; i++) if (c[i].face == face && c[i].px == px) return c[i].f;
    if (n < 96) i = n++; else { i = next++ % 96; SelectObject(dc, GetStockObject(SYSTEM_FONT)); DeleteObject(c[i].f); }
    c[i].face = face; c[i].px = px;
    c[i].f = CreateFontW(-px, 0, 0, 0, face == F_UI || face == F_BOLD ? 700 : 400, face == F_ITALIC, 0, 0, DEFAULT_CHARSET, OUT_TT_PRECIS, 0,
                         ANTIALIASED_QUALITY, FF_ROMAN, face >= F_UI ? L"Rockwell" : L"Cambria");
    return c[i].f;
}

#define REF 400                         /* widths are measured once, large */
static double text_width(int face, const WCHAR *s)
{
    SIZE z;
    static HDC m;
    if (!m) m = CreateCompatibleDC(NULL);
    SelectObject(m, font_of(face, REF));
    GetTextExtentPoint32W(m, s, lstrlenW(s), &z);
    SelectObject(m, GetStockObject(SYSTEM_FONT));
    return (double)z.cx / REF;
}

enum { B_GROUP, B_TEXT, B_LINE, B_OPEN, B_CLOSE, B_ROOT, B_PLANE };
typedef struct Box Box;
struct Box {
    int kind, face, fence;
    double x, y, w, a, d, size;         /* place inside the parent (baseline), width, above, below */
    const Term *t;                      /* the part it stands for, for clicking */
    Box *kid, *last, *next;
    WCHAR s[44];
};

#define ASC 0.72
#define DSC 0.22
#define AXIS 0.26

static Box *box(int kind, double size) { Box *b = take(sizeof *b); memset(b, 0, sizeof *b); b->kind = kind; b->size = size; return b; }

static void put_at(Box *p, Box *k, double x, double y)
{
    k->x = x; k->y = y;
    if (p->last) p->last->next = k; else p->kid = k;
    p->last = k;
    if (x + k->w > p->w) p->w = x + k->w;
    if (k->a - y > p->a) p->a = k->a - y;
    if (k->d + y > p->d) p->d = k->d + y;
}
static void add(Box *p, Box *k, double gap) { put_at(p, k, p->w + gap, 0); }

static Box *wide(const WCHAR *s, int face, double size)
{
    Box *b = box(B_TEXT, size);
    b->face = face;
    lstrcpynW(b->s, s, 44);
    b->w = text_width(face, b->s) * size; b->a = ASC * size; b->d = DSC * size;
    return b;
}
static Box *words(const char *s, int face, double size)
{
    WCHAR w[44];
    int i;
    for (i = 0; s[i] && i < 43; i++) w[i] = (unsigned char)s[i];
    w[i] = 0;
    return wide(w, face, size);
}

static const struct { const char *name; WCHAR c; } letters[] = {
    { "pi", 0x3C0 }, { "theta", 0x3B8 }, { "alpha", 0x3B1 }, { "beta", 0x3B2 }, { "gamma", 0x3B3 }, { "delta", 0x3B4 }, { "epsilon", 0x3B5 },
    { "lambda", 0x3BB }, { "mu", 0x3BC }, { "phi", 0x3C6 }, { "psi", 0x3C8 }, { "omega", 0x3C9 }, { "sigma", 0x3C3 }, { "rho", 0x3C1 }, { "tau", 0x3C4 }, { "infinity", 0x221E } };

static Box *name_box(const Term *t, double size)
{
    const char *s = opName[t->op];
    int i, n = (int)strlen(s);
    Box *b, *g;
    char head[44], tail[44];
    if (t->op < O_FIRSTNAME) return words(t->op == O_NOT ? "not" : t->op == O_FACT ? "factorial" : s, F_ROMAN, size);
    for (i = 0; i < (int)(sizeof letters / sizeof *letters); i++) if (!strcmp(letters[i].name, s)) {
        WCHAR w[2] = { letters[i].c, 0 };
        return wide(w, F_ITALIC, size);
    }
    for (i = 1; i < n && (isdigit((unsigned char)s[i]) || s[i] == '_'); i++) ;
    snprintf(head, sizeof head, "%.42s", s); tail[0] = 0;
    if (n > 1 && i == n) { head[1] = 0; snprintf(tail, sizeof tail, "%.42s", s + 1 + (s[1] == '_')); }
    if (t->v) {                                             /* a_ij in a rule */
        long long c = t->v;
        for (i = 0; c; c >>= 5) tail[i++] = (char)('a' + (c & 31) - 1);
        tail[i] = 0;
    }
    b = words(head, !head[1] ? F_ITALIC : F_ROMAN, size);
    if (!tail[0]) return b;
    g = box(B_GROUP, size);
    add(g, b, 0);
    put_at(g, words(tail, isdigit((unsigned char)tail[0]) ? F_ROMAN : F_ITALIC, size * 0.66), g->w + 0.02 * size, 0.2 * size);
    return g;
}

/* a bracket as tall as what it holds */
static Box *fenced(Box *in, char open, char close, double size)
{
    Box *g = box(B_GROUP, size), *l = box(B_OPEN, size), *r = box(B_CLOSE, size);
    double a = in->a, d = in->d, w = size * (open == '[' || open == '|' ? 0.2 : 0.3);
    if (a < ASC * size) a = ASC * size;
    if (d < DSC * size) d = DSC * size;
    if (open == '(' && a + d > 2 * size) w *= 1.25;
    l->fence = open; r->fence = close;
    l->w = r->w = w; l->a = r->a = a + 0.04 * size; l->d = r->d = d + 0.04 * size;
    add(g, l, 0.02 * size); add(g, in, open == '[' ? 0.1 * size : 0); add(g, r, open == '[' ? 0.1 * size : 0);
    g->w += 0.02 * size;
    return g;
}

static int is_op(const Term *t, const char *name, int n) { return t->n == n && t->op >= O_FIRSTNAME && !strcmp(opName[t->op], name); }

static int look_level(const Term *t)            /* as drawn: a fraction needs no brackets, d/dx does */
{
    if (t->op == O_DIV) return 11;
    if (t->op == O_MUL && t->k[0]->op == O_NEG) return 8;
    if (is_op(t, "derivative", 2) || is_op(t, "integral", 2) || is_op(t, "integral", 4) || is_op(t, "sum", 4)) return 8;
    if (is_op(t, "total", 1) && t->k[0]->op == O_ELL) return 8;
    if (is_op(t, "transpose", 1) || is_op(t, "inverse", 1)) return 11;
    return level_of(t);
}

static int starts_with_digit(const Term *t)
{
    if (t->op == O_NUM || t->op == O_DIV) return 1;
    if (t->op == O_MUL || t->op == O_POW || t->op == O_FACT) return t->n && look_level(t->k[0]) >= look_level(t) && starts_with_digit(t->k[0]);
    return 0;
}

/* numbers behind a picture, or 0 if there are letters left in it */
static int shape_points(const Term *t, PtF *p, int cap)
{
    int i;
    if (t->op < O_FIRSTNAME || strcmp(opName[t->op], "shape") || t->n < 1 || t->n > cap) return 0;
    for (i = 0; i < t->n; i++) {
        double x, y;
        if (t->k[i]->op != O_TUPLE || t->k[i]->n != 2) return 0;
        x = value_of(t->k[i]->k[0], NULL, 0); y = value_of(t->k[i]->k[1], NULL, 0);
        if (!isfinite(x) || !isfinite(y) || fabs(x) > 1e5 || fabs(y) > 1e5) return 0;
        p[i].X = (float)x; p[i].Y = (float)y;
    }
    return t->n;
}

static int is_plot(const Term *t)
{
    Known k;
    int i, ok = 0;
    if (!is_op(t, "plot", 1) || t->k[0]->op != O_FN || !is_sym(t->k[0]->k[0])) return 0;
    k.name = t->k[0]->k[0]->op;
    for (i = -9; i <= 9; i++) { k.v = i * 0.51; ok |= isfinite(value_of(t->k[0]->k[1], &k, 1)); }
    return ok;
}

static Box *typeset(const Term *t, double size, int level);

static void list(Box *g, const Term *t, int from, double size)
{
    int i;
    for (i = from; i < t->n; i++) {
        if (i > from) add(g, words(",", F_ROMAN, size), 0);
        add(g, typeset(t->k[i], size, 1), i > from ? 0.22 * size : 0);
    }
}

static Box *big_sign(WCHAR c, const Box *under, const Box *over, double size)
{
    WCHAR w[2] = { c, 0 };
    Box *g = box(B_GROUP, size), *s = wide(w, F_ROMAN, size * 1.6), *u = (Box *)under, *o = (Box *)over;
    double m = s->w;
    s->a = 1.02 * size; s->d = 0.42 * size;
    if (u && u->w > m) m = u->w;
    if (o && o->w > m) m = o->w;
    put_at(g, s, (m - s->w) / 2, 0.18 * size);
    if (u) put_at(g, u, (m - u->w) / 2, 0.62 * size + u->a);
    if (o) put_at(g, o, (m - o->w) / 2, -0.98 * size - o->d);
    g->w = m;
    return g;
}

static Box *raised(Box *base, Box *up, double size)
{
    Box *g = box(B_GROUP, size);
    double y = base->a - 0.32 * size;
    if (y < 0.36 * size) y = 0.36 * size;
    add(g, base, 0);
    put_at(g, up, g->w + 0.05 * size, -y);
    return g;
}

static Box *infix(const Term *t, const WCHAR *s, double gap, double size)
{
    Box *g = box(B_GROUP, size);
    int l = look_level(t);
    add(g, typeset(t->k[0], size, t->op == O_IMP ? l + 1 : l), 0);
    add(g, wide(s, F_ROMAN, size), gap * size);
    add(g, typeset(t->k[1], size, t->op == O_IMP ? l : l + 1), gap * size);
    return g;
}

static Box *matrix_box(const Term *t, double size)
{
    Box *g = box(B_GROUP, size), *cell[64][64];
    double cw[64] = { 0 }, ra[64], rd[64], h = 0, y, x;
    int i, j, n = t->n < 64 ? t->n : 64, m = 0;
    for (i = 0; i < n; i++) {
        const Term *row = t->k[i];
        ra[i] = ASC * size * 0.9; rd[i] = DSC * size * 0.9;
        while (row->op == O_ELL) row = row->k[0];           /* [a_ij] stands for any size */
        for (j = 0; row->op == O_ROW && j < row->n && j < 64; j++) {
            const Term *e = row->k[j];
            while (e->op == O_ELL) e = e->k[0];
            cell[i][j] = typeset(e, size, 0);
            if (cell[i][j]->w > cw[j]) cw[j] = cell[i][j]->w;
            if (cell[i][j]->a > ra[i]) ra[i] = cell[i][j]->a;
            if (cell[i][j]->d > rd[i]) rd[i] = cell[i][j]->d;
            if (j + 1 > m) m = j + 1;
        }
        h += ra[i] + rd[i] + (i ? 0.32 * size : 0);
    }
    y = -AXIS * size - h / 2;
    for (i = 0; i < n; i++) {
        const Term *row = t->k[i];
        while (row->op == O_ELL) row = row->k[0];
        y += ra[i];
        for (j = 0, x = 0; row->op == O_ROW && j < row->n && j < 64; j++) {
            put_at(g, cell[i][j], x + (cw[j] - cell[i][j]->w) / 2, y);
            x += cw[j] + 0.75 * size;
        }
        y += rd[i] + 0.32 * size;
    }
    for (j = 0, x = -0.75 * size; j < m; j++) x += cw[j] + 0.75 * size;
    if (x > g->w) g->w = x;
    return fenced(g, '[', ']', size);
}

static int is_minus(const Term *t)           /* (-1)u, which is written -u */
{
    return t->op == O_MUL && t->k[0]->op == O_NEG && t->k[0]->k[0]->op == O_NUM && t->k[0]->k[0]->v == 1 && !starts_with_digit(t->k[1]);
}

static Box *body(const Term *t, double size)
{
    Box *g = box(B_GROUP, size), *a, *b;
    char s[40];
    double w, m;
    int i;
    switch (t->op) {
    case O_NUM: snprintf(s, sizeof s, "%lld", t->v); return words(s, F_ROMAN, size);
    case O_TUPLE: list(g, t, 0, size); return fenced(g, '(', ')', size);
    case O_SET: if (!t->n) return wide(L"\x2205", F_ROMAN, size); list(g, t, 0, size); return fenced(g, '{', '}', size);
    case O_MATRIX: return matrix_box(t, size);
    case O_ELL: add(g, typeset(t->k[0], size, 1), 0); add(g, wide(L",\x2009\x2026", F_ROMAN, size), 0); return g;
    case O_RULE:
        add(g, typeset(t->k[0], size, 1), 0); add(g, wide(L"\x2192", F_ROMAN, size), 0.35 * size); add(g, typeset(t->k[1], size, 0), 0.35 * size);
        if (t->n == 3) { add(g, words("when", F_ITALIC, size * 0.85), 0.5 * size); add(g, typeset(t->k[2], size * 0.85, 0), 0.25 * size); }
        return g;
    case O_FN: add(g, typeset(t->k[0], size, 1), 0); add(g, wide(L"\x21A6", F_ROMAN, size), 0.25 * size); add(g, typeset(t->k[1], size, 0), 0.25 * size); return g;
    case O_ADD:
        add(g, typeset(t->k[0], size, 7), 0);
        i = t->k[1]->op == O_NEG || is_minus(t->k[1]);
        add(g, wide(i ? L"\x2212" : L"+", F_ROMAN, size), 0.22 * size);
        if (i) { b = box(B_GROUP, size); add(b, typeset(t->k[1]->k[t->k[1]->op == O_MUL], size, 8), 0); b->t = t->k[1]; add(g, b, 0.22 * size); }
        else add(g, typeset(t->k[1], size, 8), 0.22 * size);
        return g;
    case O_NEG: add(g, wide(L"\x2212", F_ROMAN, size), 0); add(g, typeset(t->k[0], size, 9), 0.04 * size); return g;
    case O_MUL:
        if (is_minus(t)) {
            add(g, wide(L"\x2212", F_ROMAN, size), 0); add(g, typeset(t->k[1], size, 9), 0.04 * size);
            return g;
        }
        if (starts_with_digit(t->k[1])) return infix(t, L"\xD7", 0.2, size);
        add(g, typeset(t->k[0], size, 8), 0); add(g, typeset(t->k[1], size, 9), (t->k[0]->op == O_NUM ? 0.05 : 0.14) * size);
        return g;
    case O_DIV:
        a = typeset(t->k[0], size * 0.92, 0); b = typeset(t->k[1], size * 0.92, 0);
        w = (a->w > b->w ? a->w : b->w) + 0.2 * size;
        put_at(g, a, (w - a->w) / 2 + 0.06 * size, -AXIS * size - 0.13 * size - a->d);
        put_at(g, b, (w - b->w) / 2 + 0.06 * size, -AXIS * size + 0.1 * size + b->a);
        a = box(B_LINE, size); a->w = w; a->a = a->d = 0.03 * size;
        put_at(g, a, 0.06 * size, -AXIS * size);
        g->w = w + 0.12 * size;
        return g;
    case O_POW: return raised(typeset(t->k[0], size, 12), typeset(t->k[1], size * 0.68 > 0.4 ? size * 0.68 : size, 0), size);
    case O_FACT: if (!t->n) break; add(g, typeset(t->k[0], size, 13), 0); add(g, words("!", F_ROMAN, size), 0.02 * size); return g;
    case O_NOT: if (!t->n) break; add(g, wide(L"\xAC", F_ROMAN, size), 0); add(g, typeset(t->k[0], size, 6), 0.05 * size); return g;
    case O_COMP: return infix(t, L"\x2218", 0.18, size);
    case O_EQ: return infix(t, L"=", 0.28, size);
    case O_LT: return infix(t, L"<", 0.28, size);
    case O_IN: return infix(t, L"\x2208", 0.28, size);
    case O_UNION: return infix(t, L"\x222A", 0.22, size);
    case O_INTER: return infix(t, L"\x2229", 0.22, size);
    case O_AND: return infix(t, L"\x2227", 0.25, size);
    case O_OR: return infix(t, L"\x2228", 0.25, size);
    case O_IMP: return infix(t, L"\x21D2", 0.3, size);
    case O_MOD: return infix(t, L"mod", 0.3, size);
    case O_QUOT: return infix(t, L"div", 0.3, size);
    case O_APPLY:
        a = typeset(t->k[0], size, t->k[0]->n ? 21 : 0);
        add(g, a, 0);
        b = box(B_GROUP, size); list(b, t, 1, size);
        add(g, fenced(b, '(', ')', size), 0.03 * size);
        return g;
    }
    if (is_op(t, "sqrt", 1) || is_op(t, "surd", 1)) {
        a = typeset(t->k[0], size, 0);
        b = box(B_ROOT, size); b->w = 0.62 * size + a->w; b->a = (a->a > ASC * size ? a->a : ASC * size) + 0.16 * size; b->d = a->d;
        add(g, b, 0); put_at(g, a, 0.56 * size, 0);
        g->w += 0.06 * size;
        return g;
    }
    if (is_op(t, "abs", 1) || is_op(t, "det", 1)) {
        a = t->k[0]->op == O_MATRIX ? body(t->k[0], size) : NULL;
        if (a) { a->t = t->k[0]; for (b = a->kid; b; b = b->next) if (b->kind == B_OPEN || b->kind == B_CLOSE) b->fence = '|'; return a; }
        return is_op(t, "abs", 1) ? fenced(typeset(t->k[0], size, 0), '|', '|', size) : (add(g, words("det", F_ROMAN, size), 0), add(g, fenced(typeset(t->k[0], size, 0), '(', ')', size), 0.03 * size), g);
    }
    if (is_op(t, "transpose", 1)) return raised(typeset(t->k[0], size, 12), words("T", F_ITALIC, size * 0.68), size);
    if (is_op(t, "inverse", 1)) return raised(typeset(t->k[0], size, 12), wide(L"\x2212\x31", F_ROMAN, size * 0.68), size);
    if (is_op(t, "derivative", 2)) {
        a = box(B_GROUP, size); add(a, words("d", F_ITALIC, size * 0.92), 0);
        b = box(B_GROUP, size); add(b, words("d", F_ITALIC, size * 0.92), 0); add(b, typeset(t->k[1], size * 0.92, 12), 0.02 * size);
        m = b->w + 0.16 * size;
        put_at(g, a, (m - a->w) / 2, -(AXIS + 0.11) * size - a->d * 0.4); put_at(g, b, (m - b->w) / 2, -(AXIS - 0.08) * size + b->a);
        a = box(B_LINE, size); a->w = m; a->a = a->d = 0.03 * size;
        put_at(g, a, 0, -AXIS * size);
        add(g, typeset(t->k[0], size, t->k[0]->op == O_DIV ? 0 : 9), 0.16 * size);
        return g;
    }
    if (is_op(t, "integral", 2) || is_op(t, "integral", 4)) {
        a = wide(L"\x222B", F_ROMAN, size * 1.7); a->a = 1.2 * size; a->d = 0.6 * size;
        put_at(g, a, 0, 0.2 * size);
        w = a->w;
        if (t->n == 4) {
            a = typeset(t->k[2], size * 0.62, 0); b = typeset(t->k[3], size * 0.62, 0);
            put_at(g, a, w - 0.05 * size, 0.72 * size); put_at(g, b, w + 0.08 * size, -0.95 * size);
        }
        add(g, typeset(t->k[0], size, 8), 0.12 * size);
        add(g, words("d", F_ITALIC, size), 0.18 * size); add(g, typeset(t->k[1], size, 12), 0.02 * size);
        return g;
    }
    if (is_op(t, "sum", 4)) {
        a = box(B_GROUP, size * 0.62);
        add(a, typeset(t->k[1], size * 0.62, 0), 0); add(a, words("=", F_ROMAN, size * 0.62), 0.06 * size); add(a, typeset(t->k[2], size * 0.62, 0), 0.06 * size);
        add(g, big_sign(0x2211, a, typeset(t->k[3], size * 0.62, 0), size), 0); add(g, typeset(t->k[0], size, 8), 0.12 * size);
        return g;
    }
    if (is_op(t, "total", 1) && t->k[0]->op == O_ELL) {
        s[0] = (char)('a' + t->k[0]->v); s[1] = 0;
        add(g, big_sign(0x2211, words(s, F_ITALIC, size * 0.62), NULL, size), 0); add(g, typeset(t->k[0]->k[0], size, 8), 0.12 * size);
        return g;
    }
    {
        PtF p[64];
        if (shape_points(t, p, 64) || is_plot(t)) {
            g->kind = B_PLANE; g->t = t;
            g->w = 7.4 * size; g->a = 3.7 * size + AXIS * size; g->d = 3.7 * size - AXIS * size;
            return g;
        }
    }
    add(g, name_box(t, size), 0);
    if (t->n) { b = box(B_GROUP, size); list(b, t, 0, size); add(g, fenced(b, '(', ')', size), 0.03 * size); }
    return g;
}

static Box *typeset(const Term *t, double size, int level)
{
    Box *b, *g = box(B_GROUP, size);
    if (depth > 300) { add(g, wide(L"\x2026", F_ROMAN, size), 0); g->t = t; return g; }
    depth++;
    b = body(t, size);
    depth--;
    if (look_level(t) < level) b = fenced(b, '(', ')', size);
    add(g, b, 0);
    g->t = t;
    return g;
}

/* -------------------------------------------------------------- painting */

static DWORD argb(COLORREF c) { return 0xFF000000u | (DWORD)GetRValue(c) << 16 | (DWORD)GetGValue(c) << 8 | GetBValue(c); }

static void stroke(const PtF *p, int n, double width, COLORREF c, int dash, int closed)
{
    void *pen;
    GdipCreatePen1(argb(c), (float)width, 2, &pen);
    if (dash) GdipSetPenDashStyle(pen, dash);
    if (closed) GdipDrawPolygon(gp, pen, p, n); else GdipDrawLines(gp, pen, p, n);
    GdipDeletePen(pen);
}
static void line(double x, double y, double x2, double y2, double width, COLORREF c, int dash)
{
    PtF p[2] = { { (float)x, (float)y }, { (float)x2, (float)y2 } };
    stroke(p, 2, width, c, dash, 0);
}
static void bar(double x, double y, double w, double h, COLORREF c)     /* sharp edges */
{
    RECT r = { (int)floor(x + 0.5), (int)floor(y + 0.5), 0, 0 };
    r.right = r.left + (int)(w + 0.5 > 1 ? w + 0.5 : 1); r.bottom = r.top + (int)(h + 0.5 > 1 ? h + 0.5 : 1);
    SetDCBrushColor(dc, c);
    FillRect(dc, &r, GetStockObject(DC_BRUSH));
}
static void frame(int x, int y, int w, int h, int t, COLORREF c)
{
    bar(x, y, w, t, c); bar(x, y + h - t, w, t, c); bar(x, y, t, h, c); bar(x + w - t, y, t, h, c);
}
static void wtext(const WCHAR *s, int face, double px, double x, double base, COLORREF c)
{
    SelectObject(dc, font_of(face, (int)(px + 0.5)));
    SetTextAlign(dc, TA_BASELINE | TA_LEFT); SetBkMode(dc, TRANSPARENT); SetTextColor(dc, c);
    TextOutW(dc, (int)floor(x + 0.5), (int)floor(base + 0.5), s, lstrlenW(s));
}
static void text(const char *s, int face, double px, double x, double base, COLORREF c)
{
    WCHAR w[600];
    int i;
    for (i = 0; s[i] && i < 599; i++) w[i] = (unsigned char)s[i];
    w[i] = 0;
    wtext(w, face, px, x, base, c);
}
static double text_w(const char *s, int face, double px)        /* exactly as text() draws it */
{
    static HDC m;
    SIZE z;
    if (!m) m = CreateCompatibleDC(NULL);
    SelectObject(m, font_of(face, (int)(px + 0.5)));
    GetTextExtentPoint32A(m, s, (int)strlen(s), &z);
    SelectObject(m, GetStockObject(SYSTEM_FONT));
    return z.cx;
}
static void dot(double x, double y, double r, COLORREF c)
{
    void *b;
    GdipCreateSolidFill(argb(c), &b);
    GdipFillEllipse(gp, b, (float)(x - r), (float)(y - r), (float)(2 * r), (float)(2 * r));
    GdipDeleteBrush(b);
}

#define BLACK RGB(0, 0, 0)
#define WHITE RGB(255, 255, 255)
#define GREY RGB(150, 150, 150)
#define DIM RGB(95, 95, 95)
#define PALE RGB(226, 226, 226)

static void draw_fence(int c, int open, double x, double w, double top, double bot, double s)
{
    double t = 0.055 * s, l = open ? x + w * 0.25 : x + w * 0.75, r = open ? x + w * 0.95 : x + w * 0.05, m = (top + bot) / 2, h = bot - top;
    if (t < 1) t = 1;
    if (c == '|') { bar(x + w / 2 - t / 2, top, t, h, ink); return; }
    if (c == '[' || c == ']') {
        bar(open ? l - t / 2 : l - t / 2, top, t, h, ink);
        bar(open ? l : r, top, fabs(r - l), t, ink); bar(open ? l : r, bot - t, fabs(r - l), t, ink);
        return;
    }
    if (c == '(' || c == ')') {                 /* a crescent: thick in the middle, thin at the ends */
        PtF p[34];
        void *b;
        int i;
        double thick = 0.085 * s < 1.2 ? 1.2 : 0.085 * s, side = open ? 1 : -1;
        for (i = 0; i <= 16; i++) {
            double u = i / 16.0, bow = 4 * u * (1 - u);
            p[i].X = (float)(r + (l - r) * bow); p[i].Y = (float)(top + h * u);
            p[33 - i].X = (float)(p[i].X + side * (0.35 + 0.65 * bow) * thick); p[33 - i].Y = p[i].Y;
        }
        GdipCreateSolidFill(argb(ink), &b);
        GdipFillPolygon(gp, b, p, 34, 0);
        GdipDeleteBrush(b);
        return;
    }
    {
        void *pen;
        double k = (l + r) / 2, q = h / 4;
        GdipCreatePen1(argb(ink), (float)(t < 1.2 ? 1.2 : t), 2, &pen);
        GdipDrawBezier(gp, pen, (float)r, (float)top, (float)k, (float)top, (float)k, (float)(top + 0.1 * h), (float)k, (float)(m - q * 0.6));
        GdipDrawBezier(gp, pen, (float)k, (float)(m - q * 0.6), (float)k, (float)(m - 0.02 * h), (float)k, (float)m, (float)l, (float)m);
        GdipDrawBezier(gp, pen, (float)l, (float)m, (float)k, (float)m, (float)k, (float)(m + 0.02 * h), (float)k, (float)(m + q * 0.6));
        GdipDrawBezier(gp, pen, (float)k, (float)(m + q * 0.6), (float)k, (float)(bot - 0.1 * h), (float)k, (float)bot, (float)r, (float)bot);
        GdipDeletePen(pen);
    }
}

static const Term *ghost;               /* where the shape was before the last step */

static void draw_plane(const Term *t, double x, double y, double side, double s)
{
    PtF p[64], q[64], c[200];
    int n = shape_points(t, p, 64), g = ghost && n ? shape_points(ghost, q, 64) : 0, i, k = 0, R = 1, every;
    double cx = x + side / 2, cy = y + side / 2, u, small_ = 0.44 * s;
    char lab[20];
    void *b;
    for (i = 0; i < n + g; i++) {
        PtF v = i < n ? p[i] : q[i - n];
        double m = fabs(v.X) > fabs(v.Y) ? fabs(v.X) : fabs(v.Y);
        if (m + 0.5 > R) R = (int)ceil(m + 0.5);
    }
    if (!n) R = 5;
    u = side / (2 * R);
    every = R <= 6 ? 1 : R <= 14 ? 2 : (R + 4) / 5;
    bar(x, y, side, side, WHITE);
    for (i = -R; i <= R; i += 1) if (i % every == 0) {
        bar(cx + i * u, y, 1, side, PALE); bar(x, cy + i * u, side, 1, PALE);
    }
    if (n) {
        for (i = 0; i < n; i++) { p[i].X = (float)(cx + p[i].X * u); p[i].Y = (float)(cy - p[i].Y * u); }
        GdipCreateSolidFill(argb(RGB(190, 190, 190)), &b);
        if (n > 2) GdipFillPolygon(gp, b, p, n, 0);
        GdipDeleteBrush(b);
    }
    line(x, cy, x + side, cy, 0.045 * s < 1 ? 1 : 0.045 * s, ink, 0); line(cx, y, cx, y + side, 0.045 * s < 1 ? 1 : 0.045 * s, ink, 0);
    if (small_ >= 9) for (i = -R + 1; i < R; i++) if (i && i % every == 0) {
        WCHAR w[20];
        int j;
        snprintf(lab, sizeof lab, "%d", abs(i));
        for (j = 0; (w[j + (i < 0)] = (WCHAR)lab[j]); j++) ;
        if (i < 0) w[0] = 0x2212;
        wtext(w, F_ROMAN, small_, cx + i * u - text_width(F_ROMAN, w) * small_ / 2, cy + small_ * 0.95, DIM);
        wtext(w, F_ROMAN, small_, cx - text_width(F_ROMAN, w) * small_ - 0.12 * s, cy - i * u + small_ * 0.3, DIM);
    }
    if (g) {
        for (i = 0; i < g; i++) { q[i].X = (float)(cx + q[i].X * u); q[i].Y = (float)(cy - q[i].Y * u); }
        stroke(q, g, 0.06 * s < 1 ? 1 : 0.06 * s, GREY, 1, 1);
    }
    if (n) {
        stroke(p, n, 0.09 * s < 1.5 ? 1.5 : 0.09 * s, ink, 0, 1);
        for (i = 0; i < n; i++) dot(p[i].X, p[i].Y, 0.11 * s, ink);
    } else {
        Known v = { t->k[0]->k[0]->op, 0 };
        for (i = 0; i <= 400; i++) {
            double f;
            v.v = -R + i * 2.0 * R / 400;
            f = value_of(t->k[0]->k[1], &v, 1);
            if (isfinite(f) && fabs(f) <= R) { if (k < 200) { c[k].X = (float)(cx + v.v * u); c[k++].Y = (float)(cy - f * u); } }
            if (k > 1 && (k == 200 || !isfinite(f) || fabs(f) > R || i == 400)) { stroke(c, k, 0.09 * s < 1.5 ? 1.5 : 0.09 * s, ink, 0, 0); c[0] = c[k - 1]; k = isfinite(f) && fabs(f) <= R; }
            else if (!isfinite(f) || fabs(f) > R) k = 0;
        }
    }
    frame((int)x, (int)y, (int)side, (int)side, 1, GREY);
}

static void draw_box(const Box *b, double x, double y, double z)       /* x, y: baseline; z: pixels per unit */
{
    const Box *k;
    double s = b->size * z;
    switch (b->kind) {
    case B_TEXT: wtext(b->s, b->face, s, x, y, ink); break;
    case B_LINE: bar(x, y - 0.03 * s, b->w * z, 0.055 * s, ink); break;
    case B_OPEN: case B_CLOSE: draw_fence(b->fence, b->kind == B_OPEN, x, b->w * z, y - b->a * z, y + b->d * z, s); break;
    case B_PLANE: draw_plane(b->t, x, y - b->a * z, b->w * z, s); break;
    case B_ROOT: {
        PtF p[5];
        double top = y - b->a * z + 0.06 * s, bot = y + b->d * z;
        p[0].X = (float)(x + 0.04 * s); p[0].Y = (float)(y - 0.24 * s); p[1].X = (float)(x + 0.15 * s); p[1].Y = (float)(y - 0.32 * s);
        p[2].X = (float)(x + 0.31 * s); p[2].Y = (float)bot; p[3].X = (float)(x + 0.5 * s); p[3].Y = (float)top;
        p[4].X = (float)(x + b->w * z); p[4].Y = (float)top;
        stroke(p, 5, 0.055 * s < 1 ? 1 : 0.055 * s, ink, 0, 0);
        break;
    }
    }
    for (k = b->kid; k; k = k->next) draw_box(k, x + k->x * z, y + k->y * z, z);
}

/* the smallest part under a point given in the box's own units */
static const Term *part_at(const Box *b, double x, double y)
{
    const Box *k;
    const Term *t;
    if (x < -0.08 || x > b->w + 0.08 || y < -b->a - 0.08 || y > b->d + 0.08) return NULL;
    for (k = b->kid; k; k = k->next) if ((t = part_at(k, x - k->x, y - k->y)) != NULL) return t;
    return b->t;
}
static const Box *box_of(const Box *b, const Term *t, double *x, double *y)
{
    const Box *k, *f;
    if (b->t == t) return b;
    for (k = b->kid; k; k = k->next) if ((f = box_of(k, t, x, y)) != NULL) { *x += k->x; *y += k->y; return f; }
    return NULL;
}
