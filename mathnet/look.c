/* look.c - turns a term into something that looks like a textbook.
 * How anything looks is written in LaTeX in mathnet.txt ("a^b looks like a^{b}");
 * latex.c finds the line that fits and lays it out. Only graphs are drawn here.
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

enum { B_GROUP, B_TEXT, B_LINE, B_OPEN, B_CLOSE, B_ROOT, B_PLANE, B_FRAME };
typedef struct Box Box;
struct Box {
    int kind, face, fence, level;       /* level: 1 + how loosely a drawn notation holds together */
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

/* a bracket as tall as what it holds */
static Box *fenced(Box *in, char open, char close, double size)
{
    Box *g = box(B_GROUP, size), *l = box(B_OPEN, size), *r = box(B_CLOSE, size);
    double a = in->a, d = in->d, w = size * (strchr("[|fcN", open) || open == '.' ? 0.2 : 0.3);
    if (a < ASC * size) a = ASC * size;
    if (d < DSC * size) d = DSC * size;
    if (open == '(' && a + d > 2 * size) w *= 1.25;
    l->fence = open; r->fence = close;
    l->w = r->w = w; l->a = r->a = a + 0.04 * size; l->d = r->d = d + 0.04 * size;
    if (open != '.') add(g, l, 0.02 * size);
    add(g, in, open == '[' ? 0.1 * size : 0);
    if (close != '.') add(g, r, open == '[' ? 0.1 * size : 0);
    g->w += 0.02 * size;
    return g;
}

static int is_op(const Term *t, const char *name, int n) { return t->n == n && t->op >= O_FIRSTNAME && !strcmp(opName[t->op], name); }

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

#include "latex.c"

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
    if (c == 'N') { bar(x + w * 0.3 - t / 2, top, t, h, ink); bar(x + w * 0.75 - t / 2, top, t, h, ink); return; }
    if (strchr("fFcC", c)) { bar(l - t / 2, top, t, h, ink); bar(open ? l : r, c == 'f' || c == 'F' ? bot - t : top, fabs(r - l), t, ink); return; }
    if (c == '<' || c == '>') { PtF p[3] = { { (float)r, (float)top }, { (float)l, (float)m }, { (float)r, (float)bot } }; stroke(p, 3, t < 1.2 ? 1.2 : t, ink, 0, 0); return; }
    if (c != '[' && c != ']' && c != '(' && c != ')' && c != '{' && c != '}') return;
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
    case B_FRAME: { double q = 0.05 * s < 1 ? 1 : 0.05 * s; frame((int)(x + 0.5), (int)(y - b->a * z + 0.5), (int)(b->w * z + 0.5), (int)((b->a + b->d) * z + 0.5), (int)(q + 0.5), ink); break; }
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
