/* mathnet.c - MathNet: a canvas where mathematics is objects and rules.
 *
 *   gcc -O2 -static -mwindows mathnet.c -o mathnet.exe -lgdiplus -lcomdlg32 -lgdi32 -Wl,--stack,67108864
 *
 *   engine.c     matching and rewriting; knows no mathematics
 *   mathnet.txt  the net: every idea, as rules
 *   look.c       textbook drawing
 *   mathnet.c    this file: the canvas, the list of ideas, the panel, the net view
 */
#define UNICODE
#define _UNICODE
#include <windows.h>
#include <windowsx.h>
#include <commdlg.h>
#include <shellapi.h>
#include "engine.c"
#include "look.c"

/* ------------------------------------------------------------ the canvas */

typedef struct Past { int ref; Kept *k; int by; struct Past *prev; } Past;     /* how an object got here */
typedef struct { double x, y; Kept *k; Past *past; int by; } Item;              /* x, y: left end of the baseline */
typedef struct { Item *it; int n; } Snap;

#define MAXITEMS 400
#define EM 30.0                         /* size of the mathematics at 100% */
static Item item[MAXITEMS];
static int nitem;
static Snap undoS[300], redoS[300];
static int nundo, nredo;

static struct { Term *spot; int by, stuck; } todo[MAXITEMS];    /* what each object would do next */
static int todoOld = 1;

static int sel = -1;                    /* selected object, and the part of it */
static const Term *part;
static int info = -1;                   /* idea shown in the panel */
static int view;                        /* 0 canvas, 1 net */
static int bigSteps = 1, playing;
static double panX = 60, panY = 60, zoom = 1;
static double netX, netY, netZ = 0;
static double unit_ = 1;                /* screen scaling */
static HWND win;
static int W, H;
static char message[300], netPath[MAX_PATH], filePath[MAX_PATH];
static int dirty;

enum { T_OFF, T_NEW, T_PART, T_FIND, T_NAME };
static struct { int mode, pos, pick; char s[600]; double x, y; } ed;    /* text being typed */

static Past *past_new(Kept *k, int by, Past *prev) { Past *p = malloc(sizeof *p); p->ref = 1; p->k = again(k); p->by = by; p->prev = prev; return p; }
static void past_drop(Past *p) { while (p && !--p->ref) { Past *q = p->prev; drop(p->k); free(p); p = q; } }
static void hold(Item *i) { again(i->k); if (i->past) i->past->ref++; }
static void let_go(Item *i) { drop(i->k); past_drop(i->past); }

static Snap snap(void)
{
    Snap s;
    int i;
    s.n = nitem; s.it = malloc((nitem + 1) * sizeof *s.it);
    for (i = 0; i < nitem; i++) { s.it[i] = item[i]; hold(&item[i]); }
    return s;
}
static void snap_free(Snap *s) { int i; for (i = 0; i < s->n; i++) let_go(&s->it[i]); free(s->it); }
static void changed(void) { todoOld = 1; dirty = 1; message[0] = 0; }
static void stop_typing(void);
static void remember(void)
{
    while (nredo) snap_free(&redoS[--nredo]);
    if (nundo == 300) { snap_free(&undoS[0]); memmove(undoS, undoS + 1, 299 * sizeof *undoS); nundo--; }
    undoS[nundo++] = snap();
    changed();
}
static void swap_state(Snap *from, int *nf, Snap *to, int *nt)
{
    int i;
    if (!*nf) return;
    stop_typing();
    to[(*nt)++] = snap();
    for (i = 0; i < nitem; i++) let_go(&item[i]);
    --*nf;
    nitem = from[*nf].n;
    memcpy(item, from[*nf].it, nitem * sizeof *item);
    free(from[*nf].it);
    sel = -1; part = NULL;
    changed();
}
static void undo(void) { swap_state(undoS, &nundo, redoS, &nredo); }
static void redo(void) { swap_state(redoS, &nredo, undoS, &nundo); }

/* "looks like" rules on the canvas: when they change, everything is drawn anew */
static long lookStamp;
static void gather_looks(void)
{
    static Arena lookMem;
    static long had[400];
    long now[400];
    int i, n = 0;
    Arena *old = arena;
    for (i = 0; i < nitem && n < 400; i++) if (item[i].k->t->op == O_RULE && item[i].k->t->v) now[n++] = item[i].k->id;
    if (n == nMyLooks && !memcmp(now, had, n * sizeof *now)) return;
    for (i = 0; i < nMyLooks; i++) free(myLooks[i]);
    clear_arena(&lookMem);
    arena = &lookMem;
    for (i = n = 0; i < nitem && n < 400; i++) if (item[i].k->t->op == O_RULE && item[i].k->t->v) {
        myLooks[n] = calloc(1, sizeof(Rule));
        make_rule(myLooks[n], copy(item[i].k->t), NULL, 0, -2);
        had[n++] = item[i].k->id;
    }
    nMyLooks = n;
    arena = old;
    lookStamp++;
}

static Box *box_for(Kept *k)
{
    gather_looks();
    if (k->box && k->stamp != lookStamp) { k->box = NULL; clear_arena(&k->look); }
    if (!k->box) {
        Arena *old = arena;
        k->stamp = lookStamp;
        arena = &k->look;
        k->box = typeset(k->t, 1, 0);
        arena = old;
    }
    return k->box;
}

static double sx(double x) { return (x + panX) * zoom * unit_; }
static double sy(double y) { return (y + panY) * zoom * unit_; }
static double wx(double x) { return x / (zoom * unit_) - panX; }
static double wy(double y) { return y / (zoom * unit_) - panY; }
static double pxem(void) { return EM * zoom * unit_; }

static int U(double v) { return (int)(v * unit_ + 0.5); }
#define TOP U(46)
#define LEFT U(236)
#define RIGHT U(330)
#define BOTTOM U(26)
static RECT middle(void) { RECT r = { LEFT, TOP, W - RIGHT, H - BOTTOM }; return r; }

static void refresh(void) { if (win) InvalidateRect(win, NULL, FALSE); }

/* rules lying on the canvas come before the ones in the net */
static Arena mineMem;
static void gather_mine(void)
{
    Arena *old = arena;
    int i;
    for (i = 0; i < nmine; i++) free(mine[i]);
    nmine = 0;
    clear_arena(&mineMem);
    arena = &mineMem;
    for (i = 0; i < nitem && nmine < 400; i++) if (item[i].k->t->op == O_RULE && !item[i].k->t->v) {
        Rule *r = malloc(sizeof *r);
        if (make_rule(r, item[i].k->t, NULL, 0, -2)) mine[nmine++] = r; else free(r);
    }
    arena = old;
}

static void look_ahead(void)
{
    int i, by;
    Rule *r;
    if (!todoOld) return;
    gather_mine();
    for (i = 0; i < nitem; i++) {
        todo[i].spot = NULL; todo[i].by = -1; todo[i].stuck = 0;
        if (item[i].k->t->op == O_RULE) continue;
        ready(item[i].k->t, 200000, 0.2);
        todo[i].spot = find_next(item[i].k->t, &by, &r);
        todo[i].by = by;
    }
    clear_arena(&work);
    todoOld = 0;
}

static int can_move(void) { int i; look_ahead(); for (i = 0; i < nitem; i++) if (todo[i].spot && !todo[i].stuck) return 1; return 0; }

static void extent(const Item *i, double *x0, double *y0, double *x1, double *y1)
{
    Box *b = box_for(i->k);
    *x0 = i->x; *x1 = i->x + b->w * EM; *y0 = i->y - b->a * EM; *y1 = i->y + b->d * EM;
}

/* objects that grew into each other: move the lower one down */
static void tidy(void)
{
    int i, j, again_ = 1, turns = 0;
    double a0, b0, a1, b1, c0, d0, c1, d1;
    while (again_ && turns++ < 60) {
        again_ = 0;
        for (i = 0; i < nitem; i++) for (j = 0; j < nitem; j++) if (i != j) {
            extent(&item[i], &a0, &b0, &a1, &b1); extent(&item[j], &c0, &d0, &c1, &d1);
            if (item[j].y < item[i].y || (item[j].y == item[i].y && j < i)) continue;
            if (a0 < c1 + 8 && c0 < a1 + 8 && d0 < b1 + 14 && b0 < d1) { item[j].y += b1 + 14.5 - d0; again_ = 1; }
        }
    }
}

static void become(int i, const Term *t, int by, int keepPast)
{
    Kept *k = keep(t);
    if (keepPast) item[i].past = past_new(item[i].k, item[i].by, item[i].past);
    else { past_drop(item[i].past); item[i].past = NULL; }
    drop(item[i].k);
    item[i].k = k; item[i].by = by;
}

/* go to the first empty box, so that typing fills it */
static int holds_part(const Term *t, const Term *p);
static const Term *hole_in(const Box *b, const Term *whole) { const Box *k; const Term *t; if (b->t && b->t->op == O_HOLE && holds_part(whole, b->t)) return b->t; for (k = b->kid; k; k = k->next) if ((t = hole_in(k, whole)) != NULL) return t; return NULL; }
static void to_hole(void)
{
    const Term *t;
    if (sel < 0 || part || item[sel].k->t->op == O_RULE || !has_hole(item[sel].k->t)) return;
    t = hole_in(box_for(item[sel].k), item[sel].k->t);
    if (t && t != item[sel].k->t) part = t;
}

static int progress(void)
{
    int i, by, moved = 0;
    Rule *r;
    Term *t;
    if (!can_move()) return 0;
    if (ed.mode == T_PART) stop_typing();
    remember();
    gather_mine();
    for (i = 0; i < nitem; i++) {
        int stuck = todo[i].stuck;
        if (item[i].k->t->op == O_RULE || stuck) continue;
        t = step(item[i].k->t, bigSteps, &by, &r);
        if (t && (fuel <= 0 || size_of(t, 60000) >= 60000)) {
            snprintf(message, sizeof message, tooBig ? "One of these needs a number longer than 18 digits, so it was left alone." : "One of these takes too many rules to finish, so it was left alone.");
            todo[i].stuck = 1; t = NULL;
        }
        if (t) {
            if (i == sel) part = NULL;
            become(i, t, by, 1); moved = 1;
        }
        clear_arena(&work);
    }
    if (!moved) { snap_free(&undoS[--nundo]); todoOld = 0; return 0; }
    tidy();
    if (info < 0 || sel >= 0) info = -1;
    to_hole();
    {
        char keepMsg[300];
        int stuck[MAXITEMS];
        for (i = 0; i < nitem; i++) stuck[i] = todo[i].stuck;
        strcpy(keepMsg, message);
        todoOld = 1; look_ahead();
        for (i = 0; i < nitem; i++) todo[i].stuck = stuck[i];
        strcpy(message, keepMsg);
    }
    return 1;
}

static int new_item(const Term *t, double x, double y, int by)
{
    if (nitem == MAXITEMS) { snprintf(message, sizeof message, "The canvas is full."); return -1; }
    item[nitem].x = x; item[nitem].y = y; item[nitem].k = keep(t); item[nitem].past = NULL; item[nitem].by = by;
    todoOld = 1;
    return nitem++;
}

static void remove_item(int i) { stop_typing(); let_go(&item[i]); memmove(item + i, item + i + 1, (--nitem - i) * sizeof *item); sel = -1; part = NULL; todoOld = 1; }

/* a line typed by hand; a_ij in a rule stands for the entries of any matrix */
static Term *read_line(Reader *r, const char *s)
{
    const char *p;
    int net = 0;
    if (strstr(s, "->") || strstr(s, "looks like")) for (p = s; p[0] && p[1] && p[2]; p++)
        if (isalpha((unsigned char)p[0]) && p[1] == '_' && p[2] >= 'i' && p[2] <= 'n' && (p == s || !isalnum((unsigned char)p[-1]))) net = 1;
    return read_term(r, s, net);
}

/* a free place near the middle of what is on screen */
static void free_place(const Term *t, double *x, double *y)
{
    Kept *k = keep(t);
    Box *b = box_for(k);
    RECT m = middle();
    double w = b->w * EM, top = b->a * EM, h = (b->a + b->d) * EM, a0, b0, a1, b1, c = (wx(m.left) + wx(m.right)) / 2;
    int i, hit;
    *x = c - w / 2;
    if (*x < wx(m.left) + 20) *x = wx(m.left) + 20;
    *y = wy(m.top) + 60 + top;
    do {
        for (hit = i = 0; i < nitem; i++) {
            extent(&item[i], &a0, &b0, &a1, &b1);
            if (a0 < *x + w + 20 && *x < a1 + 20 && b0 < *y - top + h + 24 && *y - top < b1 + 24) { *y = b1 + 25 + top; hit = 1; }
        }
    } while (hit);
    drop(k);
}

static void show_item(int i)            /* bring it into view */
{
    double x0, y0, x1, y1;
    RECT m = middle();
    if (i < 0) return;
    extent(&item[i], &x0, &y0, &x1, &y1);
    if (sy(y1) > m.bottom - U(30)) panY -= (sy(y1) - m.bottom + U(30)) / (zoom * unit_);
    if (sy(y0) < m.top + U(20)) panY += (m.top + U(20) - sy(y0)) / (zoom * unit_);
    if (sx(x1) > m.right - U(20)) panX -= (sx(x1) - m.right + U(20)) / (zoom * unit_);
    if (sx(x0) < m.left + U(20)) panX += (m.left + U(20) - sx(x0)) / (zoom * unit_);
}

static Term *idea_term(int c)
{
    Reader r;
    Term *t = concepts[c].trial[0] ? read_line(&r, concepts[c].trial) : concepts[c].nrules ? copy(rules[concepts[c].firstRule]->src) : NULL;
    if (t && concepts[c].made) { ready(t, 3000000, 2); nmine = 0; t = settle_by(t, -1); }
    return t;
}

static void spawn(int c, int here, double x, double y)
{
    Term *t = idea_term(c);
    if (!t) return;
    remember();
    if (!here) free_place(t, &x, &y);
    sel = new_item(t, x, y, -1); part = NULL;
    clear_arena(&work);
    info = c; view = 0;
    tidy(); show_item(sel); to_hole(); refresh();
}

/* -------------------------------------------------------------- the net */

static const char *starter =
    "# symbol\n\"A mark. It means nothing until a rule mentions it.\"\ntry x\n";

static char *read_file(const char *name)
{
    FILE *f = fopen(name, "rb");
    char *s;
    long n;
    if (!f) return NULL;
    fseek(f, 0, SEEK_END); n = ftell(f); rewind(f);
    s = malloc(n + 1);
    s[fread(s, 1, n, f)] = 0;
    fclose(f);
    return s;
}

static Arena ruleMem;
static Box *ruleBox[MAXRULES];

static double node_w(int c) { return text_w(concepts[c].name, F_BOLD, 13) + 16; }

static void place_net(void)
{
    static int row[MAXCONCEPTS][MAXCONCEPTS], cnt[MAXCONCEPTS];
    double key[MAXCONCEPTS], y;
    int i, j, k, top = 0, turn;
    memset(cnt, 0, sizeof cnt);
    for (i = 0; i < nconcepts; i++) {
        Concept *c = &concepts[i];
        row[c->level][cnt[c->level]++] = i;
        if (c->level > top) top = c->level;
    }
    for (turn = 0; turn < 24; turn++) {
        for (i = 0, y = 0; i <= top; i++) {             /* a long row is folded into two */
            int folds = cnt[i] > 6 ? 2 : 1;
            for (k = 0; k < folds; k++) {
                double total = 0, x = 0;
                for (j = k; j < cnt[i]; j += folds) total += node_w(row[i][j]) + 26;
                for (j = k; j < cnt[i]; j += folds) {
                    Concept *c = &concepts[row[i][j]];
                    c->x = x + node_w(row[i][j]) / 2 + 13 - total / 2; c->y = y;
                    x += node_w(row[i][j]) + 26;
                }
                y -= k + 1 < folds ? 36 : 56;
            }
        }
        for (i = 0; i <= top; i++) {
            for (j = 0; j < cnt[i]; j++) {
                int c = row[i][j], n = 0;
                double s = 0;
                for (k = 0; k < concepts[c].ndeps; k++) { s += concepts[concepts[c].deps[k]].x; n++; }
                for (k = 0; k < nconcepts; k++) { int m; for (m = 0; m < concepts[k].ndeps; m++) if (concepts[k].deps[m] == c) { s += concepts[k].x; n++; } }
                key[c] = n ? s / n : concepts[c].x;
            }
            for (j = 1; j < cnt[i]; j++) for (k = j; k && key[row[i][k]] < key[row[i][k - 1]]; k--) { int t = row[i][k]; row[i][k] = row[i][k - 1]; row[i][k - 1] = t; }
        }
    }
}

static int read_net(void)
{
    char *s = read_file(netPath);
    int i, ok;
    Arena *old = arena;
    if (!s) { s = malloc(strlen(starter) + 1); strcpy(s, starter); ok = load_net(s); snprintf(netError, sizeof netError, "mathnet.txt is missing from the program's folder, so there are no rules."); }
    else ok = load_net(s);
    free(s);
    clear_arena(&ruleMem);
    arena = &ruleMem;
    for (i = 0; i < nrules; i++) ruleBox[i] = typeset(rules[i]->src, 1, 0);
    arena = old;
    if (info >= nconcepts) info = -1;
    place_net();
    netZ = 0;
    todoOld = 1;
    return ok;
}

/* -------------------------------------------------------------- typing */

static int listTop, panelTop;

static struct { int idea; } offer[40];
static int noffer;

static int starts(const char *s, const char *with)       /* any word of s begins with it, case ignored */
{
    size_t n = strlen(with);
    for (; *s; s++) { while (*s == ' ' || *s == ',') s++; if (!_strnicmp(s, with, n)) return 1; while (*s && *s != ' ' && *s != ',') s++; if (!*s) break; }
    return 0;
}

static void find_offers(const char *q)
{
    int i, pass;
    noffer = 0;
    while (*q == ' ') q++;
    if (!*q) return;
    for (pass = 0; pass < 4; pass++) for (i = 0; i < nconcepts && noffer < 40; i++) {
        int j, fits = pass == 0 ? !_stricmp(concepts[i].name, q) : pass == 1 ? !_strnicmp(concepts[i].name, q, strlen(q)) : pass == 2 ? starts(concepts[i].also, q) : starts(concepts[i].name, q);
        for (j = 0; j < noffer; j++) if (offer[j].idea == i) fits = 0;
        if (fits) offer[noffer++].idea = i;
    }
}

/* "matrix 3 2", "3x3 matrix" */
static int sized_matrix(const char *s, char *out, size_t cap)
{
    int r, c, i, j, n = 0;
    char x[8];
    if (sscanf(s, "matrix %d %*[xXby] %d", &r, &c) != 2 && sscanf(s, "matrix %d%*[xX ]%d", &r, &c) != 2 &&
        !(sscanf(s, "%d %*[xXby] %d %7s", &r, &c, x) == 3 && !strcmp(x, "matrix")) && !(sscanf(s, "%d%*[xX]%d %7s", &r, &c, x) == 3 && !strcmp(x, "matrix"))) return 0;
    if (r < 1 || c < 1 || r > 12 || c > 12) return 0;
    out[n++] = '[';
    for (i = 0; i < r; i++) for (j = 0; j < c; j++) n += snprintf(out + n, cap - n, "0%s", j < c - 1 ? " " : i < r - 1 ? "; " : "]");
    return 1;
}

static int wordy(const char *s) { int n = 0; for (; *s; s++) { if (!isalpha((unsigned char)*s) && *s != ' ' && *s != '\'') return 0; n += *s != ' '; } return n > 1; }

/* "+ 3" adds on; "+" alone, or "and", is only the word */
static int adds_on(const char *p)
{
    if (isalpha((unsigned char)*p)) while (isalpha((unsigned char)*p)) p++;
    else while (*p && *p != '?' && *p != '$' && *p != '(' && *p != ' ' && *p != '\\' && !isalnum((unsigned char)*p)) p++;
    return p[strspn(p, " ")] != 0;
}

/* the text as a term; joining text like "+ 3" goes onto the selected part */
static Term *typed(char *err, size_t cap)
{
    char s[700];
    Reader r;
    Term *t;
    const char *p = ed.s;
    while (*p == ' ') p++;
    err[0] = 0;
    if (!*p) return NULL;
    if (sized_matrix(p, s, sizeof s)) return read_line(&r, s);
    if (ed.mode == T_PART && adds_on(p) && (sign_char((unsigned char)*p) || !strncmp(p, "implies ", 8) || strchr("+*/^=.<>", *p) || (p[0] == '-' && p[1] == ' ') || !strncmp(p, "->", 2) || !strncmp(p, "in ", 3) || !strncmp(p, "union ", 6) || !strncmp(p, "intersect ", 10) || !strncmp(p, "and ", 4) || !strncmp(p, "or ", 3))) {
        int it = op_id("this_part");
        Term *a = (Term *)(part ? part : item[sel].k->t);
        snprintf(s, sizeof s, "this_part %s", p);
        t = read_line(&r, s);
        if (!t) { snprintf(err, cap, "%s", r.err); return NULL; }
        return swap_names(t, &it, &a, 1);
    }
    t = read_line(&r, p);
    if (!t) snprintf(err, cap, "%s", r.err);
    return t;
}

static void start_typing(int mode, double x, double y, const char *s)
{
    ed.mode = mode; ed.x = x; ed.y = y; ed.pick = 0;
    snprintf(ed.s, sizeof ed.s, "%s", s);
    ed.pos = (int)strlen(ed.s);
    noffer = 0;
    if ((mode == T_NEW && wordy(ed.s)) || mode == T_FIND) find_offers(ed.s);
}
static void stop_typing(void) { ed.mode = T_OFF; noffer = 0; ed.s[0] = 0; }

static void type_on_part(const char *s)
{
    double x = 0, y = 0;
    const Box *b;
    if (sel < 0) return;
    if (!part) part = item[sel].k->t;
    b = box_of(box_for(item[sel].k), part, &x, &y);
    start_typing(T_PART, item[sel].x + x * EM, item[sel].y + box_for(item[sel].k)->d * EM + 14, s);
    (void)b;
}

static void put_part(Term *t)                   /* the selected part becomes t */
{
    Term *whole;
    if (sel < 0) return;
    if (ed.mode == T_PART) stop_typing();
    whole = replace_at(item[sel].k->t, part ? part : item[sel].k->t, t);
    remember();
    become(sel, whole, -1, 0);
    part = NULL;
    tidy(); show_item(sel); to_hole();
}

static void add_to_net(const char *asked)
{
    FILE *f;
    char *s, name[90];
    int n = 1, plain;
    if (sel < 0 || item[sel].k->t->op != O_RULE) return;
    for (snprintf(name, sizeof name, "%.60s", asked); find_concept(name) >= 0; ) snprintf(name, sizeof name, "%.60s %d", asked, ++n);     /* a taken name gets a number */
    f = fopen(netPath, "ab");
    if (!f) { snprintf(message, sizeof message, "mathnet.txt could not be written."); return; }
    s = text_of(item[sel].k->t);
    plain = isalpha((unsigned char)s[0]) && !strchr("tmlwhbsfr", s[0]);      /* "first", "try" and the like begin other lines */
    fprintf(f, "\n# %s\n\"Your own idea.\"\nfirst\n%s%s\n", name, plain ? "" : "rule ", s);
    fclose(f); free(s);
    remember(); remove_item(sel);
    read_net();
    info = find_concept(name);
    snprintf(message, sizeof message, netError[0] ? "%s" : "Added. It is at the end of mathnet.txt, and the rule on the canvas is no longer needed.", netError);
}

static void finish_typing(void)
{
    char err[200];
    Term *t;
    if (ed.mode == T_FIND) { if (noffer) { int c = offer[ed.pick].idea; stop_typing(); spawn(c, 0, 0, 0); } return; }
    if (ed.mode == T_NAME) { char n[60]; snprintf(n, sizeof n, "%s", ed.s); trim(n); if (n[0]) { stop_typing(); add_to_net(n); } return; }
    if (ed.mode == T_NEW && noffer && ed.pick < noffer) { int c = offer[ed.pick].idea; double x = ed.x, y = ed.y; stop_typing(); spawn(c, 1, x, y); return; }
    if (!ed.s[strspn(ed.s, " ")]) { stop_typing(); return; }
    t = typed(err, sizeof err);
    if (!t) { snprintf(message, sizeof message, "%s", err); return; }
    if (ed.mode == T_NEW) {
        double x = ed.x, y = ed.y;
        remember();
        sel = new_item(t, x, y, -1); part = NULL; info = -1;
        stop_typing(); tidy(); show_item(sel); to_hole();
    } else { stop_typing(); put_part(t); }
    clear_arena(&work);
}

static void key_typed(int c)
{
    int n = (int)strlen(ed.s);
    if (n >= 590) return;
    memmove(ed.s + ed.pos + 1, ed.s + ed.pos, n - ed.pos + 1);
    ed.s[ed.pos++] = (char)c;
}
static void after_typing(void)
{
    message[0] = 0; ed.pick = 0; noffer = 0;
    if ((ed.mode == T_NEW && wordy(ed.s)) || ed.mode == T_FIND) find_offers(ed.s);
}

/* ------------------------------------------- what can be done with a thing */

/* Every idea has an example. Put the selected object into the example in place
 * of one of its parts: if one of that idea's rules fits, it is something that
 * can be done with the object. Nothing about this is written down anywhere. */
typedef struct { int idea; Kept *k; } Deed;
static Deed deed[40];
static int ndeed;
static long deedFor;                    /* serial number of the object the list is about */

static int first_symbol(const Term *t) { int i, s; if (is_sym(t) && !isFn[t->op]) return t->op; for (i = 0; i < t->n; i++) if ((s = first_symbol(t->k[i])) >= 0) return s; return -1; }

/* a rule that takes just anything in that place says nothing about this object */
static int looks_at(const Rule *r, int i, const Term *t)
{
    const Term *p;
    int j;
    if (!r) return t->op == O_FN;
    for (j = 0; j <= i && j < r->lhs->n; j++) if (r->lhs->k[j]->op == O_ELL) return 0;
    if (i >= r->lhs->n) return 0;
    p = r->lhs->k[i];
    if (p->op != O_VAR) return 1;
    j = r->var[p->v & 255].kind;
    return j != K_ANY && (j != K_KNOWN || is_number(t));
}

static void find_deeds(void)
{
    int c, i, j;
    Kept *k = sel >= 0 ? item[sel].k : NULL;
    if ((k ? k->id : 0) == deedFor) return;
    for (i = 0; i < ndeed; i++) drop(deed[i].k);
    ndeed = 0; deedFor = k ? k->id : 0;
    if (!k || k->t->op == O_RULE || size_of(k->t, 300) >= 300) return;
    nmine = 0;
    for (c = 0; c < nconcepts && ndeed < 40; c++) {
        Term *t, *best = NULL;
        Reader r;
        if (!concepts[c].trial[0] || concepts[c].made) continue;
        t = read_line(&r, concepts[c].trial);
        if (!t || t->op == O_RULE || is_sym(t)) continue;
        for (i = 0; i < t->n && !best; i++) {
            Term *w = with_part(t, i, k->t), *q;
            int by, letter = mentions(k->t, sym("x")) ? op_id("x") : first_symbol(k->t);
            Rule *rule;
            if (isBinder[t->op] && i == 0) {
                for (j = 1; j < t->n && !is_sym(t->k[j]); j++) ;
                if (letter < 0 && j < t->n) continue;
                for (j = 1; j < t->n; j++) if (is_sym(w->k[j])) w = with_part(w, j, sym(opName[letter]));
            }
            if (t->op == O_APPLY && i == 0 && k->t->op != O_FN) continue;
            ready(w, 20000, 0.25);
            q = rewrite(w, &by, &rule);
            if (q && by == c && fuel > 0 && looks_at(rule, i, k->t)) best = w;
        }
        if (best) { deed[ndeed].idea = c; deed[ndeed++].k = keep(best); }
        clear_arena(&work);
    }
    todoOld = 1;
}

/* two objects dropped next to each other can be joined */
static const struct { const char *face; int op; } joins[] = {
    { "+", O_ADD }, { "-", O_SUB }, { "\\times", O_MUL }, { "\\div", O_DIV }, { "=", O_EQ }, { "f(\\;)", O_APPLY }, { "(\\;,\\;)", O_TUPLE } };
#define NJOINS 7
static int joinA = -1, joinB = -1;      /* left and right object */

static void join(int how)
{
    Term *a = item[joinA].k->t, *b = item[joinB].k->t, *t;
    int op = joins[how].op, l = joinA, r = joinB;
    double x = item[l].x, y = item[l].y;
    if (op == O_SUB) t = mk2(O_ADD, a, mk1(O_NEG, b));
    else if (op == O_APPLY) t = apply(a, &b, 1);
    else { Term *two[2] = { a, b }; t = build(op, two, 2); }
    remember();
    sel = new_item(t, x, y, -1);
    if (sel >= 0) { int s = sel, hi = l > r ? l : r, lo = l > r ? r : l; remove_item(hi); remove_item(lo); sel = s - 2; }
    joinA = joinB = -1; part = NULL; info = -1;
    clear_arena(&work);
    tidy(); show_item(sel);
}

static int holds_part(const Term *t, const Term *p) { int i; if (t == p) return 1; for (i = 0; i < t->n; i++) if (holds_part(t->k[i], p)) return 1; return 0; }

/* the matrix that is, or holds, the selected part */
static const Term *matrix_at(void)
{
    const Term *t, *best = NULL;
    int i;
    if (sel < 0) return NULL;
    for (t = item[sel].k->t; t;) {
        if (t->op == O_MATRIX && t->n && t->k[0]->op == O_ROW) best = t;
        if (!part || t == part) break;
        for (i = 0; i < t->n && !holds_part(t->k[i], part); i++) ;
        t = i < t->n ? t->k[i] : NULL;
    }
    return best;
}

static void resize_matrix(int rows, int cols)
{
    const Term *m = matrix_at();
    Term *k[MAXPARTS], *c[MAXPARTS], *t;
    int i, j, h, w;
    if (!m) return;
    h = m->n + rows; w = m->k[0]->n + cols;
    if (h < 1 || w < 1 || h > 12 || w > 12) return;
    for (i = 0; i < h; i++) {
        for (j = 0; j < w; j++) c[j] = i < m->n && j < m->k[i]->n ? m->k[i]->k[j] : num(0);
        k[i] = from_list(O_ROW, c, w);
    }
    t = from_list(O_MATRIX, k, h);
    part = m;
    put_part(t);
    clear_arena(&work);
}

/* --------------------------------------------------------- what is clicked */

enum { H_NONE, H_VIEW, H_UNDO, H_REDO, H_PROGRESS, H_PLAY, H_STEPS, H_RULES, H_OPEN, H_SAVE, H_FIND, H_IDEA, H_CHIP, H_SPAWN, H_DEED, H_PAST,
       H_JOIN, H_OFFER, H_ROWS, H_COLS, H_KEEP, H_NODE, H_COPY };
typedef struct { RECT r; int what, arg; } Hot;
static Hot hot[1200];
static int nhot;
static POINT mouse;

static void add_hot(int x, int y, int w, int h, int what, int arg)
{
    if (nhot == 1200) return;
    SetRect(&hot[nhot].r, x, y, x + w, y + h);
    hot[nhot].what = what; hot[nhot++].arg = arg;
}
static int hot_at(int x, int y) { int i; POINT p = { x, y }; for (i = nhot - 1; i >= 0; i--) if (PtInRect(&hot[i].r, p)) return i; return -1; }
static int over(int x, int y, int w, int h) { return mouse.x >= x && mouse.x < x + w && mouse.y >= y && mouse.y < y + h; }

static int button(const char *s, int x, int y, int h, int dark, int faint, int what, int arg)
{
    int w = (int)text_w(s, F_BOLD, U(13)) + U(20), hv = over(x, y, w, h) && !faint;
    bar(x, y, w, h, dark ? BLACK : hv ? PALE : WHITE);
    frame(x, y, w, h, U(2), faint ? GREY : BLACK);
    text(s, F_BOLD, U(13), x + U(10), y + h / 2 + U(5), dark ? WHITE : faint ? GREY : BLACK);
    add_hot(x, y, w, h, what, arg);
    return w;
}

static void clip(int l, int t, int r, int b)
{
    SelectClipRgn(dc, NULL); IntersectClipRect(dc, l, t, r, b);
    GdipSetClipRect(gp, (float)l, (float)t, (float)(r - l), (float)(b - t), 0);
}

/* text broken into lines; returns the height used */
static int paragraph(const char *s, int face, int px, int x, int y, int w, int lead)
{
    char ln[300];
    int n = 0, y0 = y;
    while (*s) {
        const char *e = s, *good = NULL;
        while (*e == ' ') e++;
        s = e;
        for (;;) {
            while (*e && *e != ' ') e++;
            n = (int)(e - s) < 299 ? (int)(e - s) : 299;
            memcpy(ln, s, n); ln[n] = 0;
            if (text_w(ln, face, px) > w && good) { e = good; break; }
            good = e;
            if (!*e) break;
            e++;
        }
        n = (int)(e - s) < 299 ? (int)(e - s) : 299;
        memcpy(ln, s, n); ln[n] = 0;
        text(ln, face, px, x, y + px, BLACK);
        y += lead;
        s = e;
    }
    return y - y0;
}

static int draw_fit(const Box *b, int x, int y, int w, double px, int *h)      /* top left corner; shrinks to fit */
{
    double s = px;
    if (b->w * s > w) s = w / b->w;
    if (s < 5) s = 5;
    if (y < H && y + (b->a + b->d) * s > 0) draw_box(b, x, y + b->a * s, s);
    *h = (int)((b->a + b->d) * s + 0.5);
    return (int)(b->w * s);
}

/* ------------------------------------------------------------- painting */

static void paint_top(void)
{
    int x = U(12), h = U(30), y = U(8), can = can_move();
    bar(0, 0, W, TOP, WHITE); bar(0, TOP - U(2), W, U(2), BLACK);
    text("MATHNET", F_BOLD, U(20), x, U(30), BLACK);
    x = LEFT + U(12);
    x += button("CANVAS", x, y, h, view == 0, 0, H_VIEW, 0) - U(2);
    x += button("NET", x, y, h, view == 1, 0, H_VIEW, 1) + U(18);
    x += button("PROGRESS", x, y, h, can, !can, H_PROGRESS, 0) + U(6);
    x += button(playing ? "STOP" : "PLAY", x, y, h, playing, !can && !playing, H_PLAY, 0) + U(6);
    x += button("UNDO", x, y, h, 0, !nundo, H_UNDO, 0) + U(6);
    x += button(bigSteps ? "STEP: ONE IDEA" : "STEP: ONE RULE", x, y, h, 0, 0, H_STEPS, 0) + U(18);
    x += button("OPEN", x, y, h, 0, 0, H_OPEN, 0) + U(6);
    x += button("SAVE", x, y, h, 0, !nitem, H_SAVE, 0) + U(6);
    button("EDIT RULES", x, y, h, 0, 0, H_RULES, 0);
}

static int listH;
static void paint_list(void)
{
    int i, y = TOP + U(50), row = U(23), shown = 0, x = U(12);
    bar(0, TOP, LEFT, H - TOP, WHITE); bar(LEFT - U(2), TOP, U(2), H - TOP - BOTTOM, BLACK);
    frame(x, TOP + U(10), LEFT - U(26), U(30), U(2), BLACK);
    add_hot(x, TOP + U(10), LEFT - U(26), U(30), H_FIND, 0);
    if (ed.mode == T_FIND) {
        char head[600];
        text(ed.s, F_UI, U(14), x + U(9), TOP + U(30), BLACK);
        memcpy(head, ed.s, ed.pos); head[ed.pos] = 0;
        bar(x + U(9) + text_w(head, F_UI, U(14)), TOP + U(16), U(2), U(18), BLACK);
    } else text("find an idea", F_UI, U(14), x + U(9), TOP + U(30), DIM);
    clip(0, TOP + U(48), LEFT - U(2), H - BOTTOM);
    y -= listTop;
    for (i = 0; i < (ed.mode == T_FIND && ed.s[0] ? noffer : nconcepts); i++) {
        int c = ed.mode == T_FIND && ed.s[0] ? offer[i].idea : i, on = c == info || (ed.mode == T_FIND && ed.s[0] && i == ed.pick);
        if (y > TOP + U(26) && y < H) {
            if (on) bar(0, y, LEFT - U(2), row, BLACK); else if (over(0, y, LEFT - U(2), row)) bar(0, y, LEFT - U(2), row, PALE);
            text(concepts[c].name, F_UI, U(14), x + U(4), y + U(16), on ? WHITE : BLACK);
            add_hot(0, y > TOP + U(48) ? y : TOP + U(48), LEFT - U(2), y > TOP + U(48) ? row : row - (TOP + U(48) - y), H_IDEA, c);
        }
        y += row; shown++;
    }
    listH = shown * row;
    clip(0, 0, W, H);
}

static int heading(const char *s, int x, int y) { text(s, F_BOLD, U(12), x, y + U(12), BLACK); bar(x, y + U(17), RIGHT - U(40), U(2), BLACK); return U(27); }

static int chips(const int *id, int n, int x, int y, int w)
{
    int i, cx = x, h = U(24), y0 = y;
    for (i = 0; i < n; i++) {
        const char *s = concepts[id[i]].name;
        int k = (int)text_w(s, F_UI, U(13)) + U(14);
        if (cx + k > x + w && cx > x) { cx = x; y += h + U(5); }
        if (over(cx, y, k, h)) bar(cx, y, k, h, PALE);
        frame(cx, y, k, h, 1, BLACK);
        text(s, F_UI, U(13), cx + U(7), y + U(16), BLACK);
        add_hot(cx, y, k, h, H_CHIP, id[i]);
        cx += k + U(5);
    }
    return y + h + U(14) - y0;
}

static int looks_same(const Term *a, const Term *b)
{
    PtF p[64], q[64];
    int i, n = shape_points(a, p, 64);
    if (!n || n != shape_points(b, q, 64)) return 0;
    for (i = 0; i < n; i++) if (fabs(p[i].X - q[i].X) > 1e-4 || fabs(p[i].Y - q[i].Y) > 1e-4) return 0;
    return 1;
}

static int panelH;
static void paint_panel(void)
{
    int l = W - RIGHT, x = l + U(20), w = RIGHT - U(40), y = TOP + U(16), i, h, n, ids[MAXCONCEPTS];
    bar(l, TOP, RIGHT, H - TOP, WHITE); bar(l, TOP, U(2), H - TOP - BOTTOM, BLACK);
    clip(l + U(2), TOP, W, H - BOTTOM);
    y -= panelTop;
    if (info >= 0) {
        Concept *c = &concepts[info];
        char up[64];
        for (i = 0; c->name[i]; i++) up[i] = (char)toupper((unsigned char)c->name[i]);
        up[i] = 0;
        y += paragraph(up, F_BOLD, U(18), x, y, w, U(22)) + U(4);
        y += paragraph(c->says, F_ROMAN, U(17), x, y, w, U(22)) + U(8);
        if ((view || sel < 0) && (c->trial[0] || c->nrules)) { button("PUT ON CANVAS", x, y, U(28), 0, 0, H_SPAWN, info); y += U(44); }
        if (c->ndeps) { y += heading("BUILT FROM", x, y); y += chips(c->deps, c->ndeps, x, y, w); }
    }
    if (view == 0 && sel >= 0) {
        Item *it = &item[sel];
        const Term *m = matrix_at();
        Past *p;
        if (it->k->t->op == O_RULE) {
            y += heading(it->k->t->v ? "YOUR NOTATION" : "YOUR RULE", x, y);
            y += paragraph(it->k->t->v ? "Only the picture changes. Rules still see what is on the left." : "It acts on everything on the canvas, before the rules in the net do.", F_ROMAN, U(16), x, y, w, U(21)) + U(8);
            button("ADD TO THE NET", x, y, U(28), 0, 0, H_KEEP, 0); y += U(44);
        }
        if (m) {
            int bx = x;
            char s[40];
            snprintf(s, sizeof s, "MATRIX  %d x %d", m->n, m->k[0]->n);
            y += heading(s, x, y);
            bx += button("+ ROW", bx, y, U(26), 0, 0, H_ROWS, 1) + U(5); bx += button("- ROW", bx, y, U(26), 0, m->n < 2, H_ROWS, -1) + U(5);
            y += U(31); bx = x;
            bx += button("+ COLUMN", bx, y, U(26), 0, 0, H_COLS, 1) + U(5); button("- COLUMN", bx, y, U(26), 0, m->k[0]->n < 2, H_COLS, -1);
            y += U(42);
        }
        if (it->past) {
            y += heading("HOW IT GOT HERE", x, y);
            n = 0;
            for (p = it->past; p; p = p->prev) n++;
            {
                Past *all[400];
                int by[400], k;
                n = n > 400 ? 400 : n;
                for (k = n - 1, p = it->past; k >= 0; k--, p = p->prev) { all[k] = p; by[k] = k == n - 1 ? it->by : all[k + 1]->by; }
                for (k = 0; k < n; k++) {
                    if (looks_same(all[k]->k->t, k + 1 < n ? all[k + 1]->k->t : it->k->t)) continue;
                    if (y < H && y > -U(600)) {
                        int top = y;
                        draw_fit(box_for(all[k]->k), x, y, w, U(17), &h);
                        add_hot(x, top, w, h, H_PAST, k);
                        if (over(x, top, w, h)) bar(x - U(8), top, U(3), h, BLACK);
                    } else { Box *b = box_for(all[k]->k); double s = U(17); if (b->w * s > w) s = w / b->w; h = (int)((b->a + b->d) * s); }
                    y += h + U(4);
                    wtext(L"\x2193", F_ROMAN, U(15), x, y + U(13), BLACK);
                    text(by[k] == -2 ? "your rule" : by[k] >= 0 ? concepts[by[k]].name : "", F_ROMAN, U(15), x + U(18), y + U(13), DIM);
                    y += U(21);
                }
                draw_fit(box_for(it->k), x, y, w, U(17), &h);
                y += h + U(20);
            }
        }
        find_deeds();
        if (ndeed) {
            y += heading("WHAT YOU CAN DO WITH IT", x, y);
            for (i = 0; i < ndeed; i++) {
                int top = y;
                text(concepts[deed[i].idea].name, F_ROMAN, U(15), x, y + U(12), DIM);
                y += U(18);
                draw_fit(box_for(deed[i].k), x, y, w, U(deed[i].k->t->n && ((Box *)box_for(deed[i].k))->a > 3 ? 12 : 17), &h);
                y += h + U(12);
                if (over(x, top, w, y - top - U(8))) bar(x - U(8), top, U(3), y - top - U(8), BLACK);
                add_hot(x, top, w, y - top - U(4), H_DEED, i);
            }
            y += U(10);
        }
    }
    if (info >= 0) {
        Concept *c = &concepts[info];
        for (n = i = 0; i < nconcepts; i++) { int j; for (j = 0; j < concepts[i].ndeps; j++) if (concepts[i].deps[j] == info) { ids[n++] = i; break; } }
        if (n && info) { y += heading("USED TO BUILD", x, y); y += chips(ids, n, x, y, w); }
        if (c->nrules) {
            char s[40];
            snprintf(s, sizeof s, c->nrules == 1 ? "ITS RULE" : "ITS %d RULES", c->nrules);
            y += heading(s, x, y);
            for (i = 0; i < c->nrules; i++) { draw_fit(ruleBox[c->firstRule + i], x, y, w, U(17), &h); y += h + U(9); }
        }
        if (!strcmp(c->name, "function")) { y += heading("ITS RULE", x, y); y += paragraph("Built in: (x -> body)(input) becomes body with input in place of x.", F_ROMAN, U(16), x, y, w, U(21)); }
    } else if (sel < 0 || view == 1) {
        y += heading("START HERE", x, y);
        if (view == 1) {
            y += paragraph("Everything here is built from the ideas below it. Click one to see what it is made of. Double-click to put it on the canvas.", F_ROMAN, U(17), x, y, w, U(22)) + U(12);
            y += paragraph("The lines are not drawn by hand. They are worked out from which ideas each rule uses.", F_ROMAN, U(17), x, y, w, U(22));
        } else {
            y += paragraph("Click an empty spot and type:", F_ROMAN, U(17), x, y, w, U(22)) + U(6);
            y += paragraph("matrix", F_UI, U(15), x + U(12), y, w, U(21)); y += paragraph("[1 2; 3 4] + [5 6; 7 8]", F_UI, U(15), x + U(12), y, w, U(21));
            y += paragraph("derivative(x^2, x)", F_UI, U(15), x + U(12), y, w, U(21)); y += paragraph("double(a) -> 2a", F_UI, U(15), x + U(12), y, w, U(21)) + U(10);
            y += paragraph("Then press PROGRESS, or Enter.", F_ROMAN, U(17), x, y, w, U(22)) + U(12);
            y += paragraph("Click any part of an object and type to replace it. Type + or = first to add on to it.", F_ROMAN, U(17), x, y, w, U(22)) + U(12);
            y += paragraph("Drop one object against another to join them.", F_ROMAN, U(17), x, y, w, U(22)) + U(12);
            y += paragraph("Anything with an arrow is a rule. It acts on everything else, and comes before the rules in the net.", F_ROMAN, U(17), x, y, w, U(22)) + U(12);
            y += paragraph("Say how something is drawn, in LaTeX. A ? is an empty box to type into:", F_ROMAN, U(17), x, y, w, U(22)) + U(6);
            y += paragraph("dist(a, b) looks like \\left| a - b \\right|", F_UI, U(15), x + U(12), y, w, U(21)); y += paragraph("dist(?, 3)", F_UI, U(15), x + U(12), y, w, U(21));
        }
    }
    panelH = y + panelTop - TOP;
    clip(0, 0, W, H);
}

static void paint_typing(void)
{
    char head[600], err[200];
    int x = (int)sx(ed.x), y = (int)sy(ed.y), i, w, h = U(30), px = U(17), rows = 0;
    Term *t;
    if (ed.mode != T_NEW && ed.mode != T_PART && ed.mode != T_NAME) return;
    if (ed.mode == T_NEW) y -= U(20);
    w = (int)text_w(ed.s, F_UI, px) + U(26);
    if (w < U(120)) w = U(120);
    if (ed.mode == T_NAME) { text("Call it:", F_UI, U(13), x, y - U(6), BLACK); }
    bar(x, y, w, h, WHITE); frame(x, y, w, h, U(2), BLACK);
    text(ed.s, F_UI, px, x + U(10), y + U(21), BLACK);
    memcpy(head, ed.s, ed.pos); head[ed.pos] = 0;
    bar(x + U(10) + text_w(head, F_UI, px), y + U(6), U(2), U(18), BLACK);
    y += h + U(6);
    if (ed.mode == T_NAME) return;
    if (noffer) {
        int n = noffer < 7 ? noffer : 7, bw = U(260);
        t = typed(err, sizeof err);
        rows = n + (t != NULL);
        bar(x, y, bw, rows * U(26) + U(4), WHITE); frame(x, y, bw, rows * U(26) + U(4), U(2), BLACK);
        for (i = 0; i < rows; i++) {
            int on = i == ed.pick || (i == n && ed.pick >= n), yy = y + U(2) + i * U(26);
            if (on) bar(x + U(2), yy, bw - U(4), U(26), BLACK);
            if (i < n) text(concepts[offer[i].idea].name, F_UI, U(15), x + U(10), yy + U(18), on ? WHITE : BLACK);
            else { snprintf(head, sizeof head, "as written: %.60s", ed.s); text(head, F_UI, U(13), x + U(10), yy + U(17), on ? WHITE : DIM); }
            add_hot(x, yy, bw, U(26), H_OFFER, i);
        }
        clear_arena(&work);
        return;
    }
    t = typed(err, sizeof err);                         /* what it will look like */
    if (t && size_of(t, 3000) < 3000) {
        Box *b = typeset(t, 1, 0);
        double s = pxem();
        int bw = (int)(b->w * s) + U(24), bh = (int)((b->a + b->d) * s) + U(16);
        bar(x, y, bw, bh, WHITE); frame(x, y, bw, bh, 1, GREY);
        draw_box(b, x + U(12), y + U(8) + b->a * s, s);
    } else if (err[0] && ed.s[1]) text(err, F_ROMAN, U(16), x + U(2), y + U(14), DIM);
    clear_arena(&work);
}

static void paint_canvas(void)
{
    int i, step_ = (int)(EM * zoom * unit_ * 1.0);
    RECT m = middle();
    double s = pxem(), x, y;
    bar(m.left, m.top, m.right - m.left, m.bottom - m.top, WHITE);
    if (step_ >= 12) {
        double gx = sx(0), gy = sy(0);
        int k0 = (int)ceil((m.left - gx) / s), j0 = (int)ceil((m.top - gy) / s), k, j;
        for (j = j0; gy + j * s < m.bottom; j++) for (k = k0; gx + k * s < m.right; k++) SetPixelV(dc, (int)(gx + k * s), (int)(gy + j * s), RGB(170, 170, 170));
    }
    look_ahead();
    for (i = 0; i < nitem; i++) {
        Box *b = box_for(item[i].k);
        const Box *f;
        double ix = sx(item[i].x), iy = sy(item[i].y);
        if (ix > m.right || ix + b->w * s < m.left || iy - b->a * s > m.bottom || iy + b->d * s + U(24) < m.top) continue;
        bar(ix - 2, iy - b->a * s - 2, b->w * s + 4, (b->a + b->d) * s + 4, WHITE);
        if (item[i].k->t->op == O_RULE) frame((int)ix - U(9), (int)(iy - b->a * s) - U(7), (int)(b->w * s) + U(18), (int)((b->a + b->d) * s) + U(14), U(2), BLACK);
        if (i == sel) {
            x = y = 0;
            f = part ? box_of(b, part, &x, &y) : b;
            if (!f) { f = b; x = y = 0; }
            bar(ix + x * s - U(3), iy + (y - f->a) * s - U(2), f->w * s + U(6), (f->a + f->d) * s + U(4), RGB(212, 212, 212));
        }
        ghost = NULL;
        if (item[i].past && item[i].k->t->n) {
            PtF p[64];
            Past *q;
            for (q = item[i].past; q && !ghost; q = q->prev) {
                const Term *t = q->k->t;                /* the last shape that differs, wherever it was */
                while (t && !shape_points(t, p, 64)) { const Term *n = NULL; int j; for (j = 0; j < t->n; j++) if (t->k[j]->n) n = t->k[j]; t = n; }
                if (t && !same(t, item[i].k->t) && shape_points(item[i].k->t, p, 64)) ghost = t;
            }
        }
        draw_box(b, ix, iy, s);
        ghost = NULL;
        if (todo[i].spot && !todo[i].stuck) {
            x = y = 0;
            if ((f = box_of(b, todo[i].spot, &x, &y)) != NULL) {
                double yy = iy + (y + f->d) * s + U(4);
                char l[80];
                bar(ix + x * s, yy, f->w * s, U(3), BLACK);
                snprintf(l, sizeof l, "%s", todo[i].by == -2 ? "your rule" : todo[i].by >= 0 ? concepts[todo[i].by].name : "");
                if (zoom > 0.5) text(l, F_ROMAN, U(14), ix + x * s, iy + b->d * s + U(20), DIM);
            }
        }
    }
    if (joinA >= 0 && joinB >= 0 && joinA < nitem && joinB < nitem) {
        double x0, y0, x1, y1, a0, b0, a1, b1;
        int bx, by, k, w = 0;
        extent(&item[joinA], &x0, &y0, &x1, &y1); extent(&item[joinB], &a0, &b0, &a1, &b1);
        static Arena faceMem;
        static Box *face[NJOINS];
        if (!face[0]) { Arena *old = arena; arena = &faceMem; for (k = 0; k < NJOINS; k++) face[k] = tex_words(joins[k].face, 1); arena = old; }
        for (k = 0; k < NJOINS; k++) w += (int)(face[k]->w * U(20)) + U(18);
        bx = (int)((sx(x1) + sx(a0)) / 2) - w / 2; by = (int)sy(y0 < b0 ? y0 : b0) - U(50);
        if (bx + w > m.right) bx = m.right - w - U(6);
        if (bx < m.left) bx = m.left + U(6);
        if (by < m.top + U(4)) by = (int)sy(y1 > b1 ? y1 : b1) + U(28);
        bar(bx, by, w, U(34), WHITE); frame(bx, by, w, U(34), U(2), BLACK);
        for (k = 0; k < NJOINS; k++) {
            int kw = (int)(face[k]->w * U(20)) + U(18), on = over(bx, by, kw, U(34));
            if (on) bar(bx, by, kw, U(34), BLACK);
            ink = on ? WHITE : BLACK; draw_box(face[k], bx + U(9), by + U(23), U(20)); ink = BLACK;
            add_hot(bx, by, kw, U(34), H_JOIN, k);
            bx += kw;
        }
    }
    paint_typing();
}

static double nx(double x) { return x * netZ + netX; }
static double ny(double y) { return y * netZ + netY; }
static void fit_net(void)
{
    RECT m = middle();
    double x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9, a, b;
    int i;
    for (i = 0; i < nconcepts; i++) {
        double w = text_w(concepts[i].name, F_BOLD, 13) / 2 + 12;
        if (concepts[i].x - w < x0) x0 = concepts[i].x - w;
        if (concepts[i].x + w > x1) x1 = concepts[i].x + w;
        if (concepts[i].y < y0) y0 = concepts[i].y;
        if (concepts[i].y > y1) y1 = concepts[i].y;
    }
    a = (m.right - m.left - U(30)) / (x1 - x0); b = (m.bottom - m.top - U(70)) / (y1 - y0 + 10);
    netZ = a < b ? a : b;
    if (netZ > 1.5 * unit_) netZ = 1.5 * unit_;
    netX = (m.left + m.right) / 2 - (x0 + x1) / 2 * netZ; netY = (m.top + m.bottom) / 2 - (y0 + y1) / 2 * netZ;
}

static void paint_net(void)
{
    RECT m = middle();
    int i, j, pass;
    char up[MAXCONCEPTS] = { 0 }, down[MAXCONCEPTS] = { 0 };
    if (netZ <= 0) fit_net();
    bar(m.left, m.top, m.right - m.left, m.bottom - m.top, WHITE);
    if (info >= 0) {
        up[info] = down[info] = 1;
        for (i = info; i >= 0; i--) if (up[i]) for (j = 0; j < concepts[i].ndeps; j++) up[concepts[i].deps[j]] = 1;
        for (i = info; i < nconcepts; i++) for (j = 0; j < concepts[i].ndeps; j++) if (down[concepts[i].deps[j]]) down[i] = 1;
    }
    for (pass = 0; pass < 2; pass++) for (i = 0; i < nconcepts; i++) for (j = 0; j < concepts[i].ndeps; j++) {
        Concept *a = &concepts[i], *b = &concepts[concepts[i].deps[j]];
        int on = info >= 0 && up[i];
        if (on != pass) continue;
        if (on) line(nx(b->x), ny(b->y - 11), nx(a->x), ny(a->y + 11), U(2), BLACK, 0);
        else line(nx(b->x), ny(b->y - 11), nx(a->x), ny(a->y + 11), 1, info >= 0 && down[concepts[i].deps[j]] ? RGB(110, 110, 110) : RGB(205, 205, 205), info >= 0 && down[concepts[i].deps[j]] ? 1 : 0);
    }
    for (i = 0; i < nconcepts; i++) {
        Concept *c = &concepts[i];
        double px = 13 * netZ, w = text_w(c->name, F_BOLD, px) + 16 * netZ, h = 23 * netZ;
        int x = (int)(nx(c->x) - w / 2), y = (int)(ny(c->y) - h / 2), on = up[i], hv = over(x, y, (int)w, (int)h);
        int faint = info >= 0 && !up[i] && !down[i];
        bar(x, y, w, h, on ? BLACK : hv ? PALE : WHITE);
        frame(x, y, (int)w, (int)h, faint ? 1 : U(2) * (netZ < 0.7 ? 0 : 1) + (netZ < 0.7), faint ? GREY : BLACK);
        text(c->name, F_BOLD, px, x + 8 * netZ, y + h / 2 + px * 0.33, on ? WHITE : faint ? RGB(120, 120, 120) : BLACK);
        add_hot(x, y, (int)w, (int)h, H_NODE, i);
    }
}

static void paint_bottom(void)
{
    const char *s;
    char b[40];
    bar(0, H - BOTTOM, W, BOTTOM, WHITE); bar(0, H - BOTTOM, W, U(2), BLACK);
    if (message[0]) s = message;
    else if (netError[0]) s = netError;
    else if (ed.mode == T_NEW) s = noffer ? "Up and Down to choose, Enter to place it, Esc to cancel." : "Enter to place it, Esc to cancel.";
    else if (ed.mode == T_PART) s = part && part->op == O_HOLE ? "Enter to fill the box and go to the next one. Esc to cancel." : "Enter to replace the grey part. Esc to cancel.";
    else if (joinA >= 0) s = "Choose how to join them, or click elsewhere to leave them side by side.";
    else if (view == 1) s = "Click an idea to see what it is built from. Double-click to put it on the canvas. Wheel zooms, drag moves.";
    else if (sel >= 0) s = "Type to replace the grey part. Up selects more. Drag to move, Ctrl+drag to copy, Delete to remove, double-click to edit as text.";
    else s = "Click an empty spot and type. Enter is Progress, Ctrl+Z is Undo. Wheel zooms, right-drag moves the canvas.";
    text(s, F_UI, U(12), U(12), H - U(8), BLACK);
    snprintf(b, sizeof b, "%d%%", (int)((view ? netZ / unit_ : zoom) * 100 + 0.5));
    text(b, F_UI, U(12), W - U(14) - text_w(b, F_UI, U(12)), H - U(8), BLACK);
}

static void paint(HDC to)
{
    static HBITMAP bmp;
    static int bw, bh;
    RECT m = middle();
    if (!dc) dc = CreateCompatibleDC(to);
    if (!bmp || bw != W || bh != H) {
        HBITMAP old = bmp;
        bmp = CreateCompatibleBitmap(to, W > 0 ? W : 1, H > 0 ? H : 1); bw = W; bh = H;
        SelectObject(dc, bmp);
        if (old) DeleteObject(old);
    }
    SelectClipRgn(dc, NULL);
    GdipCreateFromHDC(dc, &gp);
    GdipSetSmoothingMode(gp, 4);
    ink = BLACK; nhot = 0;
    clip(m.left, m.top, m.right, m.bottom);
    if (view == 0) paint_canvas(); else paint_net();
    clip(0, 0, W, H);
    paint_list(); paint_panel(); paint_top(); paint_bottom();
    GdipDeleteGraphics(gp); gp = NULL;
    SelectClipRgn(dc, NULL);
    BitBlt(to, 0, 0, W, H, dc, 0, 0, SRCCOPY);
}

/* ----------------------------------------------------------------- files */

static int save_to(const char *name)
{
    FILE *f = fopen(name, "wb");
    int i;
    if (!f) return 0;
    fprintf(f, "mathnet canvas\n");
    for (i = 0; i < nitem; i++) { char *s = text_of(item[i].k->t); fprintf(f, "%g %g | %s\n", item[i].x, item[i].y, s); free(s); }
    dirty = 0;
    return !fclose(f);
}

static int load_text(char *s, int located, double x, double y)       /* one object a line */
{
    char *p, *e;
    int bad = 0, n = 0;
    for (p = s; *p; p = e) {
        Reader r;
        Term *t;
        char *q;
        for (e = p; *e && *e != '\n'; e++) ;
        if (*e) *e++ = 0;
        trim(p);
        if (!*p) continue;
        if (located && ((q = strchr(p, '|')) == NULL || sscanf(p, "%lf %lf", &x, &y) != 2)) continue;
        t = read_line(&r, located ? q + 1 : p);
        if (!t) { bad++; continue; }
        sel = new_item(t, x, y, -1); n++;
        if (!located && sel >= 0) { double a, b, c, d; extent(&item[sel], &a, &b, &c, &d); y = d + 60; }
        clear_arena(&work);
    }
    if (bad) snprintf(message, sizeof message, "%d %s could not be read and %s left out.", bad, bad == 1 ? "line" : "lines", bad == 1 ? "was" : "were");
    return n;
}

static int load_from(const char *name)
{
    char *s = read_file(name);
    if (!s) return 0;
    remember();
    while (nitem) remove_item(nitem - 1);
    load_text(s, 1, 0, 0);
    free(s);
    sel = -1; part = NULL; dirty = 0;
    return 1;
}

static void ask_file(int save)
{
    OPENFILENAMEA o;
    char name[MAX_PATH] = "";
    if (!IsWindowVisible(win)) return;                  /* under test */
    memset(&o, 0, sizeof o);
    if (save) strcpy(name, filePath);
    o.lStructSize = sizeof o; o.hwndOwner = win; o.lpstrFile = name; o.nMaxFile = sizeof name;
    o.lpstrFilter = "MathNet canvas\0*.mathnet\0All files\0*.*\0"; o.lpstrDefExt = "mathnet";
    o.Flags = OFN_NOCHANGEDIR | (save ? OFN_OVERWRITEPROMPT : OFN_FILEMUSTEXIST);
    if (!(save ? GetSaveFileNameA(&o) : GetOpenFileNameA(&o))) return;
    if (!(save ? save_to(name) : load_from(name))) snprintf(message, sizeof message, save ? "It could not be saved there." : "That file could not be opened.");
    else strcpy(filePath, name);
}

static void copy_out(void)
{
    char *s;
    HGLOBAL h;
    if (sel < 0) return;
    s = text_of(part ? part : item[sel].k->t);
    if (OpenClipboard(win)) {
        EmptyClipboard();
        h = GlobalAlloc(GMEM_MOVEABLE, strlen(s) + 1);
        strcpy(GlobalLock(h), s); GlobalUnlock(h);
        SetClipboardData(CF_TEXT, h);
        CloseClipboard();
    }
    free(s);
}

static void paste_in(void)
{
    HANDLE h;
    char *s;
    if (!OpenClipboard(win)) return;
    if ((h = GetClipboardData(CF_TEXT)) != NULL && (s = GlobalLock(h)) != NULL) {
        if (ed.mode != T_OFF) { for (; *s && *s != '\n' && *s != '\r'; s++) if (*s >= 32 && *s < 127) key_typed(*s); after_typing(); }
        else {
            char *c = malloc(strlen(s) + 1);
            RECT m = middle();
            strcpy(c, s);
            remember();
            if (!load_text(c, 0, wx(m.left) + 60, wy((m.top + m.bottom) / 2))) { snap_free(&undoS[--nundo]); if (!message[0]) snprintf(message, sizeof message, "There is nothing to paste."); }
            else tidy();
            free(c);
        }
        GlobalUnlock(h);
    }
    CloseClipboard();
}

/* ------------------------------------------------------------- the mouse */

static struct { int on, x, y, moved, copy; double ox, oy; const Term *hit; } drag;     /* on: 1 object, 2 canvas, 3 net */

static int item_at(int x, int y, const Term **p)
{
    int i;
    for (i = nitem - 1; i >= 0; i--) {
        const Term *t = part_at(box_for(item[i].k), (wx(x) - item[i].x) / EM, (wy(y) - item[i].y) / EM);
        double a, b, c, d;
        if (t) { *p = t; return i; }
        extent(&item[i], &a, &b, &c, &d);
        if (wx(x) >= a && wx(x) <= c && wy(y) >= b && wy(y) <= d) { *p = item[i].k->t; return i; }
    }
    return -1;
}

static void open_rules(void) { if (!IsWindowVisible(win)) return; if ((INT_PTR)ShellExecuteA(win, "open", "notepad.exe", netPath, NULL, SW_SHOWNORMAL) <= 32) snprintf(message, sizeof message, "Open mathnet.txt, next to the program."); else snprintf(message, sizeof message, "Save the file in Notepad, then press F5 here."); }

static void set_play(int on)
{
    playing = on;
    if (!win) return;
    if (on) SetTimer(win, 1, 650, NULL); else KillTimer(win, 1);
}

static void act(int what, int arg)
{
    int i;
    Past *p;
    if (what != H_FIND && what != H_OFFER && ed.mode != T_OFF) stop_typing();
    joinA = what == H_JOIN ? joinA : -1;
    switch (what) {
    case H_VIEW: view = arg; break;
    case H_UNDO: set_play(0); undo(); break;
    case H_PROGRESS: view = 0; progress(); break;
    case H_PLAY: view = 0; set_play(!playing && can_move()); if (playing) progress(); break;
    case H_STEPS: bigSteps = !bigSteps; break;
    case H_RULES: open_rules(); break;
    case H_OPEN: ask_file(0); break;
    case H_SAVE: if (nitem) ask_file(1); break;
    case H_FIND: if (ed.mode != T_FIND) { start_typing(T_FIND, 0, 0, ""); listTop = 0; } break;
    case H_IDEA: if (view) { info = arg; sel = -1; part = NULL; panelTop = 0; } else { panelTop = 0; spawn(arg, 0, 0, 0); } break;
    case H_CHIP: info = arg; if (!view) { sel = -1; part = NULL; } panelTop = 0; break;
    case H_SPAWN: spawn(arg, 0, 0, 0); break;
    case H_NODE: info = arg; panelTop = 0; break;
    case H_DEED:
        if (arg < ndeed && sel >= 0) { Kept *k = again(deed[arg].k); remember(); become(sel, k->t, -1, 0); drop(k); part = NULL; info = -1; panelTop = 0; tidy(); show_item(sel); }
        break;
    case H_PAST:                                        /* take an earlier step out as an object of its own */
        if (sel < 0) break;
        for (i = 0, p = item[sel].past; p; p = p->prev) i++;
        for (p = item[sel].past; p && --i > arg; p = p->prev) ;
        if (p) { double x, y; Kept *k = again(p->k); remember(); free_place(k->t, &x, &y); sel = new_item(k->t, x, y, -1); part = NULL; drop(k); show_item(sel); }
        break;
    case H_JOIN: if (joinA >= 0 && joinB >= 0) join(arg); break;
    case H_OFFER: ed.pick = arg < 7 && arg < noffer ? arg : noffer; finish_typing(); break;
    case H_ROWS: resize_matrix(arg, 0); break;
    case H_COLS: resize_matrix(0, arg); break;
    case H_KEEP: if (sel >= 0) { double a, b, c, d; extent(&item[sel], &a, &b, &c, &d); start_typing(T_NAME, a, d + 34, ""); } break;
    }
}

static void mouse_down(int x, int y, int twice, int ctrl)
{
    int h = hot_at(x, y), i;
    const Term *t = NULL;
    RECT m = middle();
    POINT p = { x, y };
    message[0] = 0;
    if (h >= 0) {
        int what = hot[h].what, arg = hot[h].arg;
        if (what == H_NODE && twice) { spawn(arg, 0, 0, 0); return; }
        act(what, arg);
        return;
    }
    joinA = joinB = -1;
    if (!PtInRect(&m, p)) { if (ed.mode == T_FIND) stop_typing(); return; }
    if (view == 1) { drag.on = 3; drag.x = x; drag.y = y; drag.moved = 0; drag.ox = netX; drag.oy = netY; return; }
    i = item_at(x, y, &t);
    /* "+ " typed, then another object clicked: that object is the other side */
    if (ed.mode == T_PART && i >= 0 && i != sel) {
        const char *s = ed.s + strspn(ed.s, " ");
        size_t n = strspn(s, "+-*/=^");
        if (n == 1 && !s[1 + strspn(s + 1, " ")]) {
            char *o = text_of(item[i].k->t);
            if (strlen(o) < 560) {
                snprintf(ed.s, sizeof ed.s, "%c (%s)", *s, o);
                finish_typing();
                if (ed.mode == T_OFF) { int k = sel; remove_item(i); sel = k > i ? k - 1 : k; }
            }
            free(o);
            return;
        }
    }
    if (ed.mode != T_OFF) { if (ed.s[0] && ed.mode != T_FIND) { finish_typing(); if (ed.mode != T_OFF) return; } stop_typing(); i = item_at(x, y, &t); if (i < 0) return; }
    if (i >= 0) {
        if (twice) {
            char *s = text_of(item[i].k->t);
            sel = i; part = item[i].k->t;
            if (strlen(s) < 580) type_on_part(s); else snprintf(message, sizeof message, "This one is too long to edit as text.");
            free(s);
            return;
        }
        if (i != sel) panelTop = 0;
        sel = i; info = -1;
        part = NULL;
        drag.on = 1; drag.x = x; drag.y = y; drag.moved = 0; drag.copy = ctrl; drag.ox = item[i].x; drag.oy = item[i].y; drag.hit = t;
        return;
    }
    if (sel >= 0 || info >= 0) { sel = -1; part = NULL; info = -1; panelTop = 0; }
    start_typing(T_NEW, wx(x), wy(y), "");
}

static void mouse_move(int x, int y)
{
    mouse.x = x; mouse.y = y;
    if (!drag.on) return;
    if (!drag.moved && abs(x - drag.x) + abs(y - drag.y) < U(4)) return;
    if (!drag.moved && drag.on == 1) {
        remember();
        if (drag.copy) {
            Item c = item[sel];
            if (nitem < MAXITEMS) { hold(&c); item[nitem] = c; sel = nitem++; }
        }
    }
    drag.moved = 1;
    if (drag.on == 1 && sel >= 0) { item[sel].x = drag.ox + (x - drag.x) / (zoom * unit_); item[sel].y = drag.oy + (y - drag.y) / (zoom * unit_); }
    if (drag.on == 2) { panX = drag.ox + (x - drag.x) / (zoom * unit_); panY = drag.oy + (y - drag.y) / (zoom * unit_); }
    if (drag.on == 3) { netX = drag.ox + x - drag.x; netY = drag.oy + y - drag.y; }
}

static void mouse_up(void)
{
    int i, on = drag.on;
    drag.on = 0;
    if (on == 1 && sel >= 0 && !drag.moved) {           /* a click: the part under it */
        part = drag.hit;
        if (part == item[sel].k->t || (part && !holds_part(item[sel].k->t, part))) part = NULL;     /* a sign that belongs to the notation */
        return;
    }
    if (on == 1 && sel >= 0) {
        double a0, b0, a1, b1, c0, d0, c1, d1, reach = 40;
        part = NULL;
        extent(&item[sel], &a0, &b0, &a1, &b1);
        for (i = 0; i < nitem; i++) if (i != sel && item[i].k->t->op != O_RULE && item[sel].k->t->op != O_RULE) {
            extent(&item[i], &c0, &d0, &c1, &d1);
            if (a0 < c1 + reach && c0 < a1 + reach && b0 < d1 && d0 < b1) {
                int left = a0 + a1 < c0 + c1;           /* set it beside the other, on the same line */
                item[sel].y = item[i].y;
                item[sel].x = left ? c0 - (a1 - a0) - 12 : c1 + 12;
                joinA = left ? sel : i; joinB = left ? i : sel;
                break;
            }
        }
        todoOld = 1;
    }
    if (on == 3 && !drag.moved) { info = -1; panelTop = 0; }
}

static void wheel(int x, int y, int d)
{
    double k = pow(1.13, d / 120.0), a, b;
    if (x < LEFT) { listTop -= d / 2; if (listTop > listH - (H - TOP - U(48) - BOTTOM)) listTop = listH - (H - TOP - U(48) - BOTTOM); if (listTop < 0) listTop = 0; return; }
    if (x >= W - RIGHT) { panelTop -= d / 2; if (panelTop > panelH - (H - TOP - BOTTOM) + U(20)) panelTop = panelH - (H - TOP - BOTTOM) + U(20); if (panelTop < 0) panelTop = 0; return; }
    if (view == 1) {
        if (netZ * k < 0.25 || netZ * k > 5) return;
        a = (x - netX) / netZ; b = (y - netY) / netZ; netZ *= k; netX = x - a * netZ; netY = y - b * netZ;
        return;
    }
    if (zoom * k < 0.2 || zoom * k > 5) return;
    a = wx(x); b = wy(y); zoom *= k;
    panX = x / (zoom * unit_) - a; panY = y / (zoom * unit_) - b;
}

/* -------------------------------------------------------------- the keys */

static const Term *parent_of(const Term *t, const Term *p)
{
    int i;
    const Term *f;
    for (i = 0; i < t->n; i++) { if (t->k[i] == p) return t; if ((f = parent_of(t->k[i], p)) != NULL) return f; }
    return NULL;
}

static void next_part(int d)                    /* left and right: the neighbouring entry */
{
    const Term *flat[2000], *stack[2000], *t;
    int n = 0, s = 0, i, at = -1;
    stack[s++] = item[sel].k->t;
    while (s && n < 2000) {
        t = stack[--s];
        if (!t->n) { double x = 0, y = 0; if (box_of(box_for(item[sel].k), t, &x, &y)) { if (t == part) at = n; flat[n++] = t; } }
        for (i = t->n - 1; i >= 0 && s < 2000; i--) stack[s++] = t->k[i];
    }
    if (n) part = at < 0 ? flat[d > 0 ? 0 : n - 1] : flat[(at + d + n) % n];
}

static void key_down(int vk, int ctrl, int shift)
{
    int n = (int)strlen(ed.s), was = ed.mode;
    if (ctrl) {
        if (vk == 'Z') { if (ed.mode == T_OFF) { set_play(0); undo(); } }
        else if (vk == 'Y') redo();
        else if (vk == 'C') copy_out();
        else if (vk == 'X') { if (sel >= 0) { copy_out(); if (ed.mode == T_OFF && sel >= 0) { remember(); remove_item(sel); } } }
        else if (vk == 'V') paste_in();
        else if (vk == 'S') { if (filePath[0]) { if (!save_to(filePath)) snprintf(message, sizeof message, "It could not be saved."); else snprintf(message, sizeof message, "Saved."); } else ask_file(1); }
        else if (vk == 'O') ask_file(0);
        return;
    }
    if (vk == VK_F5) {
        stop_typing(); deedFor = -1;
        for (n = 0; n < ndeed; n++) drop(deed[n].k);
        ndeed = 0; info = -1;
        for (n = 0; n < nitem; n++) { item[n].by = -1; past_drop(item[n].past); item[n].past = NULL; }
        if (read_net()) snprintf(message, sizeof message, "Read %d ideas and %d rules.", nconcepts, nrules);
        return;
    }
    if (ed.mode != T_OFF) {
        switch (vk) {
        case VK_ESCAPE: stop_typing(); message[0] = 0; break;
        case VK_RETURN: finish_typing(); break;
        case VK_TAB: if (noffer) finish_typing(); break;
        case VK_LEFT: if (ed.pos) ed.pos--; break;
        case VK_RIGHT: if (ed.pos < n) ed.pos++; break;
        case VK_HOME: ed.pos = 0; break;
        case VK_END: ed.pos = n; break;
        case VK_UP: if (ed.pick) ed.pick--; break;
        case VK_DOWN: if (noffer) { int most = ed.mode == T_FIND ? noffer - 1 : noffer < 7 ? noffer : 7; if (ed.pick < most) ed.pick++; if (ed.mode == T_NEW && ed.pick == most && ed.pick < noffer) ed.pick = noffer; } break;
        case VK_BACK: if (ed.pos) { memmove(ed.s + ed.pos - 1, ed.s + ed.pos, n - ed.pos + 1); ed.pos--; after_typing(); } else if (!n && was == T_NEW) stop_typing(); break;
        case VK_DELETE: if (ed.pos < n) { memmove(ed.s + ed.pos, ed.s + ed.pos + 1, n - ed.pos); after_typing(); } break;
        }
        return;
    }
    switch (vk) {
    case VK_RETURN: view = 0; progress(); break;
    case VK_ESCAPE: joinA = -1; if (part) part = NULL; else sel = -1;
        if (sel < 0) info = -1;
        set_play(0); break;
    case VK_DELETE: if (sel >= 0) { remember(); remove_item(sel); joinA = -1; } break;
    case VK_BACK: if (sel >= 0) type_on_part(""); break;
    case VK_UP: if (sel >= 0 && part) {
        double x, y;
        do { part = parent_of(item[sel].k->t, part); x = y = 0; } while (part && !box_of(box_for(item[sel].k), part, &x, &y));
        if (part == item[sel].k->t) part = NULL;
    } break;
    case VK_LEFT: if (sel >= 0) next_part(-1); break;
    case VK_RIGHT: if (sel >= 0) next_part(1); break;
    case VK_TAB: if (sel >= 0) next_part(shift ? -1 : 1); break;
    }
}

static void char_in(int c)
{
    if (c < 32 || c > 126) return;
    if (ed.mode == T_OFF) {
        if (view) { act(H_FIND, 0); view = 0; }
        else if (sel >= 0) { char s[2] = { (char)c, 0 }; if (c == ' ') return; joinA = -1; type_on_part(s); message[0] = 0; return; }
        else {
            RECT m = middle();
            if (c == ' ') return;
            start_typing(T_NEW, wx((m.left + m.right) / 2) - 60, wy((m.top + m.bottom) / 2), "");
        }
    }
    key_typed(c); after_typing();
}

static LRESULT CALLBACK proc(HWND h, UINT msg, WPARAM w, LPARAM l)
{
    int x = GET_X_LPARAM(l), y = GET_Y_LPARAM(l);
    switch (msg) {
    case WM_SIZE: W = LOWORD(l); H = HIWORD(l); netZ = 0; break;
    case WM_ERASEBKGND: return 1;
    case WM_PAINT: { PAINTSTRUCT p; HDC d = BeginPaint(h, &p); if (W > 0 && H > 0) paint(d); EndPaint(h, &p); return 0; }
    case WM_LBUTTONDOWN: case WM_LBUTTONDBLCLK: SetCapture(h); mouse_down(x, y, msg == WM_LBUTTONDBLCLK, (w & MK_CONTROL) != 0); break;
    case WM_RBUTTONDOWN: SetCapture(h); if (view == 0) { drag.on = 2; drag.x = x; drag.y = y; drag.moved = 0; drag.ox = panX; drag.oy = panY; } break;
    case WM_MOUSEMOVE: mouse_move(x, y); break;
    case WM_LBUTTONUP: case WM_RBUTTONUP: mouse_up(); ReleaseCapture(); break;
    case WM_CAPTURECHANGED: return 0;
    case WM_MOUSEWHEEL: { POINT p = { x, y }; ScreenToClient(h, &p); wheel(p.x, p.y, GET_WHEEL_DELTA_WPARAM(w)); break; }
    case WM_KEYDOWN: key_down((int)w, GetKeyState(VK_CONTROL) < 0, GetKeyState(VK_SHIFT) < 0); break;
    case WM_CHAR: if (!(GetKeyState(VK_CONTROL) < 0) || GetKeyState(VK_MENU) < 0) char_in((int)w); break;
    case WM_TIMER: if (ed.mode == T_OFF && !drag.on && !progress()) set_play(0); break;
    case WM_GETMINMAXINFO: ((MINMAXINFO *)l)->ptMinTrackSize.x = U(1040); ((MINMAXINFO *)l)->ptMinTrackSize.y = U(520); return 0;
    case WM_CLOSE:
        if (dirty && nitem && IsWindowVisible(h)) {
            int a = MessageBoxA(h, "Save this canvas first?", "MathNet", MB_YESNOCANCEL | MB_ICONQUESTION);
            if (a == IDCANCEL) return 0;
            if (a == IDYES) { ask_file(1); if (dirty) return 0; }
        }
        DestroyWindow(h);
        return 0;
    case WM_DESTROY: win = NULL; PostQuitMessage(0); return 0;
    default: return DefWindowProcW(h, msg, w, l);
    }
    refresh();
    return 0;
}

/* what is there the first time */
static void first_canvas(void)
{
    static const struct { double x, y; const char *s; } d[] = {
        { 0, 40, "[1 2; 3 4] + [5 6; 7 8]" }, { 0, 150, "1/2 + 1/3" }, { 190, 150, "derivative(x^3 + 2x, x)" },
        { 0, 270, "reflect(square((1, 1), 1))" } };
    int i;
    Reader r;
    for (i = 0; i < 4; i++) { Term *t = read_line(&r, d[i].s); if (t) new_item(t, d[i].x, d[i].y, -1); clear_arena(&work); }
    tidy();
    sel = -1; dirty = 0;
}

static void open_window(HINSTANCE inst, int show, int w, int h)
{
    WNDCLASSW c;
    GpStart g = { 1, NULL, 0, 0 };
    ULONG_PTR token;
    HDC d;
    RECT r;
    char *p;
    SetProcessDPIAware();
    d = GetDC(NULL); unit_ = GetDeviceCaps(d, LOGPIXELSX) / 96.0; ReleaseDC(NULL, d);
    GdiplusStartup(&token, &g, NULL);
    GetModuleFileNameA(NULL, netPath, sizeof netPath);
    if ((p = strrchr(netPath, '\\')) != NULL) p[1] = 0;
    if (strlen(netPath) < sizeof netPath - 12) strcat(netPath, "mathnet.txt");
    memset(&c, 0, sizeof c);
    c.style = CS_DBLCLKS; c.lpfnWndProc = proc; c.hInstance = inst; c.hCursor = LoadCursorW(NULL, (LPCWSTR)IDC_ARROW); c.lpszClassName = L"MathNet";
    RegisterClassW(&c);
    SystemParametersInfoW(SPI_GETWORKAREA, 0, &r, 0);
    if (!w) { w = (r.right - r.left) * 9 / 10; h = (r.bottom - r.top) * 9 / 10; }
    win = CreateWindowExW(0, L"MathNet", L"MathNet", WS_OVERLAPPEDWINDOW, r.left + (r.right - r.left - w) / 2, r.top + (r.bottom - r.top - h) / 2, w, h, NULL, NULL, inst, NULL);
    GetClientRect(win, &r); W = r.right; H = r.bottom;
    panX = LEFT / unit_ + 50; panY = TOP / unit_ + 60;
    if (show) ShowWindow(win, show);
}

#ifndef MATHNET_TEST
int WINAPI WinMain(HINSTANCE inst, HINSTANCE prev, LPSTR cmd, int show)
{
    MSG m;
    (void)prev;
    open_window(inst, 0, 0, 0);
    read_net();
    if (*cmd == '"') { cmd++; if (strchr(cmd, '"')) *strchr(cmd, '"') = 0; }
    if (*cmd && load_from(cmd)) snprintf(filePath, sizeof filePath, "%s", cmd); else first_canvas();
    ShowWindow(win, show);
    while (GetMessageW(&m, NULL, 0, 0) > 0) { TranslateMessage(&m); DispatchMessageW(&m); }
    return 0;
}
#endif
