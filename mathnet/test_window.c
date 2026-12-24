/* Drives the real window (kept hidden) with clicks, keys and drags.
 *   gcc -O1 test_window.c -o tw.exe -lgdiplus -lcomdlg32 -lgdi32 -lpsapi -Wl,--stack,67108864
 *   tw.exe [folder for pictures] [random seed] */
#define MATHNET_TEST
#include "mathnet.c"
static int bads, checks;
static const char *pics;
static void key(int vk) { SendMessageW(win, WM_KEYDOWN, vk, 0); }
static void type(const char *s) { for (; *s; s++) SendMessageW(win, WM_CHAR, *s, 0); }
static void draw(void) { HDC d = GetDC(win); paint(d); ReleaseDC(win, d); }
static void click(int x, int y) { draw(); SendMessageW(win, WM_MOUSEMOVE, 0, MAKELPARAM(x, y)); SendMessageW(win, WM_LBUTTONDOWN, 0, MAKELPARAM(x, y)); SendMessageW(win, WM_LBUTTONUP, 0, MAKELPARAM(x, y)); }
static void drag_to(int x, int y, int x2, int y2, int k) { SendMessageW(win, WM_LBUTTONDOWN, k, MAKELPARAM(x, y)); SendMessageW(win, WM_MOUSEMOVE, k, MAKELPARAM((x + x2) / 2, (y + y2) / 2)); SendMessageW(win, WM_MOUSEMOVE, k, MAKELPARAM(x2, y2)); SendMessageW(win, WM_LBUTTONUP, 0, MAKELPARAM(x2, y2)); }
static int press(int what, int arg) { int i; draw(); for (i = nhot - 1; i >= 0; i--) if (hot[i].what == what && hot[i].arg == arg) { click((hot[i].r.left + hot[i].r.right) / 2, (hot[i].r.top + hot[i].r.bottom) / 2); return 1; } printf("no button %d %d\n", what, arg); bads++; return 0; }
static void shot(const char *name)
{
    char f[400];
    BITMAPINFOHEADER b = { sizeof b, W, H, 1, 24, 0, 0, 0, 0, 0, 0 };
    BITMAPFILEHEADER h = { 0x4D42, 0, 0, 0, 54 };
    int row = (W * 3 + 3) & ~3;
    char *px;
    FILE *o;
    if (!pics) return;
    draw(); draw();
    px = malloc(row * H);
    GetDIBits(dc, GetCurrentObject(dc, OBJ_BITMAP), 0, H, px, (BITMAPINFO *)&b, 0);
    snprintf(f, sizeof f, "%s/%s.bmp", pics, name);
    h.bfSize = 54 + row * H;
    if ((o = fopen(f, "wb")) != NULL) { fwrite(&h, 14, 1, o); fwrite(&b, 40, 1, o); fwrite(px, row, H, o); fclose(o); }
    free(px);
}
static void ok(int yes, const char *what) { checks++; if (!yes) { bads++; printf("FAIL %s\n", what); } }
static void is(int i, const char *want)
{
    char *s = i >= 0 && i < nitem ? text_of(item[i].k->t) : NULL;
    checks++;
    if (!s || strcmp(s, want)) { bads++; printf("FAIL item %d of %d\n   got  %s\n   want %s   (%s)\n", i, nitem, s ? s : "nothing", want, message); }
    free(s);
}
static void wipe(void) { stop_typing(); set_play(0); while (nitem) remove_item(nitem - 1); view = 0; sel = info = -1; joinA = joinB = -1; panX = LEFT + 40; panY = TOP + 60; zoom = 1; bigSteps = 1; message[0] = 0; }
static void put(const char *s, int x, int y) { sel = -1; click(x, y); type(s); key(VK_RETURN); }
static void finish(void) { int i; for (i = 0; i < 200 && progress(); i++) ; }
static void part_xy(int i, const char *txt, int *x, int *y)      /* screen place of the first part that reads txt */
{
    static const Term *st[4000];
    int n = 0, j;
    st[n++] = item[i].k->t;
    while (n) {
        const Term *t = st[--n];
        char *s = text_of(t);
        double a = 0, b = 0;
        const Box *f;
        int hit = !strcmp(s, txt);
        free(s);
        if (hit && (f = box_of(box_for(item[i].k), t, &a, &b)) != NULL) { *x = (int)(sx(item[i].x) + (a + f->w / 2) * pxem()); *y = (int)(sy(item[i].y) + (b - 0.25) * pxem()); return; }
        for (j = t->n - 1; j >= 0 && n < 3900; j--) st[n++] = t->k[j];
    }
    printf("part %s not found\n", txt); bads++; *x = *y = 0;
}

#include <psapi.h>
static LONG WINAPI fell(EXCEPTION_POINTERS *e)
{
    DWORD_PTR base = (DWORD_PTR)GetModuleHandle(NULL), *f = (DWORD_PTR *)e->ContextRecord->Ebp;
    int i;
    printf("CRASH %lx at %lx (nitem %d):", e->ExceptionRecord->ExceptionCode, (DWORD)((DWORD_PTR)e->ExceptionRecord->ExceptionAddress - base + 0x400000), nitem);
    for (i = 0; i < 400; i++) { DWORD_PTR v = ((DWORD_PTR *)e->ContextRecord->Esp)[i]; if (v > base + 0x1000 && v < base + 0x30000) printf(" %lx", (DWORD)(v - base + 0x400000)); }
    (void)f; puts(""); fflush(stdout);
    return EXCEPTION_EXECUTE_HANDLER;
}

/* the letters and signs on the screen, in order; brackets as they are, an index after ^ or _ */
static void seen(const Box *b, double y, double size, char *o)
{
    const Box *k;
    int i;
    if (b->kind == B_TEXT) {
        if (b->size < size * 0.8) strcat(o, y < 0 ? "^" : "_");
        for (i = 0; b->s[i]; i++) sprintf(o + strlen(o), b->s[i] < 128 ? "%c" : "<%X>", b->s[i]);
    }
    if (b->kind == B_OPEN || b->kind == B_CLOSE) sprintf(o + strlen(o), "%c", b->fence);
    if (b->kind == B_LINE) strcat(o, "/");
    if (b->kind == B_FRAME) strcat(o, "#");
    if (b->kind == B_ROOT) strcat(o, "V");
    if (b->kind == B_PLANE) strcat(o, "PLANE");
    for (k = b->kid; k; k = k->next) seen(k, y + k->y, size, o);
}
static void shows(const char *in, const char *want)
{
    char o[4000] = "";
    Reader r;
    Term *t = read_line(&r, in);
    Kept *k;
    if (!t) { ok(0, in); return; }
    k = keep(t);
    seen(box_for(k), 0, 1, o);
    if (strcmp(o, want)) printf("   %s\n   is drawn %s\n   not      %s\n", in, o, want);
    ok(!strcmp(o, want), "drawn as it should be");
    drop(k);
}

int main(int argc, char **argv)
{
    int i, x, y, a, b, l;
    char s[600], *t1, *t2;
    SetUnhandledExceptionFilter(fell); setvbuf(stdout, NULL, _IONBF, 0);
    pics = argc > 1 && strcmp(argv[1], "-") ? argv[1] : NULL;
    srand(argc > 2 ? atoi(argv[2]) : 1);
    open_window(GetModuleHandle(NULL), 0, 1500, 900);
    strcpy(netPath, "mathnet.txt");
    ok(read_net(), "the net loads");
    first_canvas(); shot("01_first");
    ok(nitem == 4, "first canvas");
    progress(); shot("02_step"); finish(); shot("03_done");
    is(0, "[6, 8; 10, 12]"); is(1, "5 / 6"); is(2, "3 * x^2 + 2"); is(3, "shape((-1, 1), (-2, 1), (-2, 2), (-1, 2))");
    sel = 3; shot("04_history");
    while (nundo) undo();
    is(0, "[1, 2; 3, 4] + [5, 6; 7, 8]");
    for (i = 0; i < 3; i++) redo();
    ok(nredo >= 0, "redo");

    /* the word matrix makes a matrix */
    wipe(); l = LEFT + 120;
    click(l, 300); type("matr"); shot("05_typing"); type("ix"); key(VK_RETURN); is(0, "[1, 2; 3, 4]"); ok(sel == 0, "selected");
    part_xy(0, "2", &x, &y); click(x, y); ok(part && part->op == O_NUM && part->v == 2, "entry selected");
    type("1/2"); shot("06_entry"); key(VK_RETURN); is(0, "[1, 1 / 2; 3, 4]");
    sel = 0; press(H_ROWS, 1); is(0, "[1, 1 / 2; 3, 4; 0, 0]"); press(H_COLS, 1); is(0, "[1, 1 / 2, 0; 3, 4, 0; 0, 0, 0]"); press(H_ROWS, -1); press(H_COLS, -1); is(0, "[1, 1 / 2; 3, 4]");
    press(H_UNDO, 0); is(0, "[1, 1 / 2, 0; 3, 4, 0]");
    wipe(); click(l, 300); type("matrix 2 3"); key(VK_RETURN); is(0, "[0, 0, 0; 0, 0, 0]");
    click(l + 300, 300); type("3x3 matrix"); key(VK_RETURN); is(1, "[0, 0, 0; 0, 0, 0; 0, 0, 0]");

    /* two matrices, dropped together, added */
    wipe(); put("[1 2; 3 4]", l, 300); put("[10 20; 30 40]", l + 350, 300);
    part_xy(1, "[10, 20; 30, 40]", &x, &y); draw(); drag_to(x, y, l + 150, 320, 0);
    ok(joinA == 0 && joinB == 1, "join offered"); shot("07_join");
    press(H_JOIN, 0); is(0, "[1, 2; 3, 4] + [10, 20; 30, 40]"); ok(nitem == 1, "joined into one"); finish(); is(0, "[11, 22; 33, 44]");

    /* + then a click on another object */
    wipe(); put("[1 2; 3 4]", l, 250); put("[1 1; 1 1]", l, 480); sel = 0; part = NULL; type("*"); part_xy(1, "[1, 1; 1, 1]", &x, &y); click(x, y);
    ok(nitem == 1, "consumed"); is(0, "[1, 2; 3, 4] * [1, 1; 1, 1]"); finish(); is(0, "[3, 3; 7, 7]");
    /* adding on to a part */
    part_xy(0, "7", &x, &y); click(x, y); type("+ x"); key(VK_RETURN); is(0, "[3, 3; 7 + x, 7]"); finish(); is(0, "[3, 3; x + 7, 7]");

    /* rules on the canvas */
    wipe(); put("double(a) -> 2a", l, 250); put("double(21)", l, 350); shot("08_rule"); finish(); is(1, "42"); is(0, "double(a) -> 2 * a");
    wipe(); put("M -> [1 1; 1 0]", l, 250); put("M * M", l, 400); finish(); is(1, "[2, 1; 1, 1]");
    wipe(); put("trace([a b; c d]) -> a + d", l, 250); put("trace([1 2; 3 4])", l, 400); finish(); is(1, "5");
    wipe(); put("double([a_ij]) -> [2 * a_ij]", l, 250); put("double([1 2 3; 4 5 6])", l, 400); shot("09_anysize"); finish(); is(1, "[2, 4, 6; 8, 10, 12]");
    wipe(); put("x -> 3", l, 250); put("x^2 + 1", l, 400); put("derivative(x^2, x)", l, 500); finish(); is(1, "10"); is(2, "6");

    /* what can be done with it */
    wipe(); put("[2 1; 5 3]", l, 250); draw(); ok(ndeed >= 5, "deeds"); shot("10_deeds");
    for (i = 0; i < ndeed; i++) if (!strcmp(concepts[deed[i].idea].name, "inverse matrix")) break;
    ok(i < ndeed, "inverse offered"); act(H_DEED, i); is(0, "inverse([2, 1; 5, 3])"); shot("11_inverse"); finish(); is(0, "[3, -1; -5, 2]");
    wipe(); put("x^2 + 3x", l, 250); draw(); shot("12_deeds2"); for (i = 0; i < ndeed; i++) if (!strcmp(concepts[deed[i].idea].name, "derivative")) break; ok(i < ndeed, "derivative offered");
    wipe(); put("square", l, 480); draw(); shot("13_square"); is(0, "shape((1, 1), (2, 1), (2, 2), (1, 2))"); for (i = 0; i < ndeed; i++) if (!strcmp(concepts[deed[i].idea].name, "reflection")) break;
    ok(i < ndeed, "reflection offered"); act(H_DEED, i); finish(); shot("14_reflected"); is(0, "shape((-1, 1), (-2, 1), (-2, 2), (-1, 2))");

    /* and, or, not */
    wipe(); put("simplify((a and b) or (a and not b) or c)", l, 200); put("a and b or c", l, 300); draw();
    ok(sel == 1, "typed as written"); is(1, "a and b or c");
    for (i = 0; i < ndeed; i++) if (!strcmp(concepts[deed[i].idea].name, "truth table")) break;
    ok(i < ndeed, "truth table offered"); { int k; for (k = 0; k < ndeed && strcmp(concepts[deed[k].idea].name, "simplifying logic"); k++) ; ok(k < ndeed, "simplify offered"); } shot("23_logic"); if (i < ndeed) act(H_DEED, i); is(1, "table(a and b or c)"); shot("24_logic_table"); progress(); shot("25_logic_done"); is(0, "a or c");
    finish(); is(0, "a or c"); ok(item[1].k->t->op == O_MATRIX && item[1].k->t->n == 9, "nine rows");
    wipe(); type("truth table"); key(VK_RETURN); is(0, "table(a and b or c)");
    wipe(); type("simplify"); key(VK_RETURN); finish(); is(0, "a or c"); shot("26_simplify");

    wipe(); put("a and a or a", l, 300); ok(!can_move(), "logic is left as written"); is(0, "a and a or a");
    /* solving */
    wipe(); put("2x + 3 = 11", l, 200); draw(); ok(!can_move(), "an equation rests");
    for (i = 0; i < ndeed && strcmp(concepts[deed[i].idea].name, "solving for a letter"); i++) ;
    ok(i < ndeed, "solve offered"); if (i < ndeed) act(H_DEED, i); is(0, "solve(2 * x + 3 = 11, x)"); finish(); is(0, "x = 4"); shot("27_solve");
    wipe(); put("solve(x^2 - 5x + 6 = 0, x)", l, 250); for (i = 0; i < 9; i++) progress(); shot("28_quadratic"); finish(); is(0, "x = 3 or x = 2"); shot("29_quadratic_done");
    wipe(); put("solve(a x^2 + b x + c = 0, x)", l, 250); finish(); shot("30_formula");

    /* words, your rules, your own LaTeX, empty boxes */
    wipe(); put("truth(a) -> [true a false]", l, 150); put("truth(and)", l, 250); put("5& -> 6", l, 350); put("5&", l, 430); put("1 + 5 & 7", l, 500); shot("31_words"); progress(); is(1, "[true and false]"); is(3, "6"); shot("32_words_next"); finish(); is(1, "[false]");
    wipe(); put("[true a false]", l, 200); draw(); part_xy(0, "a", &x, &y); click(x, y); type("and"); key(VK_RETURN); is(0, "[true and false]"); finish(); is(0, "[false]");
    wipe(); put("add(a, b) looks like \\boxed{a} \\oplus \\boxed{b}", l, 150); put("add(a, b) -> a + b", l, 230); put("form -> add(?, ?)", l, 310); put("form", l, 400); finish(); is(3, "add(?, ?)");
    sel = 3; part = NULL; to_hole(); ok(part && part->op == O_HOLE, "the first box is chosen"); shot("33_boxes"); type("20"); key(VK_RETURN); is(3, "add(20, ?)"); ok(part && part->op == O_HOLE, "then the next"); shot("34_boxes_half"); type("22"); key(VK_RETURN); is(3, "add(20, 22)"); shot("35_boxes_full"); finish(); is(3, "42");
    wipe(); put("choose(?, ?)", l, 200); type("6"); key(VK_RETURN); type("3"); key(VK_RETURN); is(0, "choose(6, 3)"); shot("36_choose"); finish(); is(0, "20");
    wipe(); put("norm(v) looks like \\left\\| v \\right\\|_2", l, 150); put("norm([1; 2]) + norm(x + 1)", l, 260); put("half(x) -> $\\frac{x}{2}$", l, 380); put("half(half(y)) + half(3)", l, 460); progress(); put("a & b looks like a \\star b", l, 560); put("(a & b)^2 + (c & d)", l, 640); shot("37_latex"); part_xy(1, "x + 1", &x, &y); click(x, y); type("z"); key(VK_RETURN); is(1, "norm([1; 2]) + norm(z)");
    wipe(); put("$\\sum_{i=1}^{n} \\frac{i^2}{\\sqrt[3]{x+1}} \\leq \\int_0^\\infty e^{-x} \\, dx$", l, 180); put("$\\begin{pmatrix} a & b \\\\ c & ? \\end{pmatrix} \\otimes \\mathbb{R}^n \\to \\hat{v} \\cdot \\vec{w}$", l, 300); put("$f(x) = \\begin{cases} x^2 & x > 0 \\\\ 0 & \\text{otherwise} \\end{cases}$", l, 440); put("$\\lim_{x \\to 0} \\frac{\\sin x}{x} = 1, \\quad \\forall x \\in A : \\overline{x} \\neq \\{ y \\mid y < 2 \\}$", l, 560); put("$\\left\\lfloor \\frac{a}{b} \\right\\rfloor + \\left\\langle u, v \\right\\rangle - \\binom{n}{k}$", l, 660); shot("38_gallery_latex");
    wipe(); put("and looks like \\text{ and }", l, 200); put("a and b or c", l, 300); put("dist(a, b) looks like \\left| a - b \\right|", l, 400); put("dist(x + 1, y - 2) * 3", l, 480); shot("39_and");
    gather_mine(); ok(nmine == 0 && nMyLooks == 2, "notations are not rules"); wipe(); draw(); box_for(keep(sym("x"))); ok(nMyLooks == 0, "a notation goes with its line");

    /* a gallery, to look at */
    wipe(); zoom = 0.8; panY = 90; panX = LEFT / 0.8 + 30;
    put("integral(x^2, x, 0, 3)", LEFT + 30, 130); put("sum(k^2, k, 1, 5)", LEFT + 220, 130); put("sqrt((x + 1)/2) + abs(x/y)", LEFT + 420, 130); put("{1, 2} union {3, 4} = {}", LEFT + 700, 130);
    put("turn(t) * [x; y]", LEFT + 30, 260); put("det([1 2; 3 4])", LEFT + 200, 260); put("transpose([1 2 3; 4 5 6]) * inverse([a b; c d])", LEFT + 330, 260); put("x in {1, 2} and not (x = 3) implies true", LEFT + 620, 240);
    put("(f . g)(x) -> f(g(x))", LEFT + 30, 370); put("derivative(sin(x)/x, x)", LEFT + 330, 370); put("((x^2 + 1)/(x - 1))^2", LEFT + 500, 370); put("x -> y -> x*y", LEFT + 680, 370);
    put("plot(x -> x^2 - 2)", LEFT + 30, 580); put("plot(x -> sin(x))", LEFT + 260, 580); put("turn(pi/4) * shape((0,0),(3,0),(3,1))", LEFT + 480, 580); shot("15_gallery"); finish(); shot("16_gallery_done");

    /* the net */
    wipe(); press(H_VIEW, 1); shot("17_net"); info = find_concept("rotation"); shot("18_net_one"); press(H_CHIP, find_concept("matrix")); ok(info == find_concept("matrix"), "chip"); press(H_SPAWN, info); ok(view == 0 && nitem == 1, "put on canvas"); shot("19_matrix");
    wipe(); type("deriv"); key(VK_RETURN); is(0, "derivative(x^3 + 2 * x, x)");
    wipe(); press(H_FIND, 0); type("euclid"); shot("20_find"); key(VK_RETURN); is(0, "gcd(48, 36)");
    wipe(); click(l, 300); type("[1 2; 3]"); key(VK_RETURN); ok(nitem == 0 && message[0] && ed.mode == T_NEW, "bad matrix is refused"); shot("21_error"); key(VK_ESCAPE);
    wipe(); put("12345^9", l, 300); { DWORD t = GetTickCount(); progress(); printf("too long: %lu ms  \"%s\"\n", GetTickCount() - t, message); } is(0, "12345^9"); ok(message[0], "said so"); ok(!can_move(), "and stops");
    wipe(); put("f(x) -> f(f(x))", l, 300); put("f(1)", l, 400); for (i = 0; i < 12; i++) progress(); ok(nitem == 2, "runaway rule");
    wipe(); put("grow(x) -> pair(grow(x), grow(x))", l, 300); put("grow(1)", l, 400); { DWORD t = GetTickCount(); for (i = 0; i < 40; i++) progress(); draw(); printf("runaway: %lu ms \"%s\"\n", GetTickCount() - t, message); }

    /* save, open, text goes in and out unchanged */
    wipe();
    for (i = 0; i < nconcepts; i++) if (concepts[i].trial[0]) {
        Reader r; Term *t = read_line(&r, concepts[i].trial), *u; t1 = text_of(t); u = read_line(&r, t1); t2 = u ? text_of(u) : strdup("?");
        ok(u && same(t, u), t1); free(t1); free(t2);
    }
    for (i = 0; i < nrules; i++) { Reader r; Term *u; t1 = text_of(rules[i]->src); u = read_term(&r, t1, 1); ok((u && same(rules[i]->src, u)) || !strcmp(t1, "-u -> -u") || !strcmp(t1, "u - w looks like $u - w$") || !strcmp(t1, "u + -w / v looks like $u - \\frac{w}{v}$") || !strcmp(t1, "-w looks like $-w$"), t1); free(t1);   /* (-1)u is written -u */ }
    put("[1 2; 3 4]", l, 250); put("a_1 + 3", l, 400); put("double([a_ij]) -> [2 * a_ij]", l, 500); { char f[400]; snprintf(f, sizeof f, "%s/t.mathnet", pics ? pics : "."); ok(save_to(f), "save"); wipe(); ok(load_from(f), "open"); remove(f); } is(0, "[1, 2; 3, 4]"); is(1, "a_1 + 3"); is(2, "double([a_ij]) -> [2 * a_ij]");
    { char many[] = "1 + 1\r\n[1 2]\r\nnot good (\r\nx -> y\r\n"; wipe(); load_text(many, 0, 0, 0); ok(nitem == 3 && message[0], "many lines"); }

    /* a rule on the canvas can join the net (a copy of it, here) */
    {
        char *net = read_file("mathnet.txt");
        FILE *f;
        snprintf(netPath, sizeof netPath, "%s.net", argv[0]);
        f = fopen(netPath, "wb"); fputs(net, f); fclose(f); free(net);
        i = nconcepts;
        wipe(); put("trace([a b; c d]) -> a + d", l, 250); press(H_KEEP, 0); type("trace"); key(VK_RETURN);
        ok(nconcepts == i + 1 && find_concept("trace") == i && nitem == 0, "rule joined the net"); shot("22_own_idea");
        put("trace([5 6; 7 8])", l, 300); finish(); is(0, "13");
    }

    /* everything is drawn by a line of LaTeX, and any of them can be changed */
    wipe();
    shows("i^2", "i^2"); shows("(1, 2, 3)", "(1,2,3)"); shows("f(1, 2)", "f(1,2)"); shows("{1, 2} union {}", "{1,2}<222A><2205>"); shows("[1 2; 3 4]", "[1234]"); shows("5 &", "5&");
    shows("x -> x + 1", "x<21A6>x+1"); shows("a - b", "a<2212>b"); shows("-(a + b)", "<2212>(a+b)"); shows("2 * 3 * x", "2<D7>3x"); shows("(a + b) * c", "(a+b)c"); shows("a * (b * c)", "a(bc)"); shows("(a^b)^c", "(a^b)^c");
    shows("a - (b - c)", "a<2212>(b<2212>c)"); shows("(a or b) and c", "(a<2228>b)<2227>c"); shows("a + (-3) / x", "a<2212>3x/"); shows("theta + x12 + x_1", "<3B8>+x_12+x_1"); shows("sqrt(x) * abs(-2)", "Vx|<2212>2|"); shows("?", "#");
    shows("(a / b)^2", "(ab/)^2"); shows("(-2)^2", "(<2212>2)^2"); shows("derivative(x + 1, x)", "ddx/(x+1)"); shows("det([1 2; 3 4])", "|1234|"); shows("(x -> x)(5)", "(x<21A6>x)(5)"); shows("double([a_ij]) -> [2 * a_ij]", "double([a_i_j])<2192>[2a_i_j]");
    shows("plot(x -> x^2)", "PLANE"); shows("f(3) -> 1 when a < b", "f(3)<2192>1whena<b"); shows("a^b looks like a^{b}", "a^blooks likea^b");
    put("a^b looks like a \\uparrow b", l, 150); shows("i^2", "i<2191>2"); shows("(i^2)^3", "(i<2191>2)<2191>3"); wipe(); shows("i^2", "i^2");
    put("(a ..i) looks like \\left\\langle a_i \\mid \\dots \\right\\rangle", l, 150); shows("(1, 2, 3)", "<1|2|3>"); wipe();
    put("[a_ij] looks like \\begin{pmatrix} a_{ij} & \\dots \\\\ \\dots \\end{pmatrix}", l, 150); shows("[1 2; 3 4]", "(1234)"); wipe();
    put("+ looks like \\oplus", l, 150); shows("1 + 2 + 3", "1<2295>2<2295>3"); wipe();
    put("f(a ..i) looks like \\max\\{ a_i, \\dots \\}", l, 150); shows("f(1, 2)", "max{1,2}"); wipe();
    {   /* without a single one of them it is ugly, but it works */
        int had = nNetLooks, first = nFirstLooks;
        nNetLooks = nFirstLooks = 0; lookStamp++;
        shows("i^2 + (1, [2 3; 4 5])", "+(^i2)tuple1matrixrow23row45"); shows("? -> {1}", "rule?set1");
        for (i = 0; i < nrules; i++) typeset(rules[i]->src, 1, 0);
        nNetLooks = had; nFirstLooks = first; lookStamp++;
        clear_arena(&work);
    }
    /* poke at it at random */
    {
        static const char *w[] = { "1 + 2", "[1 2; 3 4]", "x^2 + x", "square", "(1, 2)", "a -> b", "x -> x + 1", "{1, 2}", "matrix", "3/4", "sin(x)", "+ 1", "* 2", "= 3", "((", "", "[1 2; 3", "plot(x -> 1/x)", "f(a) -> a a", "a_ij -> 1",
            "and", "5&", "5& -> 6", "truth(a) -> [true a false]", "truth(and)", "?", "choose(?, 2)", "f(x) looks like \\sqrt{x^?}", "a + b looks like a \\oplus b", "$\\frac{?}{x}$", "\\left| x", "2 + 2 -> 5", "f(3)", "+", "x & ?", "and looks like \\&",
            "a^b looks like a^{b}", "a + b looks like \\frac{a}{b", "(a ..i) looks like a_i & \\dots", "[a_ij] looks like \\begin{cases} a_{ij} \\\\ \\dots", "a looks like a", "infix(a, s, b) looks like s_{a}^{b}", "f(a ..i) looks like a_i a_i, \\dots", "(1, 2, 3)", "f(1, [2 3], x)", "* looks like \\cdot" };
        wipe();
        for (i = 0; i < 6000; i++) {
            DWORD t0 = GetTickCount();
            static int slow;
            x = rand() % (W + 40) - 20; y = rand() % (H + 40) - 20; a = rand() % W; b = rand() % H;
            switch (rand() % 16) {
            case 0: case 1: if (nitem < 12) { click(x, y); type(w[rand() % 46]); key(VK_RETURN); } break;
            case 2: case 3: { draw(); int h = hot_at(x, y); if (h >= 0 && (hot[h].what == H_RULES || hot[h].what == H_OPEN || hot[h].what == H_SAVE)) break; click(x, y); break; }
            case 4: case 5: draw(); { int h = hot_at(x, y); if (h >= 0) break; } drag_to(x, y, a, b, rand() % 4 ? 0 : MK_CONTROL); break;
            case 6: key(VK_RETURN); break;
            case 7: undo(); break;
            case 8: redo(); break;
            case 9: { static const int k[] = { VK_UP, VK_LEFT, VK_RIGHT, VK_TAB, VK_BACK, VK_DELETE, VK_ESCAPE, VK_DOWN, VK_HOME, VK_END }; key(k[rand() % 10]); break; }
            case 10: type(w[rand() % 46]); break;
            case 11: wheel(x, y, rand() % 2 ? 120 : -120); break;
            case 12: if (sel >= 0) { draw(); if (ndeed) act(H_DEED, rand() % ndeed); } break;
            case 13: if (ed.mode != T_NAME && sel >= 0 && nitem && matrix_at()) resize_matrix(rand() % 3 - 1, rand() % 3 - 1); break;
            case 14: if (nitem && joinA < 0 && sel < nitem && nitem > 1) { joinA = 0; joinB = 1; act(H_JOIN, rand() % NJOINS); } break;
            case 15: SendMessageW(win, WM_LBUTTONDBLCLK, 0, MAKELPARAM(x, y)); SendMessageW(win, WM_LBUTTONUP, 0, 0); break;
            }
            if (GetTickCount() - t0 > 700 && slow++ < 4) { int k; printf("slow %lu ms:", GetTickCount() - t0); for (k = 0; k < nitem; k++) { char *q = text_of(item[k].k->t); printf(" | %.70s", q); free(q); } puts(""); }
            if (ed.mode == T_NAME) stop_typing();
            if (nitem > 14) while (nitem > 6) remove_item(nitem - 1);
            if (sel >= nitem) { ok(0, "selection exists"); break; }
            if (part && sel < 0) { ok(0, "a part without an object"); break; }
            if (part && !holds_part(item[sel].k->t, part)) { ok(0, "part belongs to the object"); break; }
            if (i % 10 == 0) draw();
        }
        ok(i == 6000, "random poking");
    }
    {
        PROCESS_MEMORY_COUNTERS m;
        GetProcessMemoryInfo(GetCurrentProcess(), &m, sizeof m);
        printf("most memory %lu MB, %lu drawing handles\n", (unsigned long)(m.PeakPagefileUsage >> 20), GetGuiResources(GetCurrentProcess(), GR_GDIOBJECTS));
    }
    snprintf(s, sizeof s, "%d checks, %d bad", checks, bads);
    puts(s);
    return bads != 0;
}
