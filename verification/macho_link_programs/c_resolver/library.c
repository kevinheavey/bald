double mix(int, int, int, int, int, int, int, int, double, float);
extern int calls;
double inside(double x) { return mix(1, 2, 3, 4, 5, 6, 7, 8, x, 2); }
int settled(void) {
    int before = calls;
    inside(1);
    return calls == before;
}
