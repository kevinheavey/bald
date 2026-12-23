#include <stdio.h>
double mix(int, int, int, int, int, int, int, int, double, float), inside(double);
int settled(void);
static double (*const pointer)(int, int, int, int, int, int, int, int, double, float) = mix;
int main(void) {
    printf("%d %d\n", (int)inside(3), settled());
    printf("%d %d\n", (int)mix(1, 0, 0, 0, 0, 0, 0, 1, 4, 0.5f), (int)pointer(0, 1, 0, 0, 0, 0, 0, 0, 1, 1));
    return 0;
}
