void *dlsym(void *, const char *);
#define RTLD_DEFAULT ((void *)-2)
#include <stdio.h>
#define HIDDEN __attribute__((visibility("hidden")))
int hidden_larger_first[1];
int hidden_smaller_first[2];
int hidden_equal_first[1];
HIDDEN int hidden_larger_last[2];
HIDDEN int hidden_smaller_last[1];
HIDDEN int hidden_equal_last[1];
#define SEEN(name) (dlsym(RTLD_DEFAULT, #name) != 0)
int main(void) {
    printf("%d %d %d %d %d %d\n", SEEN(hidden_larger_first), SEEN(hidden_smaller_first), SEEN(hidden_equal_first),
           SEEN(hidden_larger_last), SEEN(hidden_smaller_last), SEEN(hidden_equal_last));
    return hidden_larger_first[0] + hidden_smaller_first[0] + hidden_equal_first[0] + hidden_larger_last[0] + hidden_smaller_last[0] + hidden_equal_last[0];
}
