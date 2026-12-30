/* Tentative definitions of which only one file's is hidden. Is the name visible? */
#define HIDDEN __attribute__((visibility("hidden")))
HIDDEN int hidden_larger_first[2];
HIDDEN int hidden_smaller_first[1];
HIDDEN int hidden_equal_first[1];
int hidden_larger_last[1];
int hidden_smaller_last[2];
int hidden_equal_last[1];
