/* Tentative definitions of which only one file's is hidden. The larger one says whether the name is visible. */
#define HIDDEN __attribute__((visibility("hidden")))
HIDDEN int hidden_larger_first[2];
HIDDEN int hidden_smaller_first[1];
int hidden_larger_last[1];
int hidden_smaller_last[2];
