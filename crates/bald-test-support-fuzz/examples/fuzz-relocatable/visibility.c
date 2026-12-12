extern int visibility_hidden __attribute__((visibility("hidden")));
extern int visibility_protected __attribute__((visibility("protected")));
extern int visibility_internal __attribute__((visibility("internal")));
extern int visibility_weak_decl_defined __attribute__((weak, visibility("hidden")));
extern int visibility_weak_hidden __attribute__((weak, visibility("hidden")));
extern int visibility_weak_protected __attribute__((weak, visibility("protected")));
int visibility_probe(void) {
  return visibility_hidden + visibility_protected + visibility_internal
       + visibility_weak_decl_defined + (&visibility_weak_hidden != 0)
       + (&visibility_weak_protected != 0);
}
