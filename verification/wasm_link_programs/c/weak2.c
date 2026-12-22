int replaced(void) { return 20; }
int replaced_data = 300;
int __attribute__((weak)) kept(void) { return 6; }
int call_kept(void) { return kept(); }
