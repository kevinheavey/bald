/* Shared entry point for the freestanding C harnesses. Each target
 * supplies its word type, system calls, TLS setup and IPLT relocation. */
static void out(word value, int code) {
  char buf[24] = "V ";
  u64 v = value;
  for (int i = 0; i < 16; i++) buf[2 + i] = "0123456789abcdef"[(v >> (60 - 4 * i)) & 15];
  buf[18] = '\n';
  sys3(WRITE_NR, 1, (long)buf, 19);
  sys3(EXIT_NR, code, 0, 0);
}

void cmain(word *sp) {
  /* Skip argv and envp, then read AT_PHDR, AT_PHNUM and AT_BASE. */
  long argc = (long)sp[0];
  word *p = sp + 1 + argc + 1;
  while (*p) p++;
  p++;
  word phdr = 0, phnum = 0, base = 0;
  for (; p[0]; p += 2) {
    if (p[0] == 3) phdr = p[1];
    if (p[0] == 5) phnum = p[1];
    if (p[0] == 7) base = p[1];
  }
#ifdef STATIC_START
  if (!base) {
    setup_static_tls(phdr, phnum);
    apply_irelative();
  }
#else
  (void)phdr, (void)phnum, (void)base;
#endif
  out(observe(), 0);
}
