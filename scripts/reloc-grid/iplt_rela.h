/* RELA carries each resolver's address in the addend. The target supplies
 * the IRELATIVE number and type mask (SPARC V9 uses only the low byte). */
struct rela { word off, info; long add; };
extern const struct rela __rela_iplt_start[] __attribute__((weak, visibility("hidden")));
extern const struct rela __rela_iplt_end[] __attribute__((weak, visibility("hidden")));

static void apply_irelative(void) {
  for (const struct rela *r = __rela_iplt_start; r < __rela_iplt_end; r++)
    if ((r->info & TYPE_MASK) == IRELATIVE) *(word *)r->off = ((word(*)(void))r->add)();
}
