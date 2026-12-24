import Std

/-! An unresolved weak declaration is not enough to justify writing
zero for a name the linker itself can supply. The static reference
rejects these live lookups until it implements their definitions. -/
namespace LinkReserved

def ascii (s : String) := s.toList.map Char.toNat

def names := [
  "__ehdr_start", "__dso_handle", "__executable_start", "__bss_start",
  "_edata", "edata", "etext", "_etext", "__etext", "_end", "end",
  "_GLOBAL_OFFSET_TABLE_", "_TLS_MODULE_BASE_", "__global_pointer$",
  "_SDA_BASE_", "_SDA2_BASE_", ".TOC.", "_DYNAMIC",
  "__rela_iplt_start", "__rela_iplt_end", "__rel_iplt_start", "__rel_iplt_end",
  "__init_array_start", "__init_array_end", "__fini_array_start", "__fini_array_end",
  "__preinit_array_start", "__preinit_array_end", "__exidx_start", "__exidx_end"
].map ascii

/-- Bounds of sections in GNU ld's scripts. Which of them a link has depends on
the machine: x86-64 has only the first. -/
def bounds := [
  "__tdata_start", "__data_start", "__DATA_BEGIN__", "__SDATA_BEGIN__", "__bss_start__",
  "__bss_end__", "_bss_end__", "__end__", "__BSS_END__",
  "__sbss_start", "___sbss_start", "__sbss_end", "___sbss_end"
].map ascii

/-- Names with a section name in them. GNU ld defines .startof. and .sizeof. too. -/
def special (xs : List Nat) :=
  xs == ascii "__GNU_EH_FRAME_HDR" ||
  (ascii "__start_").isPrefixOf xs || (ascii "__stop_").isPrefixOf xs ||
  (ascii ".startof.").isPrefixOf xs || (ascii ".sizeof.").isPrefixOf xs

def ordinary (xs : List Nat) := !(names.contains xs || bounds.contains xs || special xs)

def iplt (n : List Nat) :=
  n == ascii "__rela_iplt_start" || n == ascii "__rela_iplt_end"

end LinkReserved
