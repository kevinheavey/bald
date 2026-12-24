import ArgsMacho

/-! How many operands each Mach-O option has that Bald reads and ignores. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho
set_option linter.unusedSimpArgs false

abbrev Table := List (Str × Std.Usize)

def find (word : Str) : Table → Option Std.Usize
  | [] => none
  | (key,count) :: rest => if word = key then some count else find word rest

/-- Options of ld64 without an effect here. -/
def unused : Table :=
  [(toStr "-single_module",0#usize),(toStr "-prebind",0#usize),(toStr "-noprebind",0#usize),
   (toStr "-prebind_allow_overlap",0#usize),(toStr "-prebind_all_twolevel_modules",0#usize),
   (toStr "-noprebind_all_twolevel_modules",0#usize),(toStr "-nofixprebinding",0#usize),
   (toStr "-seglinkedit",0#usize),(toStr "-noseglinkedit",0#usize),(toStr "-sectorder_detail",0#usize),
   (toStr "-run_init_lazily",0#usize),(toStr "-nomultidefs",0#usize),(toStr "-twolevel_namespace_hints",0#usize),
   (toStr "-whatsloaded",0#usize),(toStr "-no_compact_linkedit",0#usize),(toStr "-allow_heap_execute",0#usize),
   (toStr "-no_zero_fill_sections",0#usize),(toStr "-warn_stabs",0#usize),(toStr "-warn_commons",0#usize),
   (toStr "-no_order_inits",0#usize),(toStr "-no_order_data",0#usize),(toStr "-dylinker",0#usize),
   (toStr "-bitcode_hide_symbols",0#usize),(toStr "-bitcode_verify",0#usize),(toStr "-bitcode_symbol_map",1#usize),
   (toStr "-bitcode_process_mode",1#usize),(toStr "-segs_read_only_addr",1#usize),
   (toStr "-segs_read_write_addr",1#usize),(toStr "-seg_addr_table_filename",1#usize),(toStr "-random_uuid",0#usize),
   (toStr "-bitcode_bundle",0#usize),(toStr "-keep_dwarf_unwind",0#usize),(toStr "-no_keep_dwarf_unwind",0#usize),
   (toStr "-warn_compact_unwind",0#usize),(toStr "-no_eh_labels",0#usize),(toStr "-merge_zero_fill_sections",0#usize),
   (toStr "-dirty_data_list",1#usize),(toStr "-order_file_statistics",0#usize),
   (toStr "-exported_symbols_order",1#usize),(toStr "-allow_dead_duplicates",0#usize),
   (toStr "-sectobjectsymbols",2#usize)]

/-- Obsolete options, with the operand counts of LLVM's `lld/MachO/Options.td`. -/
def retired : Table :=
  [(toStr "-preload",0#usize),(toStr "-no_branch_islands",0#usize),(toStr "-allow_stack_execute",0#usize),
   (toStr "-version_details",0#usize),(toStr "-verbose_deduplicate",0#usize),(toStr "-trace_symbol_layout",0#usize),
   (toStr "-text_exec",0#usize),(toStr "-warn_weak_exports",0#usize),(toStr "-no_weak_exports",0#usize),
   (toStr "-objc_gc_compaction",0#usize),(toStr "-objc_gc",0#usize),(toStr "-objc_gc_only",0#usize),
   (toStr "-root_safe",0#usize),(toStr "-setuid_safe",0#usize),
   (toStr "-force_flat_namespace",0#usize),(toStr "-force_cpusubtype_ALL",0#usize),
   (toStr "-no_arch_warnings",0#usize),(toStr "-keep_relocs",0#usize),(toStr "-read_only_stubs",0#usize),
   (toStr "-page_align_data_atoms",0#usize),(toStr "-Sn",0#usize),(toStr "-Si",0#usize),(toStr "-Sp",0#usize),
   (toStr "-private_bundle",0#usize),(toStr "-dependent_dr_info",0#usize),(toStr "-no_dependent_dr_info",0#usize),
   (toStr "-fvmlib",0#usize),(toStr "-slow_stubs",0#usize),(toStr "-add_linker_option",0#usize),
   (toStr "-add_split_seg_info",0#usize),(toStr "-allow_simulator_linking_to_macosx_dylibs",0#usize),
   (toStr "-classic_linker",0#usize),(toStr "-debug_snapshot",0#usize),(toStr "-executable_path",0#usize),
   (toStr "-fixup_chains_section",0#usize),(toStr "-flto-codegen-only",0#usize),
   (toStr "-force_symbol_not_weak",0#usize),(toStr "-force_symbols_coalesce_list",0#usize),
   (toStr "-force_symbol_weak",0#usize),(toStr "-kext",0#usize),(toStr "-kext_objects_dir",0#usize),
   (toStr "-no_kext_objects",0#usize),(toStr "-kexts_use_stubs",0#usize),(toStr "-no_new_main",0#usize),
   (toStr "-pause",0#usize),(toStr "-simulator_support",0#usize),(toStr "-snapshot_dir",0#usize),
   (toStr "-threaded_starts_section",0#usize),(toStr "-verbose_optimization_hints",0#usize),
   (toStr "-new_linker",0#usize),(toStr "-b",0#usize),(toStr "-m",0#usize),(toStr "-M",0#usize),(toStr "-X",0#usize),
   (toStr "-dtrace",1#usize),(toStr "-segment_order",1#usize),(toStr "-segalign",1#usize),
   (toStr "-stack_addr",1#usize),(toStr "-read_only_relocs",1#usize),(toStr "-dot",1#usize),
   (toStr "-interposable_list",1#usize),(toStr "-sect_diff_relocs",1#usize),
   (toStr "-force_symbols_not_weak_list",1#usize),(toStr "-force_symbols_weak_list",1#usize),(toStr "-A",1#usize),
   (toStr "-Y",1#usize),(toStr "-move_to_rw_segment",2#usize),(toStr "-move_to_ro_segment",2#usize),
   (toStr "-section_order",2#usize),(toStr "-segaddr",2#usize),(toStr "-seg_page_size",2#usize)]

/-- Words that a GNU command line reads as its own short options. -/
def gnu : List Str := [toStr "-A",toStr "-b",toStr "-m",toStr "-M",toStr "-Y",toStr "-X"]

/-- The operands that the driver skips after an ignored option. -/
def counted (word : Str) (ld64 : Bool) : Result (Option Std.Usize) := do
  let found ← option_policy.ignored word
  match found with
  | some (count,_) => ok (some count)
  | none => obsolete.ignored word ld64

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem distribute {p : Prop} [Decidable p] {α : Type} (a b : α) : ok (if p then a else b) = (if p then ok a else ok b) := by
  split <;> rfl

theorem bind_ite {p : Prop} [Decidable p] {α β : Type} (x y : Result α) (f : α → Result β) :
    Bind.bind (if p then x else y) f = if p then Bind.bind x f else Bind.bind y f := by
  split <;> rfl

theorem bind_ite' {p : Prop} [Decidable p] {α β : Type} (x y : Result α) (f : α → Result β) :
    Aeneas.Std.bind (if p then x else y) f = if p then Aeneas.Std.bind x f else Aeneas.Std.bind y f := by
  split <;> rfl

theorem retired_exact (word : Str) (ld64 : Bool) :
    obsolete.ignored word ld64 = ok (if ld64 then find word retired else if word ∈ gnu then none else find word retired) := by
  cases ld64
  · by_cases g : word ∈ gnu
    · simp only [gnu,List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [obsolete.ignored,core.str.traits.PartialEqStr.eq,gnu]
    · have g' := g
      simp only [gnu,List.mem_cons,List.not_mem_nil,or_false,not_or] at g'
      simp only [obsolete.ignored,core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,retired,find,distribute,
        Bool.false_eq_true,ite_false,g,g']
  · simp only [obsolete.ignored,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq,retired,find,distribute,ite_true]

/-- Every ignored option owns the operands that LLVM gives it, for any word and either syntax. -/
theorem operands (word : Str) (ld64 : Bool) :
    counted word ld64 =
      ok ((find word unused).or (if !ld64 ∧ word ∈ gnu then none else find word retired)) := by
  have first : (do let found ← option_policy.ignored word; ok (found.map Prod.fst)) = ok (find word unused) := by
    simp only [option_policy.ignored,core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,unused,find,
      distribute,bind_ite,bind_ite',Option.map_some,Option.map_none]
  unfold counted
  cases e : (option_policy.ignored word).match with
  | ok found =>
    rw [Result.match.isOk.mp e] at first ⊢
    have first : found.map Prod.fst = find word unused := by simpa using first
    rw [← first]
    cases found with
    | none => cases ld64 <;> simp [retired_exact]
    | some pair => simp
  | vis _ _ => rw [Result.match.isVis.mp e] at first; simp [vis_not_ok] at first
  | div => rw [Result.match.isDiv.mp e] at first; simp [div_not_ok] at first

#print axioms operands
end bald_args_macho
