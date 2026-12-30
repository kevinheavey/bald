import MachoWordsMeans

/-! Which handler of Bald takes an option: each leaves the options of the others as they are. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

theorem eq_bind {α : Type} (a b : Str) (f : Bool → Result α) : (do let c ← core.str.traits.PartialEqStr.eq a b; f c) = f (decide (a = b)) := by
  simp only [core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok]
theorem branch_ok {α ε β : Type} (x : α) (f : _ → Result β) : (do let c ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α ε); f c) = f (.Continue x) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
theorem branch_err {α ε β : Type} (x : ε) (f : _ → Result β) : (do let c ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err x : core.result.Result α ε); f c) = f (.Break (.Err x)) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]

/-- Run a chain of comparisons of a known word. -/
macro "walk" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [↓eq_bind,↓branch_ok,↓branch_err,LiteralText.toStr_inj,$xs,*])

def sharedNames := ["-o","-e","-u","-S","-x","-demangle","-w","-mllvm","-L","-F"]
def versionNames := ["-current_version","-dylib_current_version","-compatibility_version","-dylib_compatibility_version"]
def switchNames := ["-help","--call-graph-profile-sort","--no-call-graph-profile-sort","-objc_stubs_small","-objc_stubs_fast","-dead_strip","-demangle",
  "-keep_private_externs","-no_deduplicate","--icf=none","-deduplicate","-search_paths_first","-search_dylibs_first","-headerpad_max_install_names",
  "-warn_duplicate_libraries","-no_warn_duplicate_libraries","-warn_unused_dylibs","-no_warn_unused_dylibs","-twolevel_namespace","-flat_namespace",
  "-undefined","--undefined-treatment","-no_fixup_chains","-fixup_chains","-ignore_optimization_hints","-adhoc_codesign","-no_adhoc_codesign",
  "-add_source_version","-no_source_version","-version_load_command","-no_compact_unwind","-application_extension","-no_application_extension",
  "-mark_dead_strippable_dylib","-dead_strip_dylibs","-no_uuid","-no_function_starts"]
def ownNames := ["-dylib","--dylib","-bundle","-execute","-install_name","--install_name","-dylib_install_name","-dylinker_install_name","-arch",
  "-platform_version","-syslibroot","-dynamic","-bind_at_load","-lto_library","-add_ast_path","-alias","-rpath","--rpath","-exported_symbol",
  "-unexported_symbol","-objc_abi_version","-headerpad","-stack_size","-U","-bundle_loader","-client_name","-function_starts","-data_in_code_info",
  "-noall_load","-Z","-export_dynamic","-no_implicit_dylibs","-force_load_swift_libs"]
def minimumNames := ["-macos_version_min","-macosx_version_min","-ios_version_min","-iphoneos_version_min","-tvos_version_min","-watchos_version_min",
  "-bridgeos_version_min","-maccatalyst_version_min","-iosmac_version_min","-uikitformac_version_min","-ios_simulator_version_min",
  "-tvos_simulator_version_min","-watchos_simulator_version_min","-driverkit_version_min"]
def ignoredNames := ["-single_module","-prebind","-noprebind","-prebind_allow_overlap","-prebind_all_twolevel_modules","-noprebind_all_twolevel_modules",
  "-nofixprebinding","-seglinkedit","-noseglinkedit","-sectorder_detail","-run_init_lazily","-nomultidefs","-twolevel_namespace_hints","-whatsloaded",
  "-no_compact_linkedit","-allow_heap_execute","-no_zero_fill_sections","-warn_stabs","-warn_commons","-no_order_inits","-no_order_data","-dylinker",
  "-bitcode_hide_symbols","-bitcode_verify","-bitcode_symbol_map","-bitcode_process_mode","-segs_read_only_addr","-segs_read_write_addr",
  "-seg_addr_table_filename","-random_uuid","-bitcode_bundle","-keep_dwarf_unwind","-no_keep_dwarf_unwind","-warn_compact_unwind","-no_eh_labels",
  "-merge_zero_fill_sections","-dirty_data_list","-order_file_statistics","-exported_symbols_order","-allow_dead_duplicates","-sectobjectsymbols"]
def refusedNames := ["-objc_category_merging","-no_objc_category_merging","-objc_relative_method_lists","-no_objc_relative_method_lists"]
/-- The options that name a file with a list of symbols. -/
def listNames := ["-exported_symbols_list","-unexported_symbols_list","-reexported_symbols_list","-alias_list"]
def libraryNames := ["-framework","-all_load","-ObjC","-force_load"]

variable {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (i : I) (a : Str)

/-- The word is none of these. -/
def Not (a : Str) (names : List String) : Prop := ∀ n ∈ names, ∀ h, ¬ a = toStr n h

theorem shared_skips (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ) (h : Not a sharedNames) :
    shared it a i d s.input s.common s.link s.dynamic s.macho = ok (.Ok false,s.input,s.common,i,s.link,s.dynamic,s.macho) := by
  simp only [sharedNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold shared
  walk [h]

theorem versions_skip (v : bald_args_parse_macho.dylib_versions.DylibVersions) (h : Not a versionNames) :
    bald_args_parse_macho.dylib_versions.DylibVersions.take_option it v a i = ok (false,v,i) := by
  simp only [versionNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_parse_macho.dylib_versions.DylibVersions.take_option bald_args_parse_macho.dylib_versions.Spelling.parse
  cases v <;> walk [h]

theorem switches_skip (m : MachoArgs (σ := σ)) (c : IcfRequest) (p : Option PrintRequest) (h : Not a switchNames) :
    bald_args_macho_switches.take it a i m c p = ok (.Ok false,i,m,c,p) := by
  simp only [switchNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_macho_switches.take
  walk [h]

theorem minimum_skips (h : Not a minimumNames) : bald_args_macho_settings.setting.version_min_platform a = ok none := by
  simp only [minimumNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_macho_settings.setting.version_min_platform
  walk [h]

theorem ignored_skips (h : Not a ignoredNames) : bald_args_macho.option_policy.ignored a = ok none := by
  simp only [ignoredNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_macho.option_policy.ignored
  walk [h]

theorem refused_skips (r : bald_args_macho.option_policy.NegatableRefusals) (b : Bool) (h : Not a refusedNames) :
    bald_args_macho.option_policy.NegatableRefusals.take r a b = ok (false,r) := by
  simp only [refusedNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_macho.option_policy.NegatableRefusals.take
  walk [h]

/-- Only `optimize` is left for a word that no name matches. -/
theorem setting_skips (c : CommonState (σ := σ)) (m : MachoArgs (σ := σ)) (h : Not a (switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames)) :
    bald_args_macho_settings.setting.take it a i c m =
      (do let (b,m) ← bald_args_macho_settings.setting.optimize a c m; ok (.Ok b,i,c,m)) := by
  have part {xs : List String} (sub : ∀ n ∈ xs, n ∈ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames) : Not a xs :=
    fun n k => h n (sub n k)
  have t : Not a switchNames := part (by simp +contextual)
  have b : Not a ownNames := part (by simp +contextual)
  have e : Not a minimumNames := part (by simp +contextual)
  have f : Not a ignoredNames := part (by simp +contextual)
  have g : Not a refusedNames := part (by simp +contextual)
  simp only [ownNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at b
  unfold bald_args_macho_settings.setting.take
  rw [switches_skip it i a m _ _ t]
  walk [b,minimum_skips a e,ignored_skips a f,refused_skips a _ _ g]

/-- The names of `setting::take` and those of `lists::take`. -/
theorem Not.settings {a : Str} (h : Not a (switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames ++ listNames)) :
    Not a (switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames) := fun n k => h n (List.mem_append_left _ k)

theorem lists_skip (c : CommonState (σ := σ)) (m : MachoArgs (σ := σ)) (h : Not a (switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames ++ listNames)) :
    bald_args_macho_settings.lists.take it a i c m = ok (.Ok false,i,c,m) := by
  have h : Not a listNames := fun n k => h n (List.mem_append_right _ k)
  simp only [listNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_macho_settings.lists.take
  walk [h]

theorem library_skips (s : State σ) (h : Not a libraryNames) (n : bald_args_macho_settings.library.Use.parse a = ok none) :
    bald_args_macho_settings.library.take it a i s.input s.macho = ok (.Ok false,s.input,i,s.macho) := by
  simp only [libraryNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at h
  unfold bald_args_macho_settings.library.take
  walk [h,n]

end bald_args_macho_words
