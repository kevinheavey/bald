import DynNames

/-! The sections that the program headers of a dynamic link name: `configure_dynamic_sections` hands on the section `.interp` for PT_INTERP and the loaded section
`.dynamic` for PT_DYNAMIC. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace DynDriver
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_sections AllPaths
open PayloadSections GotSizes LayoutSeats DynNames
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem branched {T E : Type} {r : core.result.Result T E} {v : T} (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at h
  rw [h]

/-- After an error the function returns it. -/
theorem refused {T E β : Type} {e : core.result.Result Never E} {b : β} {P : core.result.Result T E × β → Prop} (err : ∀ x, P (.Err x,b)) :
    Every (do let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) e; ok (r,b)) P := by
  cases e with
  | Ok x => exact x.casesOn
  | Err x =>
    refine Every.step fun r run => ?_
    obtain ⟨y,_,run⟩ := ParseRun.bind_ok.1 run
    cases ParseRun.same run
    exact Every.value (err y)

theorem called {a b : OutSecs} {n c : Nat} {e r now i : Bool} {l : bald_layout_dyn_plt.PltLayout} {z : Prop} [Decidable z] (names : Names a)
    (h : if z then l.relocations = none ∧ l.sections = none ∧ b = a else PltSizes.PltTables a b n c e r now i l) (small : ∀ (n c e r now i), (calls n c e r now i).length ≤ 4) : ∃ k, Goes a b 4 k := by
  split at h
  · exact ⟨[],h.2.2 ▸ .same names _ _⟩
  · exact ⟨_,((plt h).goes names).wide (by simpa using small _ _ _ _ _ _) fun _ h => h⟩

theorem few_symbols (n s h l w) : (DynTables.symbols n s h l w).length ≤ 4 := by
  unfold DynTables.symbols; cases DynTables.sysv h <;> cases DynTables.gnu h <;> simp
theorem few_versions (n d k l) : (DynTables.versions n d k l).length ≤ 3 := by
  unfold DynTables.versions; by_cases x : d = [] <;> by_cases y : k = [] <;> simp [x,y]
theorem few_calls (c r e t n i) : (calls c r e t n i).length ≤ 4 := by
  unfold calls; cases e <;> cases i <;> cases t <;> simp

/-- Counts that a link stays far below. -/
structure Small (metadata : bald_layout_types.DynamicMetadata) : Prop where
  symbols : ∀ n, bald_layout_types.DynamicMetadata.dynsym_len metadata = ok n → n.val < 2^40
  definitions : (metadata.verdefs.val.map DynTables.definition).sum < 2^64
  needs : (metadata.verneeds.val.map DynTables.need).sum < 2^64
  calls : metadata.plt_syms.val.length < 2^32

/-- An x86-64 link that appends no descriptions of a linker script. -/
structure Usual (metadata : bald_layout_types.DynamicMetadata) (a : OutSecs) (got : bald_got_types.GotTable) (iplt : bald_iplt_table.IpltTable)
    (plan : DynamicSectionPlan) (opts : bald_layout_dyn_options.DynamicOutputOptions) : Prop where
  mode : a.append_descriptions = false
  names : Names a
  room : a.secs.val.length + 32 < 2^32
  x86 : opts.arch = .X86_64
  small : ∀ needed m, with_load_bias metadata needed = ok (.Ok m) → Small m
  indirect : iplt.keys.val.length < 2^32
  descriptors : ∀ n, bald_tlsdesc.count got opts.arch opts.policy.lld_exports opts.shared = ok n → n.val < 2^32

/-- The section for PT_INTERP: the generated one, or that of the inputs. -/
theorem header {a : OutSecs} (names : Names a) (generated_ : Option OutputSectionId) (named : ∀ k, generated_ = some k → Named a k (text ".interp")) (inputs : Bool) :
    Every (interpreter_header a generated_ inputs) fun o => ∀ k, o = some k → Named a k (text ".interp") := by
  unfold interpreter_header
  refine Every.either (fun _ => Every.value named) fun _ => Every.either (fun _ => ?_) fun _ => Every.value named
  simp only [bytes_,bind_ok]
  refine Every.step fun o found => fun r run k e => ?_
  subst e
  rw [DynTables.looked] at found
  cases ParseRun.same found
  have run : core.option.Option.copied _ (bound a (Array.to_slice (Array.make 7#usize [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8]))) = ok (some k) := run
  cases b : bound a (Array.to_slice (Array.make 7#usize [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8])) with
  | none => rw [b] at run; simp [core.option.Option.copied] at run
  | some i =>
    rw [b] at run
    obtain rfl : i = k := by simpa [core.option.Option.copied] using run
    obtain ⟨t,f,e⟩ := names _ _ b
    exact ⟨t,f,by rw [e]; rfl⟩

/-- **What the headers PT_INTERP and PT_DYNAMIC lead to**, whenever `configure_dynamic_sections` succeeds: if it names a section for PT_INTERP, that is called `.interp`,
and the dynamic section is loaded and called `.dynamic`. -/
theorem named {metadata : bald_layout_types.DynamicMetadata} {a : OutSecs} {resolution : bald_resolve_types.Resolution} {got : bald_got_types.GotTable} {iplt : bald_iplt_table.IpltTable}
    {plan : DynamicSectionPlan} {opts : bald_layout_dyn_options.DynamicOutputOptions} (U : Usual metadata a got iplt plan opts) :
    Every (configure_dynamic_sections metadata a resolution got iplt plan opts) fun out => ∀ info n, out.1 = .Ok (info,n) →
      (∀ k, info.layout.interp_phdr = some k → Named out.2.1 k (text ".interp")) ∧
      ∃ t, out.2.1.secs.val[info.layout.dynamic_sec.val]? = some t ∧ t.name.val = text ".dynamic" ∧ t.flags.val.testBit 1 := by
  obtain ⟨mode,names,room,x86,small,indirect,tls⟩ := U
  unfold configure_dynamic_sections
  have ar : bald_elf_types.Arch.is_arm .X86_64 = ok false := rfl
  have aa : bald_elf_types.Arch.is_aarch64 .X86_64 = ok false := by simp [bald_elf_types.Arch.is_aarch64]
  have pp : bald_elf_types.Arch.is_ppc64 .X86_64 = ok false := by simp [bald_elf_types.Arch.is_ppc64]
  simp only [uncurry,x86,ar,aa,pp,bind_ok,Bool.false_eq_true,ite_false]
  refine Every.step fun r1 bias => Every.step fun cf1 branch1 => ?_
  cases cf1 with
  | Break e => exact refused fun x info n h => by cases h
  | Continue m =>
  dsimp only
  refine Every.step fun n1 len => Every.step fun nsym nsym_ => Every.step fun wanted _ => Every.step fun r2 _ => Every.step fun cf2 _ => ?_
  cases cf2 with
  | Break e => exact refused fun x info n h => by cases h
  | Continue _ =>
  dsimp only
  refine Every.step fun _ _ => Every.step fun ⟨interp,o1⟩ first => ?_
  obtain ⟨g1,interp_⟩ := interpreter_id mode names (by omega) _ _ _ first
  have M := small _ m (by rw [bias,branched branch1])
  have nsym_ : nsym.val < 2^40 := by
    rw [← ParseRun.same nsym_]
    exact Nat.lt_of_le_of_lt (by rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _) (M.symbols _ len)
  change Goes a o1 _ _ at g1
  have mode1 := g1.mode.trans mode
  have s1 : o1.secs.val.length ≤ a.secs.val.length + 1 := g1.grows
  refine through (DynTables.symbol_tables mode1 g1.names (by omega) m nsym nsym_ _ rfl) fun ⟨symbols_,o2⟩ ⟨_,_,h2⟩ => ?_
  have g2 := (h2.goes g1.names).wide (few_symbols _ _ _ _ _) (fun _ h => h)
  change Goes o1 o2 _ _ at g2
  have mode2 := g2.mode.trans mode1
  have s2 : o2.secs.val.length ≤ o1.secs.val.length + 4 := g2.grows
  refine through (DynTables.version_tables mode2 g2.names (by omega) m nsym nsym_ _ M.definitions M.needs) fun ⟨versions_,o3⟩ h3 => ?_
  have g3 := (h3.goes g2.names).wide (few_versions _ _ _ _) (fun _ h => h)
  change Goes o2 o3 _ _ at g3
  have mode3 := g3.mode.trans mode2
  have s3 : o3.secs.val.length ≤ o2.secs.val.length + 3 := g3.grows
  repeat (fail_if_success refine Every.step (m := bald_tlsdesc.count _ _ _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine Every.step fun lazy_ count_ => ?_
  have count_ := tls _ (by rw [x86]; exact count_)
  repeat (fail_if_success refine Every.step (m := configure_dynamic_relocations _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine through (DynNames.relocations mode3 g3.names (by omega) _) fun ⟨relocations_,o4⟩ g4 => ?_
  change Goes o3 o4 _ _ at g4
  have mode4 := g4.mode.trans mode3
  have s4 : o4.secs.val.length ≤ o3.secs.val.length + 2 := g4.grows
  repeat (fail_if_success refine Every.step (m := bald_layout_dyn_plt.configure_plt_relocations _ _ _ _ _ _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine through (PltSizes.plt_sections mode4 g4.names (by omega) m iplt _ _ _ M.calls indirect count_ rfl) fun ⟨plt_,o6⟩ h6 => ?_
  have g6 := called g4.names h6 few_calls
  obtain ⟨l6,g6⟩ := g6
  have mode6 := g6.mode.trans mode4
  have s6 : o6.secs.val.length ≤ o4.secs.val.length + 4 := g6.grows
  refine Every.step fun r3 _ => Every.step fun cf3 _ => ?_
  cases cf3 with
  | Break e => exact refused fun x info n h => by cases h
  | Continue binding =>
  refine through (descriptors g6.names _ _ _) fun ⟨tls_,got1,o7⟩ g7 => ?_
  change Goes o6 o7 _ _ at g7
  have mode7 := g7.mode.trans mode6
  have s7 : o7.secs.val.length ≤ o6.secs.val.length + 0 := g7.grows
  refine through (P := fun p => ∃ l, Goes o7 p.1 1 l) ?_ fun ⟨o8,got2,relocations2⟩ ⟨l8,g8⟩ => ?_
  · refine Every.either (fun _ => ?_) fun _ => Every.value ⟨[],.same g7.names _ _⟩
    refine through (P := fun p => ∃ l, Goes o7 p.1 1 l) ?_ fun ⟨o,rs⟩ h => Every.value h
    refine Every.either (fun _ => Every.value ⟨[],.same g7.names _ _⟩) fun _ => ?_
    exact through (DynNames.relative mode7 g7.names (by omega) _) fun ⟨_,o⟩ h => Every.value ⟨_,h⟩
  change Goes o7 o8 _ _ at g8
  have mode8 := g8.mode.trans mode7
  have s8 : o8.secs.val.length ≤ o7.secs.val.length + 1 := g8.grows
  refine through (P := fun p => p.1 = .X86_64) ?_ fun ⟨arch,alone⟩ same => ?_
  · exact Every.either (fun _ => Every.either (fun _ => Every.either (fun _ => Every.value rfl) fun _ => Every.value rfl) fun _ => Every.value rfl) fun _ => Every.value rfl
  obtain rfl : arch = .X86_64 := same
  refine Every.step fun _ _ => ?_
  refine through (P := fun p => ∃ l, Goes o8 p.1 1 l) ?_ fun ⟨o9,reserved_⟩ ⟨l9,g9⟩ => ?_
  · refine Every.either (fun _ => ?_) fun _ => Every.value ⟨[],.same g8.names _ _⟩
    exact through (DynNames.reserved mode8 g8.names (by omega) _ _ _)
      fun ⟨_,o⟩ h => Every.value ⟨_,h⟩
  change Goes o8 o9 _ _ at g9
  have mode9 := g9.mode.trans mode8
  have s9 : o9.secs.val.length ≤ o8.secs.val.length + 1 := g9.grows
  repeat (fail_if_success refine Every.step (m := bald_elf_types.Arch.variant_cc _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine Every.step fun convention none_ => ?_
  have none_ : convention = none := by
    have : bald_elf_types.Arch.variant_cc .X86_64 = ok none := by simp [bald_elf_types.Arch.variant_cc,bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.is_riscv]
    simpa [this] using none_.symm
  subst none_
  refine Every.either (fun h => by simp [core.option.Option.is_some] at h) fun _ => ?_
  repeat (fail_if_success refine Every.step (m := bald_layout_dyn_init.table.configure_dynamic_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  have room9 : o9.secs.val.length < 2^32 := by
    omega
  refine through (DynNames.dynamic_id mode9 g9.names room9 _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun ⟨⟨dynamic_,count__⟩,o10⟩ ⟨g10,loaded_⟩ => ?_
  have kept (k) (e : interp = some k) : Named o10 k (text ".interp") := ((((((((interp_ k e).later g2).later g3).later g4).later g6).later g7).later g8).later g9).later g10
  repeat (fail_if_success refine Every.step (m := interpreter_header _ _ _) fun _ _ => ?_); refine Every.step fun _ _ => ?_
  refine through (header g10.names interp kept _) fun phdr named_ => ?_
  cases plt_.sections with
  | some _ => exact Every.value fun info n h => by cases h; exact ⟨named_,loaded_⟩
  | none =>
    cases reserved_ with
    | some _ => exact Every.value fun info n h => by cases h; exact ⟨named_,loaded_⟩
    | none => exact Every.value fun info n h => by cases h; exact ⟨named_,loaded_⟩

#print axioms header
#print axioms named

end DynDriver
