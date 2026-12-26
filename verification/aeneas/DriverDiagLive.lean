import DriverDiagnosticRoom

/-! Live GNU diagnostics for ordinary ELF64 code. The extraction starts after
resolution. State the two table consistency requirements separately, so they
can be checked against the input symbols without running diagnosis. -/

open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverDiagLive
open bald_input_types (ObjectFile GlobalId)
open bald_resolve_types (Global Resolution)
open bald_elf_abi (Rela Sym Shdr)
open bald_undefined_collect DriverDiagnosticRoom
variable {σ : Type} [Foreign σ] [Calls σ]

/-- An occurrence in the non-local part of an input symbol table. -/
structure Occurs (res : Resolution (σ := σ)) (inputs : UndefinedDiagnosticInputs (σ := σ))
    (id : GlobalId) (sym : Sym) where
  file : Nat
  obj : ObjectFile (σ := σ)
  atFile : inputs.files.val[file]? = some obj
  index : Std.U32
  atSymbol : obj.symbols.val[index.val]? = some sym
  external : obj.first_global.val ≤ index.val
  row : Slice GlobalId
  atRow : res.file_globals.val[file]? = some row
  maps : row.val[index.val - obj.first_global.val]? = some id

/-- Object-only links without synthetic definitions. A resolved definition
has an input provider. A row lacking a file reference has no ordinary strong
undefined input. These are constraints on the resolver, outside this root. -/
structure Consistent (res : Resolution (σ := σ)) (inputs : UndefinedDiagnosticInputs (σ := σ)) : Prop where
  provider : ∀ (id : GlobalId) g, res.globals.val[(show Std.U32 from id).val]? = some g →
    (g.rank ≠ 0#u8 ∨ g.def ≠ .WeakUndef) →
    ∃ sym, Nonempty (Occurs res inputs id sym) ∧ sym.st_shndx ≠ 0#u16
  binding : ∀ (id : GlobalId) g, res.globals.val[(show Std.U32 from id).val]? = some g →
    g.strong.val < 3 → ∀ sym, Occurs res inputs id sym → sym.st_shndx = 0#u16 →
    sym.st_info ≠ 0x10#u8

/-- An ordinary STB_GLOBAL/STT_NOTYPE use, with no provider for this global
in any mapped input. No candidate or output of the collector is supplied. -/
structure Reference (res : Resolution (σ := σ)) (inputs : UndefinedDiagnosticInputs (σ := σ))
    (id : GlobalId) where
  sym : Sym
  source : Occurs res inputs id sym
  info : sym.st_info = 0x10#u8
  missing : ∀ s, Occurs res inputs id s → s.st_shndx = 0#u16
  inRange : (show Std.U32 from id).val < res.globals.val.length

variable {res : Resolution (σ := σ)} {inputs : UndefinedDiagnosticInputs (σ := σ)} {id : GlobalId}

omit [Calls σ] in
theorem flagged (tables : Consistent res inputs) (ref : Reference res inputs id) :
    ∃ g, res.globals.val[(show Std.U32 from id).val]? = some g ∧
      g.rank = 0#u8 ∧ g.def = .WeakUndef ∧ 3 ≤ g.strong.val := by
  let g := res.globals.val[(show Std.U32 from id).val]'ref.inRange
  have atGlobal : res.globals.val[(show Std.U32 from id).val]? = some g :=
    List.getElem?_eq_some_iff.mpr ⟨ref.inRange,rfl⟩
  have undef : ¬ (g.rank ≠ 0#u8 ∨ g.def ≠ .WeakUndef) := by
    intro resolved
    obtain ⟨s,⟨occ⟩,defined⟩ := tables.provider id g atGlobal resolved
    exact defined (ref.missing s occ)
  simp only [not_or,ne_eq,not_not] at undef
  exact ⟨g,atGlobal,undef.1,undef.2,Nat.le_of_not_gt fun weak =>
    tables.binding id g atGlobal weak ref.sym ref.source (ref.missing _ ref.source) ref.info⟩

private theorem nonzero {x : Std.U32} (file : 3 ≤ x.val) : x ≠ 0#u32 := by
  intro zero
  rw [zero] at file
  exact absurd file (by decide)

private theorem peel {α β : Type} {m : Result α} {k : α → Result β} {y}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m <;> simp_all

omit [Calls σ] in
private theorem fileOrigin {g : Global (σ := σ)} {o} (file : 3 ≤ g.strong.val)
    (run : Global.strong_ref g = ok o) : ∃ f, o = some (.File f) := by
  unfold Global.strong_ref at run
  split at run
  · rename_i h
    exact absurd h (nonzero file)
  · rename_i h
    rw [h] at file
    exact absurd file (by decide)
  · rename_i h
    rw [h] at file
    exact absurd file (by decide)
  · obtain ⟨_,_,run⟩ := peel run
    obtain ⟨f,_,run⟩ := peel run
    exact ⟨f,by simpa using run.symm⟩

private theorem filePicked {globals : List (Global (σ := σ))} {rules : candidates.CandidateRules}
    {indices cs} (picked : candidates.Picked globals rules indices cs)
    (gnu : rules.ld_lld = false) {g} (visit : (show Std.U32 from id).val ∈ indices)
    (here : globals[(show Std.U32 from id).val]? = some g)
    (rank : g.rank = 0#u8) (undef : g.def = .WeakUndef) (file : 3 ≤ g.strong.val) :
    ∃ f, (id,some (.File f),g.visibility) ∈ cs := by
  induction picked with
  | nil => cases visit
  | skip atIndex needs _ ih =>
    rcases List.mem_cons.mp visit with eq | later
    · rw [← eq,here] at atIndex
      cases atIndex
      cases candidates.needed needs rank undef (nonzero file) (fun _ => gnu)
    · exact ih later
  | @pick i is cs g' c o atIndex _ read number _ ih =>
    rcases List.mem_cons.mp visit with eq | later
    · rw [← eq,here] at atIndex
      cases atIndex
      have same : c = id := UScalar.eq_of_val_eq (number.trans eq.symm)
      obtain ⟨f,rfl⟩ := fileOrigin file read
      subst c
      exact ⟨f,List.mem_cons_self⟩
    · obtain ⟨f,mem⟩ := ih later
      exact ⟨f,List.mem_cons_of_mem _ mem⟩

/-- Membership in the actual vector returned by the two candidate loops. -/
theorem active (tables : Consistent res inputs) (ref : Reference res inputs id)
    (few : res.globals.val.length < 2^32) (check : checkedPrefix res = true)
    {rules : candidates.CandidateRules} (gnu : rules.ld_lld = false)
    (final : rules.relocatable = false) {out}
    (run : candidates.undefined_candidates res.globals.deref (res.undefined.deref,res.undefined_tail)
      res.start_stop_defined.deref rules = ok out) :
    ∃ f visibility, (id,some (.File f),visibility) ∈ out.val := by
  obtain ⟨g,here,rank,undef,strong⟩ := flagged tables ref
  have picked := candidates.candidates_exact (by simpa [alloc.vec.Vec.deref] using few) final run
  have visit : (show Std.U32 from id).val ∈ res.undefined.deref.val.map
      (fun c => (show Std.U32 from c).val) ++ List.range' res.undefined_tail.val
      (res.globals.deref.val.length - res.undefined_tail.val) := by
    apply List.mem_append.mpr
    rcases listed check here rank with mem | past
    · exact .inl (List.mem_map.mpr ⟨id,by simpa [alloc.vec.Vec.deref] using mem,rfl⟩)
    · have lt : (show Std.U32 from id).val < res.globals.deref.val.length := by
        simpa [alloc.vec.Vec.deref] using ref.inRange
      exact .inr (List.mem_range'_1.mpr ⟨past,by rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_le_of_lt past lt))]; exact lt⟩)
  obtain ⟨f,mem⟩ := filePicked picked gnu (id := id) visit
    (g := g) (by simpa [alloc.vec.Vec.deref] using here) rank undef strong
  exact ⟨f,g.visibility,mem⟩

/-- Recover the actual vector passed from the candidate loops into diagnosis.
The outer run supplies both calls, even if the required-name check also fails. -/
theorem activeInRun {diagnostics result after back}
    (tables : Consistent res inputs) (ref : Reference res inputs id)
    (few : res.globals.val.length < 2^32) (check : checkedPrefix res = true)
    (gnu : inputs.ld_lld = false) (final : inputs.relocatable = false)
    (ran : diagnose_live_undefined .alone diagnostics res inputs = ok (result,after,back)) :
    ∃ versions imports out errors diagnosed,
      candidates.undefined_candidates res.globals.deref (res.undefined.deref,res.undefined_tail)
        res.start_stop_defined.deref ⟨inputs.relocatable,inputs.ld_lld,versions,imports⟩ = ok out ∧
      diagnose_undefined .alone diagnostics out res.globals.deref res.file_globals.deref
        inputs res.strong_dynamic_references errors = ok diagnosed ∧
      ∃ f visibility, (id,some (.File f),visibility) ∈ out.val := by
  unfold diagnose_live_undefined at ran
  obtain ⟨_,_,ran⟩ := peel ran
  obtain ⟨_,_,ran⟩ := peel ran
  obtain ⟨versions,_,ran⟩ := peel ran
  obtain ⟨imports,_,ran⟩ := peel ran
  obtain ⟨out,chosen,ran⟩ := peel ran
  obtain ⟨_,_,ran⟩ := peel ran
  obtain ⟨errors,_,ran⟩ := peel ran
  obtain ⟨diagnosed,called,_⟩ := peel ran
  exact ⟨versions,imports,out,errors,diagnosed,chosen,called,
    active tables ref few check (rules := ⟨inputs.relocatable,inputs.ld_lld,versions,imports⟩)
      gnu final chosen⟩

#print axioms activeInRun
#print axioms flagged
#print axioms active
end bald_undefined_diagnose.DriverDiagLive
