import DriverRefusalJobCaller

/-! Reconcile the two extracted object families at the stage guard.
Comparison is positional, including all bytes, symbols, section headers
and file-global slots. The diagnostic uses the original objects with their
own storage and lazy relocation tables, never objects rebuilt from keys. -/
namespace LinkReference.Equivalence.DriverRefusalJob
open Aeneas Aeneas.Std bald_undefined_diagnose DriverProductionRefusal
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def sym (s : bald_elf_abi.Sym) :=
  [s.st_name.val,s.st_info.val,s.st_other.val,s.st_shndx.val,s.st_value.val,s.st_size.val]

private def sh (s : bald_elf_abi.Shdr) :=
  [s.sh_name.val,s.sh_type.val,s.sh_flags.val,s.sh_addr.val,s.sh_offset.val,
   s.sh_size.val,s.sh_link.val,s.sh_info.val,s.sh_addralign.val,s.sh_entsize.val]

structure ObjectKey where
  bytes : List Nat
  first : Nat
  symbols : List (List Nat)
  headers : List (List Nat)
  deriving DecidableEq

structure Columns where
  gc : Bool
  objects : List ObjectKey
  slots : List (List Nat)
  globals : List (Nat × Nat × Nat)
  deriving DecidableEq

variable {σ α : Type} [Foreign σ] [SharedTypes.Foreign α]

def source (p : BaldStage.Program α) : Columns where
  gc := p.settings.gc
  objects := p.files.map fun u =>
    ⟨u.file.data.val.map (·.val),u.file.first_global.val,
      (u.file.symbols.val.map symbol).map sym,(u.file.sections.val.map header).map sh⟩
  slots := p.binding.files.map fun xs => xs.map fun k => (show Std.U32 from k).val
  globals := p.binding.globals.map fun g => (g.rank.val,g.strong.val,g.visibility.val)

def target (j : Job σ) : Columns where
  gc := j.args.gc_sections
  objects := j.args.files.val.map fun o =>
    ⟨o.data.val.map (·.val),o.first_global.val,o.symbols.val.map sym,o.sections.val.map sh⟩
  slots := j.res.file_globals.val.map fun xs => xs.val.map fun k => (show Std.U32 from k).val
  globals := j.res.globals.val.map fun g => (g.rank.val,g.strong.val,g.visibility.val)

theorem agree {p : BaldStage.Program α} {j : Job σ} (h : Projection p j) :
    source p = target j := by
  unfold source target
  congr 1
  · exact h.gc.symm
  · apply List.ext_getElem (by simp [h.files])
    intro k left right
    simp only [List.length_map] at left right
    obtain ⟨u,atU,d,f,s,t⟩ := h.slot k _ (List.getElem?_eq_getElem right)
    have eq := Option.some.inj ((List.getElem?_eq_getElem left).symm.trans atU)
    simp only [List.getElem_map,eq,d,f,s,t]
  · rw [← h.numbers,List.map_map]; rfl
  · apply List.ext_getElem (by simp [h.size])
    intro k left right
    simp only [List.length_map] at left right
    obtain ⟨g,atG,r,s,v,_⟩ := h.globals k _ (List.getElem?_eq_getElem right)
    have eq := Option.some.inj ((List.getElem?_eq_getElem left).symm.trans atG)
    simp only [List.getElem_map,eq,r,s,v]

def checked (input : Columns) (j : Job σ) : Option (Job σ) :=
  if input = target j then some j else none

/-- A mismatched invocation is outside this adapter. The check belongs
to the projection, not to the Rust diagnostic. -/
def pick (c : Caller σ) (bound : Res σ) (p : BaldStage.Program α) : Option (Job σ) := do
  if p.settings.gc != c.enabled then none else
    let j ← c.measure p.settings.gc bound
    checked (source p) j

theorem found {c : Caller σ} {bound aliased restored : Res σ} {p : BaldStage.Program α}
    (h : Before c bound aliased restored) (same : Projection p (c.job restored)) :
    pick c bound p = some (c.job restored) := by
  have gc : p.settings.gc = c.enabled := same.gc.symm
  simp [pick,gc,(measured h).2.2.2.2.2,checked,agree same]

theorem selectedExactly {c : Caller σ} {bound : Res σ} {p : BaldStage.Program α} {j : Job σ}
    (run : pick c bound p = some j) :
    p.settings.gc = c.enabled ∧ c.measure c.enabled bound = some j ∧ source p = target j := by
  unfold pick at run
  split at run
  · contradiction
  · rename_i eq
    have gc : p.settings.gc = c.enabled := by simpa using eq
    obtain ⟨x,a,b⟩ := Option.bind_eq_some_iff.mp run
    unfold checked at b
    split at b
    · cases Option.some.inj b
      exact ⟨gc,gc ▸ a,by assumption⟩
    · contradiction

#print axioms agree
#print axioms found
#print axioms selectedExactly
end LinkReference.Equivalence.DriverRefusalJob
