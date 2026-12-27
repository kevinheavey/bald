import DriverRefusalJoined
import DriverRefusalReturnsCandidates
import DriverRefusalReturnsMask

/-! A finite worklist test for the single ordinary GNU reference. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect.candidates DriverDiagnosticRoom
open bald_input_types (GlobalId)
open bald_resolve_types (Global StrongReference)
open DriverProductionRefusal DriverRefusalWeak
set_option maxHeartbeats 2500000
variable {σ : Type} [Foreign σ] {j : Job σ}

def indices (j : Job σ) :=
  j.res.undefined.val.map (fun g => (show Std.U32 from g).val) ++
    List.range' j.res.undefined_tail.val (j.res.globals.val.length - j.res.undefined_tail.val)

structure Work (j : Job σ) : Prop where
  valid : ∀ id ∈ j.res.undefined.val, (show Std.U32 from id).val < j.res.globals.val.length
  unique : (indices j).Nodup
  ordinary : ∀ (k : Nat) g, j.res.globals.val[k]? = some g → ¬ DriverPositiveDiag.Quiet g →
    g.visibility = 0#u8 ∧ g.lost_copy = .None ∧
      ∀ (i : Nat) x, j.res.globals.val[i]? = some x → ¬ DriverPositiveDiag.Quiet x → i = k

private abbrev rules : CandidateRules := ⟨false,false,false,false⟩

private theorem fromFile {g : Global (σ := σ)} {o}
    (high : 3 ≤ g.strong.val) (run : Global.strong_ref g = ok o) :
    ∃ f, o = some (.File f) := by
  unfold Global.strong_ref at run
  split at run
  · rename_i eq; rw [eq] at high; contradiction
  · rename_i eq; rw [eq] at high; contradiction
  · rename_i eq; rw [eq] at high; contradiction
  · obtain ⟨n,sub,wrap,_⟩ := Straight.minus32 g.strong StrongReference.FILE_BASE
      (by simpa [StrongReference.FILE_BASE] using high)
    have lifted : ∀ x : Std.U32, lift x = ok x := fun _ => rfl
    simp only [*,bind_ok,bald_input_types.FileId.from_u32] at run
    exact ⟨n,by simpa using run.symm⟩

variable [Calls σ]

private theorem atMost {id : GlobalId} {g} (w : Work j)
    (atG : j.res.globals.val[(show Std.U32 from id).val]? = some g)
    (loud : ¬ DriverPositiveDiag.Quiet g) (high : 3 ≤ g.strong.val)
    {is cs} (picked : Picked j.res.globals.val rules is cs) (unique : is.Nodup) :
    cs = [] ∨ ((show Std.U32 from id).val ∈ is ∧ ∃ f, cs = [(id,some (.File f),0#u8)]) := by
  induction picked with
  | nil => exact .inl rfl
  | skip _ _ _ ih =>
    rcases ih (List.nodup_cons.mp unique).2 with empty | ⟨mem,shape⟩
    · exact .inl empty
    · exact .inr ⟨List.mem_cons_of_mem _ mem,shape⟩
  | @pick i is cs x c o here need ref num _ ih =>
    have diff : ¬ DriverPositiveDiag.Quiet x := by
      intro quiet
      rw [DriverPositiveDiag.skipName (rules := rules) rfl rfl quiet] at need
      simp at need
    obtain ⟨visible,_,single⟩ := w.ordinary _ _ atG loud
    have eq := single i x here diff
    rw [eq] at here num unique ⊢
    have same : c = id := UScalar.eq_of_val_eq num
    have eqG := Option.some.inj (here.symm.trans atG)
    subst x
    obtain ⟨f,rfl⟩ := fromFile high ref
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
    have nil_ := (ih nd).resolve_right (fun h => absent h.1)
    exact .inr ⟨List.mem_cons_self, f, by rw [nil_,same,visible]⟩

abbrev choose (j : Job σ) := undefined_candidates j.res.globals.deref
  (j.res.undefined.deref,j.res.undefined_tail) j.res.start_stop_defined.deref rules

theorem selectOne (h : Boundary j 0 2) (w : Work j) :
    ∃ cs f g, choose j = ok cs ∧ cs.val = [(h.id,some (.File f),0#u8)] ∧
      j.res.globals.val[(show Std.U32 from h.id).val]? = some g ∧
      g.rank = 0#u8 ∧ g.lost_copy = .None := by
  obtain ⟨g,here,rank,weak,_,high⟩ := h.chosen
  have ne : g.strong ≠ 0#u32 := by intro eq; rw [eq] at high; contradiction
  have loud : ¬ DriverPositiveDiag.Quiet g := fun q => ne (q rank weak)
  have valid : ∀ i ∈ indices j, i < j.res.globals.val.length := by
    intro i mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact w.valid x hx
    · have := List.mem_range'_1.mp mem
      omega
  have room := (w.unique.subperm (show indices j ⊆ List.range j.res.globals.val.length from
    fun _ mem => List.mem_range.mpr (valid _ mem))).length_le
  simp only [indices,List.length_append,List.length_map,List.length_range',List.length_range] at room
  obtain ⟨cs,ran,_⟩ := candidatesReturn (globals := j.res.globals.deref)
    (markers := j.res.start_stop_defined.deref) (ids := j.res.undefined.deref) j.res.undefined_tail
    (by simpa [alloc.vec.Vec.deref] using h.few)
    (by simpa [alloc.vec.Vec.deref] using w.valid)
    (by simpa [alloc.vec.Vec.deref] using room.trans j.res.globals.property)
  have picked : Picked j.res.globals.val rules (indices j) cs.val := by
    simpa [indices,alloc.vec.Vec.deref] using candidates_exact
      (by simpa [alloc.vec.Vec.deref] using h.few) rfl ran
  have place : (show Std.U32 from h.id).val ∈ indices j := by
    apply List.mem_append.mpr
    rcases listed h.prefixOK here rank with mem | past
    · exact .inl (List.mem_map.mpr ⟨h.id,mem,rfl⟩)
    · have := (List.getElem?_eq_some_iff.mp here).1
      exact .inr (List.mem_range'_1.mpr ⟨past,by omega⟩)
  obtain ⟨c,mem,_⟩ := strong_found picked place here rank weak ne (fun _ => rfl)
  rcases atMost w here loud high picked w.unique with empty | ⟨_,f,one⟩
  · rw [empty] at mem; cases mem
  · exact ⟨cs,f,g,ran,one,here,rank,(w.ordinary _ _ here loud).2.1⟩

#print axioms selectOne
end LinkReference.Equivalence.DriverRefusalReturns
