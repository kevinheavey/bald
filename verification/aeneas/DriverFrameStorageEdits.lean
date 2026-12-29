import DriverFrameStorageLoop

/-! Later in-place edits of a table of file slices. A fold can replace
the target and offset together, even across files. Carry the decoder
invariant of the source, without requiring the destination to retain
its original target. -/
namespace DriverFrameStorage
open DriverFrameChoice

abbrev Table := List (List Placement)
abbrev Index := Nat × Nat

def read (t : Table) (k : Index) : Option Placement :=
  t[k.1]?.bind (fun xs => xs[k.2]?)

inductive Edit where
  | fold (src : Index)
  | drop
  | remap (id : BitVec 32)
  | moveOffset (off : BitVec 64)

/-- Preconditions on the caller of an offset edit. An arbitrary new
offset is allowed for an output, but a merge needs a map index. -/
def change (t : Table) (p : Placement) : Edit → Option Placement
  | .fold src => read t src
  | .drop => some {p with outSec := 0}
  | .remap id => if p.outSec = 2 then some {p with offset := id.zeroExtend 64} else none
  | .moveOffset off => if p.outSec.toNat > 2 then some {p with offset := off} else none

def edit (t : Table) (op : Index × Edit) : Option Table := do
  let (k,e) := op
  let xs ← t[k.1]?
  let old ← xs[k.2]?
  let p ← change t old e
  return t.set k.1 (xs.set k.2 p)

variable {t u : Table} {k : Index} {e : Edit}

theorem edit_exact (run : edit t (k,e) = some u) :
    u.map List.length = t.map List.length ∧
    (∃ old p, read t k = some old ∧ change t old e = some p ∧ read u k = some p) ∧
    ∀ j, j ≠ k → read u j = read t j := by
  simp only [edit,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
  obtain ⟨xs,file,old,slot,p,made,rfl⟩ := run
  have f := (List.getElem?_eq_some_iff.mp file).choose
  have i := (List.getElem?_eq_some_iff.mp slot).choose
  refine ⟨?_,⟨old,p,by simp [read,file,slot],made,by simp [read,f,i]⟩,?_⟩
  · apply List.ext_getElem?
    intro j
    by_cases eq : k.1 = j
    · subst j
      simp [f,(List.getElem?_eq_some_iff.mp file).choose_spec]
    · simp [List.getElem?_set_ne eq]
  intro j ne
  by_cases eq : k.1 = j.1
  · have diff : k.2 ≠ j.2 := fun h => ne (Prod.ext eq.symm h.symm)
    simp [read,← eq,f,(List.getElem?_eq_some_iff.mp file).choose_spec,List.getElem?_set_ne diff]
  · simp [read,List.getElem?_set_ne eq]

def Valid (t : Table) : Prop := ∀ j p, read t j = some p → Decodes (view p)

theorem preserves (safe : Valid t) (run : edit t (k,e) = some u) : Valid u := by
  obtain ⟨_,⟨old,p,here,made,put⟩,other⟩ := edit_exact run
  intro j q hit
  by_cases eq : j = k
  · subst j
    cases Option.some.inj (hit.symm.trans put)
    cases e with
    | fold src => exact safe src _ made
    | drop =>
      cases made
      exact .inl rfl
    | remap id =>
      simp only [change] at made
      split at made <;> try contradiction
      rename_i tag
      cases made
      refine .inr (.inl ⟨by simp [view,tag],?_⟩)
      have bound := id.isLt
      simp [view,Nat.mod_eq_of_lt (show id.toNat < 2^64 by omega),bound]
    | moveOffset off =>
      simp only [change] at made
      split at made <;> try contradiction
      rename_i gt
      cases made
      rcases safe k old here with h | ⟨h,_⟩ | h
      · dsimp [view] at h
        omega
      · dsimp [view] at h
        omega
      · exact .inr (.inr h)
  · exact safe j q ((other j eq).symm.trans hit)

theorem edits {ops : List (Index × Edit)} (safe : Valid t)
    (run : ops.foldlM edit t = some u) :
    Valid u ∧ u.map List.length = t.map List.length ∧
      ∀ j, j ∉ ops.map Prod.fst → read u j = read t j := by
  induction ops generalizing t with
  | nil =>
    cases run
    exact ⟨safe,rfl,fun _ _ => rfl⟩
  | cons op rest ih =>
    obtain ⟨dst,action⟩ := op
    cases h : edit t (dst,action) with
    | none => simp [List.foldlM_cons,h] at run
    | some mid =>
      simp only [List.foldlM_cons,h] at run
      obtain ⟨last,shape,away⟩ := ih (preserves safe h) run
      obtain ⟨len,_,other⟩ := edit_exact h
      refine ⟨last,shape.trans len,fun j fresh => ?_⟩
      simp only [List.map_cons,List.mem_cons,not_or] at fresh
      exact (away j fresh.2).trans (other j fresh.1)

#print axioms edit_exact
#print axioms edits
end DriverFrameStorage
