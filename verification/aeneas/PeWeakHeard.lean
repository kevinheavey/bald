import PeWeakGnu

/-! That Bald hears the weak definitions that the link has of a name (`Tells` in `PeWeakClaim`), in the same order. It follows from what reading gives for each object, and
from the order of the objects. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PeLink
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Row `k` of the object is a weak definition of a name that is asked for. -/
def weak_row (known : String → Bool) (p : ObjectFile) (k : Nat) : Bool := (p.symbols[k]?).any fun y => y.isGlobal && y.location == .undefined && y.weak.isSome && known y.name

/-- **The alias says what row `k` of the object does.** The fallback has a name in `seen` if other files can see it. -/
def Says (objects : Objects (σ := σ)) (seen : Alias → Option String) (p : ObjectFile) (a : Alias) (k : Nat) : Prop :=
  ∃ y w z, p.symbols[k]? = some y ∧ y.name = PeParts.spelled a.name.val ∧ y.weak = some w ∧ p.symbols[w.fallback]? = some z ∧ w.search = a.search.val ∧
    seen a = (if z.isGlobal = true then some z.name else none) ∧ (Zero objects a ↔ z.location = .absolute ∧ z.value = 0)

/-- **What reading an object has to give**, as far as names are asked for: its aliases are its weak rows, one after the other. -/
def Shown (objects : Objects (σ := σ)) (seen : Alias → Option String) (known : String → Bool) (l : List Alias) (p : ObjectFile) : Prop :=
  List.Forall₂ (Says objects seen p) (l.filter fun a => known (PeParts.spelled a.name.val)) ((List.range p.symbols.size).filter (weak_row known p))

/-- **Bald's objects are those of the link in the same order.** Files without weak definitions of the names can be anywhere, such as import records and the files of the linker. -/
inductive Lined (objects : Objects (σ := σ)) (seen : Alias → Option String) (known : String → Bool) : List (List Alias) → List Loaded → Prop
  | done : Lined objects seen known [] []
  | object {l ls p fs} (shown : Shown objects seen known l p) (rest : Lined objects seen known ls fs) : Lined objects seen known (l::ls) (.object p::fs)
  | file {ls f fs} (quiet : ∀ n, known n = true → f.weaksOf n = []) (rest : Lined objects seen known ls fs) : Lined objects seen known ls (f::fs)
  | own {l ls fs} (quiet : ∀ a ∈ l, known (PeParts.spelled a.name.val) = false) (rest : Lined objects seen known ls fs) : Lined objects seen known (l::ls) fs

variable {objects : Objects (σ := σ)} {seen : Alias → Option String} {known : String → Bool}

/-- One object. -/
theorem shown_tells {l : List Alias} {p : ObjectFile} (h : Shown objects seen known l p) {n : Bytes} (asked : known (PeParts.spelled n.val) = true) (i : Nat) :
    List.Forall₂ (Tells objects seen) (named n l) ((p.weaksOf (PeParts.spelled n.val)).map (i,·)) := by
  -- Only the rows of this name are left on both sides.
  have both : ∀ {xs : List Alias} {ks : List Nat}, List.Forall₂ (Says objects seen p) xs ks → (∀ k ∈ ks, weak_row known p k = true) →
      List.Forall₂ (Tells objects seen) (named n xs) ((ks.filterMap (p.weakAt (PeParts.spelled n.val))).map (i,·)) := by
    intro xs ks all rows
    induction all with
    | nil => exact .nil
    | @cons a k xs ks one _ ih =>
      have ih := ih fun k mem => rows k (.tail _ mem)
      obtain ⟨y,w,z,hy,called,hw,hz,search,sees,zero⟩ := one
      have row := rows k (.head _)
      simp only [weak_row,hy,Option.any_some,Bool.and_eq_true,beq_iff_eq] at row
      obtain ⟨⟨⟨shared,loc⟩,_⟩,_⟩ := row
      by_cases e : a.name = n
      · have at_ : p.weakAt (PeParts.spelled n.val) k = some ⟨PeParts.spelled n.val,k,p.stand w⟩ := by simp [ObjectFile.weakAt,hy,shared,loc,called,e,hw]
        rw [List.filterMap_cons_some at_]
        simp only [named,List.filter_cons,e,decide_true,ite_true,List.map_cons]
        refine .cons ?_ ih
        have there : p.symbols[w.fallback]! = z := by rw [getElem!_def,hz]
        unfold Tells claimed ObjectFile.stand
        simp only [there,search,sees]
        congr 1
        rw [Bool.eq_iff_iff]
        simp [zero]
      · have ne : y.name ≠ PeParts.spelled n.val := fun w => e ((Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj (called.symm.trans w)))
        have at_ : p.weakAt (PeParts.spelled n.val) k = none := by simp [ObjectFile.weakAt,hy,ne]
        rw [List.filterMap_cons_none at_]
        simpa [named,e] using ih
  have done_ := both h fun k mem => (List.mem_filter.mp mem).2
  have left_ : named n (l.filter fun a => known (PeParts.spelled a.name.val)) = named n l := by
    unfold named
    rw [List.filter_filter]
    refine List.filter_congr fun a _ => ?_
    by_cases e : a.name = n <;> simp [e,asked]
  have right_ : ((List.range p.symbols.size).filter (weak_row known p)).filterMap (p.weakAt (PeParts.spelled n.val)) = p.weaksOf (PeParts.spelled n.val) := by
    rw [List.filterMap_filter]
    refine congrArg (List.filterMap · _) (funext fun k => ?_)
    split
    · rfl
    · rename_i no
      unfold ObjectFile.weakAt
      cases hy : p.symbols[k]? with
      | none => rfl
      | some y =>
        simp only [Option.bind_some]
        split
        · rename_i is
          simp only [Bool.and_eq_true,beq_iff_eq] at is
          cases hw : y.weak with
          | none => rfl
          | some w => exact absurd (by simp [weak_row,hy,is.1.1,is.1.2,is.2,hw,asked]) no
        · rfl
  rwa [left_,right_] at done_

/-- **All files:** what Bald hears of a name are the weak definitions that the link has of it. -/
theorem lined_tells {ls : List (List Alias)} {fs : List Loaded} (h : Lined objects seen known ls fs) {n : Bytes} (asked : known (PeParts.spelled n.val) = true) : ∀ i : Nat,
    List.Forall₂ (Tells objects seen) (named n ls.flatten) ((fs.zipIdx i).flatMap fun (f,i) => (f.weaksOf (PeParts.spelled n.val)).map (i,·)) := by
  have join : ∀ (a b : List Alias), named n (a ++ b) = named n a ++ named n b := fun a b => List.filter_append ..
  induction h with
  | done => exact fun _ => .nil
  | object shown _ ih =>
    intro i
    rw [List.flatten_cons,join,List.zipIdx_cons,List.flatMap_cons]
    exact List.rel_append (shown_tells shown asked i) (ih (i+1))
  | file quiet _ ih =>
    intro i
    rw [List.zipIdx_cons,List.flatMap_cons]
    simpa [quiet _ asked] using ih (i+1)
  | own quiet _ ih =>
    intro i
    rw [List.flatten_cons,join,show named n _ = [] from List.filter_eq_nil_iff.mpr fun a mem => by
      simp only [decide_eq_true_eq]
      rintro rfl
      rw [quiet a mem] at asked; cases asked]
    exact ih i

/-- **`told` in `weak_table`**, if no alias of the name is left out. -/
theorem heard_tells {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {r : Resolved} (lined : Lined objects seen known (groups.val.map (·.val)) r.files.toList) {msvc : Bool} {code : Code}
    {n : Bytes} (asked : known (PeParts.spelled n.val) = true) (counts : ∀ a ∈ named n (groups.val.map (·.val)).flatten, ¬Skips objects msvc code a) :
    List.Forall₂ (Tells objects seen) (named n (heard objects msvc code (groups.val.map (·.val)).flatten)) (r.weaksOf (PeParts.spelled n.val)) := by
  rw [named_heard,show heard objects msvc code (named n (groups.val.map (·.val)).flatten) = named n (groups.val.map (·.val)).flatten from
    List.filter_eq_self.mpr fun a mem => by simpa using counts a mem]
  exact lined_tells lined asked 0

/-- The same for a link called `ld`. -/
theorem heard_tells_gnu {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {r : Resolved} (lined : Lined objects seen known (groups.val.map (·.val)) r.files.toList) {code : Code}
    {n : Bytes} (asked : known (PeParts.spelled n.val) = true) (counts : coded code n = none) :
    List.Forall₂ (Tells objects seen) (named n (kept_gnu objects code (groups.val.map (·.val)).flatten)) (r.weaksOf (PeParts.spelled n.val)) := by
  have same : named n (kept_gnu objects code (groups.val.map (·.val)).flatten) = named n (groups.val.map (·.val)).flatten := by
    unfold named kept_gnu
    rw [List.filter_filter]
    refine List.filter_congr fun a _ => ?_
    by_cases e : a.name = n
    · have : ¬Imported objects code a := fun ⟨_,h,_⟩ => by rw [e,counts] at h; cases h
      simp [e,this]
    · simp [e]
  rw [same]
  exact lined_tells lined asked 0

#print axioms heard_tells
#print axioms heard_tells_gnu
end PeWeakRust
