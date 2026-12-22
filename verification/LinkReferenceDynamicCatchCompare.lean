import LinkReferenceDynamicCatch
import LinkReferenceDynamicRuntimeHandlers

/-! Compare the entire conversion including path choice in two
independently placed executables. Erase only the two ELF addresses
in each descriptor, retaining the row indices and offset words. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Rtti (Candidate BaseId descriptor paths selectBase conversion)

def unplaced (d : Rtti.Entry) : Rtti.Entry := {d with address := 0, text := 0}

def route (c : Candidate) : Candidate :=
  {c with hops := c.hops.map fun (d,i) => (unplaced d,i)}

variable {ds es : List Rtti.Entry}

private theorem readSame (eq : ds.map shape = es.map shape) (id : BaseId) :
    (descriptor ds id).map unplaced = (descriptor es id).map unplaced := by
  let restore := fun p : Name × List Rtti.Base × Nat => Rtti.Entry.mk p.1 p.2.1 p.2.2 0 0
  have same : ds.map unplaced = es.map unplaced := by
    simpa only [List.map_map] using! congrArg (List.map restore) eq
  have h := congrArg (List.find? fun d : Rtti.Entry => d.name == id.name) same
  simpa only [List.find?_map] using! h

private theorem batch {f g : α → Option (List Candidate)}
    (eq : ∀ a, (f a).map (List.map route) = (g a).map (List.map route)) (xs : List α) :
    (xs.mapM f).map (List.map (List.map route)) =
    (xs.mapM g).map (List.map (List.map route)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := eq a
    rw [List.mapM_cons,List.mapM_cons]
    cases h : f a <;> cases k : g a <;> simp [h,k] at head ⊢
    cases x : xs.mapM f <;> cases y : xs.mapM g <;> simp [x,y] at ih ⊢
    exact ⟨head,ih⟩

private theorem pathsSame (eq : ds.map shape = es.map shape) (id : BaseId) (n : Nat) :
    (paths ds n id).map (List.map route) = (paths es n id).map (List.map route) := by
  induction n generalizing id with
  | zero => simp [paths]
  | succ n ih =>
    have same := readSame eq id
    rw [paths,paths]
    cases h : descriptor ds id <;> cases k : descriptor es id <;> simp [h,k] at same ⊢
    rename_i d e
    have rows : d.parents = e.parents := by have h := congrArg Rtti.Entry.parents same; exact h
    let descend := fun (xs : List Rtti.Entry) (p : Rtti.Entry) (a : Nat × Rtti.Base) => do
      let rest ← paths xs n (id.via a.2)
      return rest.map (Candidate.prepend p a.1 a.2)
    have children := batch (f := descend ds d) (g := descend es e) (by
      rintro ⟨i,a⟩
      have sub := ih (id.via a)
      cases u : paths ds n (id.via a) <;> cases v : paths es n (id.via a) <;>
        simp [descend,u,v] at sub ⊢
      have step (p : Rtti.Entry) (c : Candidate) :
          route (c.prepend p i a) = (route c).prepend (unplaced p) i a := rfl
      simp only [Function.comp_def,step,same]
      simpa only [List.map_map,Function.comp_def] using congrArg
        (List.map (Candidate.prepend (unplaced e) i a)) sub) e.parents.indexed
    rw [rows]
    cases u : e.parents.indexed.mapM (descend ds d) <;>
      cases v : e.parents.indexed.mapM (descend es e) <;>
      simp [u,v] at children ⊢
    rw [children]

private theorem selectSame (cs : List Candidate) (name : Name) :
    selectBase (cs.map route) name = (selectBase cs name).map route := by
  have filter : (cs.map route).filter (·.target.name == name) =
      (cs.filter (·.target.name == name)).map route := by rw [List.filter_map]; rfl
  dsimp only [selectBase]
  rw [filter,List.find?_map]
  generalize cs.filter (·.target.name == name) = xs
  change (do
    let c ← (xs.find? Candidate.visible).map route
    guard ((xs.map route).all (·.target == c.target))
    return c) = _
  cases xs.find? Candidate.visible with
  | none => rfl
  | some c =>
    simp [guard,route]
    split <;> rfl

theorem conversionSame (eq : ds.map shape = es.map shape) (src name : Name) :
    (conversion ds src name).map (Option.map route) =
    (conversion es src name).map (Option.map route) := by
  have len : ds.length = es.length := by simpa using congrArg List.length eq
  have same := pathsSame eq ⟨src,[]⟩ es.length
  unfold conversion
  rw [len]
  cases h : paths ds es.length ⟨src,[]⟩ <;>
    cases k : paths es es.length ⟨src,[]⟩ <;> simp [h,k] at same ⊢
  rw [← selectSame,← selectSame,same]

/-- The classes recovered from both images yield the same decision
and the same sequence of base rows. This covers both a failed search
and rejection of an ambiguous or inaccessible conversion. -/
theorem sameConversion {x : Subject} {b : ByteArray} (p : Agreement x b) (src name : Name) :
    (conversion p.referenceTypes.nodes src name).map (Option.map route) =
    (conversion p.otherTypes.nodes src name).map (Option.map route) :=
  conversionSame (p.referenceTypes.same.trans p.otherTypes.same.symm) src name

end LinkReference.Dynamic.RuntimeCompare.Unwind
