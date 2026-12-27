import SystemLinkMeaning

/-! Static ELF64 startup arrays. Each contributing input here holds one pointer.
The placed list may permute the input indices. Recover exactly that list through
the reader's section lookup and address sort before checking the ABI order. -/
namespace SystemLink.Meaning.DriverCtorOrder
open Case

abbrev Part := Nat × Nat

def inputs (c : Case) (name : String) : List Nat :=
  (List.range c.program.atoms.size).filter fun i =>
    let d := c.program.atoms[i]!.data
    d.size != 0 && outputName d.name == "." ++ name

def address (c : Case) (i : Nat) : Option Nat :=
  let a := c.program.atoms[i]!
  c.places.base[(a.file,a.data.index)]?

/-- The bounds are actual linker symbols, including for an empty array. -/
structure Placed (c : Case) (name : String) (xs : List Part) (a z : Nat) : Prop where
  first : c.places.edge[s!"__{name}_start"]? = some a
  last : c.places.edge[s!"__{name}_end"]? = some z
  covers : (inputs c name).Perm (xs.map Prod.fst)
  bases : ∀ p ∈ xs, address c p.1 = some p.2
  slots : ∀ p ∈ xs, (c.data p.1).size = 8 ∧ (c.data p.1).align = 8
  aligned : a % 8 = 0
  positions : ∀ k (hk : k < xs.length), xs[k].2 = a + 8*k
  stop : z = a + 8*xs.length

private theorem collect (c : Case) (is : List Nat)
    (all : ∀ i ∈ is, (address c i).isSome = true) :
    is.mapM (fun i => (address c i).map (i,·)) =
      some (is.map fun i => (i,(address c i).getD 0)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (all i (by simp))
    rw [List.mapM_cons,ih (fun j hj => all j (by simp [hj])),h,List.map_cons]
    simp [h]

variable {c : Case} {name : String} {xs : List Part} {a z : Nat}

theorem Placed.parts_eq (h : Placed c name xs a z) :
    c.parts (fun d => outputName d.name == "." ++ name) = some xs := by
  let f := fun i => (i,(address c i).getD 0)
  have all : ∀ i ∈ inputs c name, (address c i).isSome = true := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (h.covers.subset hi)
    rw [h.bases p hp]
    rfl
  have same : ((inputs c name).map f).Perm xs := by
    have p := h.covers.map f
    rw [List.map_map,show f ∘ Prod.fst = (fun p : Part => f p.1) from rfl] at p
    have eq : xs.map (fun p => f p.1) = xs := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro p hp
      simp [f,h.bases p hp]
    rwa [eq] at p
  change (do
    let found ← (inputs c name).mapM (fun i => (address c i).map (i,·))
    pure (found.mergeSort fun x y => x.2 ≤ y.2)) = _
  rw [collect c _ all]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq]
  have perm := (List.mergeSort_perm ((inputs c name).map f) (fun x y => decide (x.2 ≤ y.2))).trans same
  have sorted := List.pairwise_mergeSort (le := fun x y : Part => decide (x.2 ≤ y.2))
    (fun x y z => by simp only [decide_eq_true_eq]; omega)
    (fun x y => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) ((inputs c name).map f)
  refine perm.eq_of_pairwise (le := fun x y => x.2 ≤ y.2) ?_ (sorted.imp of_decide_eq_true) ?_
  · intro x y hx hy l r
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (perm.subset hx)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
    rw [h.positions i hi,h.positions j hj] at l r
    have : i = j := by omega
    subst j
    rfl
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [h.positions i hi,h.positions j hj]
    omega

private theorem packed (c : Case) (xs : List Part) (a : Nat)
    (slots : ∀ p ∈ xs, (c.data p.1).size = 8 ∧ (c.data p.1).align = 8)
    (aligned : a % 8 = 0) (pos : ∀ k (hk : k < xs.length), xs[k].2 = a + 8*k) :
    c.fills xs a (a + 8*xs.length) = true := by
  induction xs generalizing a with
  | nil => simp [fills]
  | cons p ps ih =>
    have base : p.2 = a := by
      have first : p.2 = a + 8*0 := pos 0 (by simp)
      omega
    obtain ⟨size,al⟩ := slots p (by simp)
    have step := ih (a+8) (fun q hq => slots q (by simp [hq])) (by omega) (by
      intro k hk
      have next := pos (k+1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at next
      omega)
    have up : alignUp a 8 = a := by unfold alignUp; simp; omega
    rw [fills,List.foldl_cons,List.length_cons,show a+8*(ps.length+1) = a+8+8*ps.length by omega]
    simp only [Option.bind_eq_bind,Option.bind_some,base,al,up,beq_self_eq_true,size]
    exact step

theorem Placed.filled (h : Placed c name xs a z) : c.fills xs a z = true := by
  rw [h.stop]
  exact packed c xs a h.slots h.aligned h.positions

/-- Priorities increase, with file order then input index breaking ties.
This also suffices for archives and alternate spellings where the reader
permits more than one order. -/
def Earlier (c : Case) (x y : Part) : Prop :=
  let i := c.program.atoms[x.1]!
  let j := c.program.atoms[y.1]!
  priority i.data.name < priority j.data.name ∨
    priority i.data.name = priority j.data.name ∧
      (i.file < j.file ∨ i.file = j.file ∧ x.1 < y.1)

theorem in_order (order : xs.Pairwise (Earlier c)) : c.constructed xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rw [constructed,inTurn,Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_,ih tail⟩
    intro y hy
    have h := head y hy
    simp only [Earlier] at h
    simp only [Case.ordered,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
      Bool.and_eq_false_imp,beq_iff_eq]
    grind

#print axioms Placed.parts_eq
#print axioms Placed.filled
#print axioms in_order
end SystemLink.Meaning.DriverCtorOrder
