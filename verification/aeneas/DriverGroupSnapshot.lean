import DriverGroupStateSearch

/-! Directory effects of InputContext in crates/bald-input-load/src/lib.rs.
Model the locked vector in append order, with already expanded paths.
Each retry forgets one dependency_group.1 and can note any number of
paths there, including on error. The vector is cloned before stable sort.
We assume sequential access during the ordered pass and the usual Vec,
Mutex and stable sort semantics. No uniqueness of paths or ranks. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable.Snapshot

variable {D : Type}

structure Note (D : Type) where
  rank : Nat
  pos : Nat
  path : D

def le (a b : Note D) : Bool :=
  decide (a.pos < b.pos ∨ (a.pos = b.pos ∧ a.rank ≤ b.rank))

private theorem trans (a b c : Note D) : le a b → le b c → le a c := by
  simp [le]
  omega

private theorem total (a b : Note D) : le a b || le b a := by
  simp [le]
  omega

def sorted (xs : List (Note D)) := xs.mergeSort le

theorem ordered (xs : List (Note D)) : (sorted xs).Pairwise (fun a b => le a b) :=
  List.pairwise_mergeSort trans total xs

/- Stable insertion puts the new head before all existing ties. -/
private theorem insert (a : Note D) (xs : List (Note D)) :
    sorted (a :: xs) = (sorted xs).filter (fun b => !le a b) ++
      a :: (sorted xs).filter (le a) := by
  obtain ⟨l,r,h,t,left⟩ := List.mergeSort_cons trans total a xs
  have order := ordered (a :: xs)
  unfold sorted at *
  rw [h] at order
  have right := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1
  rw [h,t,List.filter_append,List.filter_append,
    List.filter_eq_self.mpr left, List.filter_eq_nil_iff.mpr (by
      intro b hb
      simp [right b hb]), List.filter_eq_nil_iff.mpr (by
      intro b hb
      simpa using left b hb), List.filter_eq_self.mpr right]
  simp

/-- Retaining any subset commutes with stable sorting, including when
multiple directories share both position and rank. -/
theorem retain (p : Note D → Bool) (xs : List (Note D)) :
    (sorted xs).filter p = sorted (xs.filter p) := by
  induction xs with
  | nil => simp [sorted]
  | cons a xs ih =>
    cases h : p a with
    | true =>
      simp only [insert, List.filter_append, List.filter_cons, h, ↓reduceIte, ← ih,
        List.filter_filter, Bool.and_comm]
    | false =>
      obtain ⟨l,r,s,t,_⟩ := List.mergeSort_cons trans total a xs
      rw [List.filter_cons_of_neg (by simp [h]), ← ih]
      unfold sorted
      simp [s,t,h]

def view (a : Note D) := (a.pos,a.path)
def snapshot (xs : List (Note D)) : Dirs D := (sorted xs).map view

def fresh (i : Nat) (notes : List (Nat × D)) : List (Note D) :=
  notes.map fun (rank,path) => ⟨rank,i,path⟩

def replace (i : Nat) (xs : List (Note D)) (notes : List (Nat × D)) :=
  xs.filter (fun x => x.pos != i) ++ fresh i notes

def splice (i : Nat) (ds : Dirs D) (notes : List (Nat × D)) : Dirs D :=
  ds.filter (fun d => d.1 < i) ++ snapshot (fresh i notes) ++ ds.filter (fun d => i < d.1)

private theorem partition (i : Nat) (xs : List (Note D))
    (h : xs.Pairwise (fun a b => le a b)) :
    xs = xs.filter (fun a => a.pos < i) ++ xs.filter (fun a => a.pos == i) ++
      xs.filter (fun a => i < a.pos) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    have later (b) (hb : b ∈ xs) : a.pos ≤ b.pos := by
      have := head b hb
      simp [le] at this
      omega
    have step := congrArg (List.cons a) (ih tail)
    by_cases lt : a.pos < i
    · simpa [lt, Nat.ne_of_lt lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)] using step
    have low : xs.filter (fun b => b.pos < i) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb => by simp; have := later b hb; omega
    by_cases eq : a.pos = i
    · simpa [eq,low] using step
    have mid : xs.filter (fun b => b.pos == i) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb => by simp; have := later b hb; omega
    simpa [lt,eq,show i < a.pos by omega,low,mid] using step

private theorem here (i : Nat) (notes : List (Nat × D)) (a : Note D)
    (ha : a ∈ fresh i notes) : a.pos = i := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  rfl

/-- Rank erasure loses no information needed by refresh. The old notes
may have been appended in arbitrary order by the speculative pass. -/
theorem refresh (i : Nat) (xs : List (Note D)) (notes : List (Nat × D)) :
    snapshot (replace i xs notes) = splice i (snapshot xs) notes := by
  have outer (p : Nat → Bool) (no : p i = false) :
      (replace i xs notes).filter (fun a => p a.pos) = xs.filter (fun a => p a.pos) := by
    unfold replace
    have drop : (fresh i notes).filter (fun a => p a.pos) = [] :=
      List.filter_eq_nil_iff.mpr (by intro a ha; simp [here i notes a ha,no])
    rw [List.filter_append,drop,List.append_nil,List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases eq : a.pos = i <;> simp [eq,no]
  have middle : (replace i xs notes).filter (fun a => a.pos == i) = fresh i notes := by
    unfold replace
    have keep : (fresh i notes).filter (fun a => a.pos == i) = fresh i notes :=
      List.filter_eq_self.mpr (by intro a ha; simp [here i notes a ha])
    rw [List.filter_append,keep,List.filter_filter]
    simp
  unfold splice snapshot
  rw [partition i _ (ordered (replace i xs notes))]
  simp only [List.map_append,List.filter_map,Function.comp_def,view,retain]
  rw [middle,outer (fun n => decide (n < i)) (by simp),
    outer (fun n => decide (i < n)) (by simp)]
  rfl

/-- The partition_point prefix equals filtering *before* the sort. -/
theorem search (i : Nat) (xs : List (Note D)) :
    earlier i (snapshot xs) =
      (sorted (xs.filter fun a => a.pos < i)).map Note.path := by
  have cut (ys : List (Note D)) (h : ys.Pairwise (fun a b => le a b)) :
      (ys.takeWhile fun a => a.pos < i) = ys.filter (fun a => a.pos < i) := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
      by_cases lt : a.pos < i
      · simp [lt,ih tail]
      have empty : ys.filter (fun b => b.pos < i) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have := head b hb
        simp [le] at this
        simp
        omega
      simp [lt,empty]
  simp only [earlier,snapshot,List.takeWhile_map,List.map_map,Function.comp_def,view]
  exact congrArg (List.map Note.path) ((cut _ (ordered xs)).trans (retain _ xs))

theorem unchanged (i : Nat) (xs : List (Note D)) (notes : List (Nat × D)) :
    earlier i (snapshot (replace i xs notes)) = earlier i (snapshot xs) := by
  have drop : (fresh i notes).filter (fun a => a.pos < i) = [] :=
    List.filter_eq_nil_iff.mpr (by intro a ha; simp [here i notes a ha])
  rw [search,search,replace,List.filter_append,drop,List.append_nil,List.filter_filter]
  congr 2
  apply List.filter_congr
  intro a _
  by_cases eq : a.pos = i <;> simp [eq]

theorem overwrite (i : Nat) (xs : List (Note D)) (first last : List (Nat × D)) :
    replace i (replace i xs first) last = replace i xs last := by
  have drop : (fresh i first).filter (fun a => a.pos != i) = [] :=
    List.filter_eq_nil_iff.mpr (by intro a ha; simp [here i first a ha])
  simp [replace,List.filter_append,drop,List.filter_filter]

#print axioms refresh
#print axioms unchanged
#print axioms overwrite
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable.Snapshot
