import ParLaws
import Evaluate
import Straight

/-! Sorts for `run_ok`: a few elements, with the comparisons that were run on them. -/
open Aeneas Aeneas.Std Result
namespace EvaluateSorts
variable {T : Type}

/-- What `cmp` says about `x` and each of the others. -/
def Row (cmp : T → T → Result Ordering) (x : T) : List T → List Ordering → Prop
  | [], [] => True
  | y :: ys, o :: os => cmp x y = ok o ∧ Row cmp x ys os
  | _, _ => False

def Table (cmp : T → T → Result Ordering) (ys : List T) : List T → List (List Ordering) → Prop
  | [], [] => True
  | x :: xs, r :: rs => Row cmp x ys r ∧ Table cmp ys xs rs
  | _, _ => False

def less (t : List (List Ordering)) (i j : Nat) : Bool := (t.getD i []).getD j .eq == .lt

theorem Row.get {cmp : T → T → Result Ordering} {x : T} : ∀ {ys : List T} {os : List Ordering}, Row cmp x ys os → ∀ j (h : j < ys.length),
    cmp x ys[j] = ok (os.getD j .eq)
  | y :: ys, o :: os, h, 0, _ => by simpa using h.1
  | y :: ys, o :: os, h, j+1, lt => by simpa using h.2.get j (by simpa using lt)

theorem Table.get {cmp : T → T → Result Ordering} {ys : List T} : ∀ {xs : List T} {t : List (List Ordering)}, Table cmp ys xs t →
    ∀ i (h : i < xs.length) j (k : j < ys.length), cmp xs[i] ys[j] = ok ((t.getD i []).getD j .eq)
  | x :: xs, r :: rs, h, 0, _, j, k => by simpa using h.1.get j k
  | x :: xs, r :: rs, h, i+1, lt, j, k => by simpa using h.2.get i (by simpa using lt) j k

/-- The comparisons put the places of the list in an order, without ties. -/
def Lawful (t : List (List Ordering)) (n : Nat) : Prop :=
  (∀ i j : Fin n, less t i j = false → less t j i = false → i = j) ∧ (∀ i j : Fin n, less t i j = true → less t j i = false) ∧ ∀ i j k : Fin n, less t j i = false → less t k j = false → less t k i = false
instance {t n} : Decidable (Lawful t n) := by unfold Lawful; infer_instance

def places (t : List (List Ordering)) (n : Nat) : List (Fin n) := (List.finRange n).insertionSort fun a b => less t b a = false

open Classical in
theorem ordered {cmp : T → T → Result Ordering} {s : Slice T} {xs : List T} (is : s.val = xs) (t : List (List Ordering)) (runs : Table cmp xs xs t)
    (lawful : Lawful t xs.length) : bald_par.sort.Order cmp s.val fun a b => decide (cmp a b = ok .lt) := by
  let below (a b : T) : Bool := decide (cmp a b = ok .lt)
  have tells (i j : Fin xs.length) : below (xs.get i) (xs.get j) = less t i j := by
    simp only [below,List.get_eq_getElem,runs.get i i.isLt j j.isLt,ok.injEq,less]
    rw [Bool.eq_iff_iff]; simp
  show bald_par.sort.Order cmp s.val below
  rw [is]
  refine ⟨fun a ha b hb => ?_,fun a ha b hb => ?_,fun a ha b hb c hc => ?_⟩
  · obtain ⟨i,rfl⟩ := List.get_of_mem ha
    obtain ⟨j,rfl⟩ := List.get_of_mem hb
    exact ⟨_,runs.get i i.isLt j j.isLt,by rw [tells]; simp [less]⟩
  · obtain ⟨i,rfl⟩ := List.get_of_mem ha
    obtain ⟨j,rfl⟩ := List.get_of_mem hb
    rw [tells,tells]; exact lawful.2.1 i j
  · obtain ⟨i,rfl⟩ := List.get_of_mem ha
    obtain ⟨j,rfl⟩ := List.get_of_mem hb
    obtain ⟨k,rfl⟩ := List.get_of_mem hc
    rw [tells,tells,tells]; exact lawful.2.2 i j k

theorem stable_ok {cmp : T → T → Result Ordering} {s : Slice T} {xs : List T} (is : s.val = xs) (t : List (List Ordering)) (runs : Table cmp xs xs t)
    (lawful : Lawful t xs.length) :
    bald_par.sort.stable cmp s = ok (.from ((places t xs.length).map xs.get) (by
      have := s.property; simpa [places,is] using this)) := by
  classical
  let below (a b : T) : Bool := decide (cmp a b = ok .lt)
  have tells (i j : Fin xs.length) : below (xs.get i) (xs.get j) = less t i j := by
    simp only [below,List.get_eq_getElem,runs.get i i.isLt j j.isLt,ok.injEq,less]
    rw [Bool.eq_iff_iff]; simp
  have order : bald_par.sort.Order cmp s.val below := ordered is t runs lawful
  obtain ⟨out,run,val⟩ := ParLaws.stable_ok order
  rw [run,ok.injEq]
  apply Slice.ext
  rw [Slice.from_val,val,is]
  let le (a b : Fin xs.length) : Prop := less t b a = false
  have : Std.Total le := ⟨fun a b => by
    cases h : less t b a with
    | false => exact .inl h
    | true => exact .inr (lawful.2.1 _ _ h)⟩
  have : IsTrans _ le := ⟨fun a b c one two => lawful.2.2 a b c one two⟩
  have : Std.Antisymm le := ⟨fun a b one two => lawful.1 a b two one⟩
  have sorted := List.mergeSort_eq_insertionSort (r := le) (List.finRange xs.length)
  conv_lhs => rw [← List.map_get_finRange xs]
  rw [← List.map_mergeSort (r := fun a b => decide (le a b)) (fun a _ b _ => by
    rw [tells]; simp only [le]; cases less t b a <;> rfl),sorted]
  rfl

/-- **The same without the promise about ties,** of which there are none. -/
theorem unstable_ok {cmp : T → T → Result Ordering} {s : Slice T} {xs : List T} (is : s.val = xs) (t : List (List Ordering)) (runs : Table cmp xs xs t)
    (lawful : Lawful t xs.length) :
    bald_par.sort.unstable cmp s = ok (.from ((places t xs.length).map xs.get) (by
      have := s.property; simpa [places,is] using this)) := by
  classical
  let below (a b : T) : Bool := decide (cmp a b = ok .lt)
  have order : bald_par.sort.Order cmp s.val below := ordered is t runs lawful
  obtain ⟨one,run,perm,sorted⟩ := ParLaws.unstable_ok order
  obtain ⟨two,run',is'⟩ := ParLaws.stable_ok order
  have known := (stable_ok is t runs lawful).symm.trans run'
  rw [ok.injEq] at known
  rw [run,known,ok.injEq]
  apply Slice.ext
  have perm' : two.val.Perm s.val := is' ▸ List.mergeSort_perm _ _
  have sorted' : two.val.Pairwise fun a b => below b a = false := by
    rw [is']
    exact ParLaws.mergeSort_ordered order.2.1 order.2.2
  refine (perm.trans perm'.symm).eq_of_pairwise (fun a b ha hb one two => ?_) sorted sorted'
  have ha := perm.subset ha
  have hb := perm'.subset hb
  rw [is] at ha hb
  obtain ⟨i,rfl⟩ := List.get_of_mem ha
  obtain ⟨j,rfl⟩ := List.get_of_mem hb
  have tells (i j : Fin xs.length) : below (xs.get i) (xs.get j) = less t i j := by
    simp only [below,List.get_eq_getElem,runs.get i i.isLt j j.isLt,ok.injEq,less]
    rw [Bool.eq_iff_iff]; simp
  rw [tells] at one two
  rw [lawful.1 i j two one]

/-- **The sort of the standard library**, whose order must be known for the whole type. `out` is what it gives if it has the same elements in strict order. -/
theorem builtin_ok {ord : core.cmp.Ord T} {below : T → T → Bool} (lawful : core.slice.Slice.SortOrder ord below) {s : Slice T} {out : List T} (perm : out.Perm s.val)
    (down : out.Pairwise fun a b => below a b = true) :
    core.slice.Slice.sort_unstable ord s = ok (.from out (by rw [perm.length_eq]; exact s.property)) := by
  obtain ⟨got,run,same,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec ord s below lawful)
  rw [run,ok.injEq]
  apply Slice.ext
  rw [Slice.from_val]
  refine (same.trans perm.symm).eq_of_pairwise (fun a b ha hb one two => ?_) sorted (down.imp fun h => lawful.2.1 _ _ h)
  have ha := (same.trans perm.symm).subset ha
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j,lt',rfl⟩ := List.getElem_of_mem hb
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · rw [List.pairwise_iff_getElem.mp down i j lt lt' h] at two; cases two
  · rfl
  · rw [List.pairwise_iff_getElem.mp down j i lt' lt h] at one; cases one

def Every (q : List T → Prop) : List (List T) → Prop
  | [] => True
  | x :: rest => q x ∧ Every q rest

theorem Every.get {q : List T → Prop} : ∀ {all : List (List T)}, Every q all → ∀ x ∈ all, q x
  | y :: rest, h, x, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact h.2.get x mem

/-- **What holds for all orders of a list holds for the one that nobody knows.** The model leaves open in which order a loop goes through a map. -/
theorem all_orders (l : List T) {p : Prop} (h : Every (fun x => (core.slice.Slice.ties l).val = x → p) l.permutations') : p :=
  h.get _ (List.mem_permutations'.mpr (core.slice.Slice.ties l).property) rfl

end EvaluateSorts
