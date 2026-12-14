import RelrHistory

/-!
A certificate for images that contain both implicit RELR and explicit
symbol-free relative RELA relocations. The source provides the intended
fields. The loader sees a sequence of actions and the *initial* mapped
words. In particular it reads an implicit addend at application time.
-/
namespace Relr.Mixed

open History

inductive Kind where
  | fixed
  | explicit
  | implicit
  deriving DecidableEq, Repr

structure Field where
  site : Nat
  kind : Kind
  addend : Nat
  deriving DecidableEq, Repr

structure Action where
  site : Nat
  explicitValue : Option Nat
  deriving DecidableEq, Repr

def actions (w : Nat) (be : Bool) (wire : List Nat) (rela : List (Nat × Nat)) : List Action :=
  (readWire w be wire).map (fun p => ⟨p, none⟩) ++ rela.map (fun r => ⟨r.1, some r.2⟩)

def expected : List Field → List Action
  | [] => []
  | f :: fs => match f.kind with
    | .fixed => expected fs
    | .implicit => ⟨f.site, none⟩ :: expected fs
    | .explicit => ⟨f.site, some f.addend⟩ :: expected fs

def eval (w bias : Nat) (m : Memory) (a : Action) : Memory :=
  fun p => if p = a.site then (a.explicitValue.getD (m p) + bias) % modulus w else m p

def intended (w bias : Nat) (f : Field) :=
  if f.kind = .fixed then f.addend else (f.addend + bias) % modulus w

def visits (ops : List Action) (p : Nat) := (ops.map Action.site).count p

def separated (w : Nat) : List Field → Bool
  | x :: y :: rest => decide (x.site + w ≤ y.site) && separated w (y :: rest)
  | _ => true

def sourceOk (w : Nat) (read : Nat → Option Nat) (f : Field) : Bool :=
  decide (f.addend < modulus w ∧ f.site + w ≤ modulus w) &&
    match read f.site with
    | none => false
    | some word => decide (f.kind = .explicit ∨ word = f.addend)

def ordered (ops : List Action) := ops.mergeSort fun a b => decide (a.site ≤ b.site)

/-- The manifest is in address order. Either physical table may be in
any order. Sorting compares action identity including explicit addends. -/
def check (w : Nat) (read : Nat → Option Nat) (fs : List Field) (ops : List Action) : Bool :=
  separated w fs && fs.all (sourceOk w read) && decide (ordered ops = expected fs)

theorem intervals (w : Nat) (fs : List Field) (ok : separated w fs) :
    fs.Pairwise (fun x y => x.site + w ≤ y.site) := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [separated, Bool.and_eq_true, decide_eq_true_eq] at ok
      have tail := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ok.1
      have := (List.pairwise_cons.mp tail).1 z hz
      omega

private theorem absent (p : Nat) (fs : List Field) (h : ∀ f ∈ fs, f.site ≠ p) :
    p ∉ (expected fs).map Action.site := by
  induction fs with
  | nil => simp [expected]
  | cons x xs ih =>
    have a := Ne.symm (h x (by simp))
    have b := ih (fun f hf => h f (by simp [hf]))
    cases e : x.kind <;> simp [expected, e, a, b]

theorem unique (w : Nat) (hw : 0 < w) (fs : List Field)
    (h : fs.Pairwise (fun x y => x.site + w ≤ y.site)) :
    ((expected fs).map Action.site).Nodup := by
  induction fs with
  | nil => simp [expected]
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
    have a := absent x.site xs (fun f hf => by have := first f hf; omega)
    cases e : x.kind <;> simp [expected, e, a, ih rest]

private theorem lookup (w : Nat) (hw : 0 < w) (fs : List Field)
    (h : fs.Pairwise (fun x y => x.site + w ≤ y.site)) (f : Field) (hf : f ∈ fs) :
    match f.kind with
    | .fixed => f.site ∉ (expected fs).map Action.site
    | .implicit => Action.mk f.site none ∈ expected fs
    | .explicit => Action.mk f.site (some f.addend) ∈ expected fs := by
  induction fs with
  | nil => simp at hf
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hf with rfl | hf
    · have a := absent f.site xs (fun y hy => by have := first y hy; omega)
      cases e : f.kind <;> simp [expected, e, a]
    · have a : f.site ≠ x.site := by have := first f hf; omega
      have b := ih rest hf
      cases e : f.kind <;> cases d : x.kind <;> simp [e, d, expected, a] at b ⊢ <;> first | exact b | simp [b, a]

private theorem no_visit (w bias p : Nat) (ops : List Action) (m : Memory)
    (h : p ∉ ops.map Action.site) :
    visits ops p = 0 ∧ ops.foldl (eval w bias) m p = m p := by
  induction ops generalizing m with
  | nil => simp [visits]
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨a,b⟩ := ih (eval w bias m x) h.2
    simp only [visits] at a
    simp [visits, List.count_cons, h.1, Ne.symm h.1, a, b, eval]

private theorem one_visit (w bias : Nat) (ops : List Action) (m : Memory) (a : Action)
    (distinct : (ops.map Action.site).Nodup) (h : a ∈ ops) :
    visits ops a.site = 1 ∧ ops.foldl (eval w bias) m a.site =
      (a.explicitValue.getD (m a.site) + bias) % modulus w := by
  induction ops generalizing m with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨c,v⟩ := no_visit w bias a.site xs (eval w bias m a) miss
      simp only [visits] at c
      simp [visits, List.count_cons, c, v, eval]
    · have ne : a.site ≠ x.site := by
        intro same
        exact miss (List.mem_map.mpr ⟨a, h, same⟩)
      obtain ⟨c,v⟩ := ih (eval w bias m x) tail h
      simp only [visits] at c
      simp [visits, List.count_cons, c, v, eval, ne, Ne.symm ne]

def Exact (w bias : Nat) (read : Nat → Option Nat) (fs : List Field) (ops : List Action) : Prop :=
  let m := fun p => (read p).getD 0
  let loaded := ops.foldl (eval w bias) m
  (∀ f ∈ fs, (read f.site).isSome ∧
    visits ops f.site = (if f.kind = .fixed then 0 else 1) ∧ loaded f.site = intended w bias f) ∧
  (∀ p, (∀ f ∈ fs, f.site ≠ p) → visits ops p = 0 ∧ loaded p = m p)

theorem permutation (w : Nat) (read : Nat → Option Nat) (fs : List Field) (ops : List Action)
    (ok : check w read fs ops) : ops.Perm (expected fs) := by
  have eq := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2
  rw [← eq]
  exact (List.mergeSort_perm _ _).symm

/-- All declared fields, all other addresses and all biases, including
zero. Any interleaving of the two tables gives the same result. -/
theorem exact (w : Nat) (hw : 0 < w) (read : Nat → Option Nat) (fs : List Field)
    (ops : List Action) (ok : check w read fs ops) (bias : Nat) (schedule : List Action)
    (perm : schedule.Perm ops) : Exact w bias read fs schedule := by
  have same := perm.trans (permutation w read fs ops ok)
  have mapped := same.map Action.site
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  have sep := intervals w fs ok.1.1
  have distinct := mapped.nodup_iff.mpr (unique w hw fs sep)
  let m := fun p => (read p).getD 0
  constructor
  · intro f hf
    have a := lookup w hw fs sep f hf
    have b := (Bool.and_eq_true _ _ |>.mp (ok.1.2 f hf)).2
    cases r : read f.site with
    | none => simp [r] at b
    | some word =>
      simp only [r, decide_eq_true_eq] at b
      have init : m f.site = word := by simp [m, r]
      refine ⟨by simp, ?_⟩
      cases k : f.kind with
      | fixed =>
        simp only [k] at a
        have miss : f.site ∉ schedule.map Action.site := fun h => a (mapped.mem_iff.mp h)
        have val := b.resolve_left (by simp [k])
        have result := no_visit w bias f.site schedule m miss
        rw [init, val] at result
        simpa only [intended, k, if_true] using result
      | implicit =>
        simp only [k] at a
        have val := b.resolve_left (by simp [k])
        have result := one_visit w bias schedule m ⟨f.site, none⟩ distinct (same.mem_iff.mpr a)
        simp only [Option.getD_none, init, val] at result
        simpa [intended, k] using result
      | explicit =>
        simp only [k] at a
        have result := one_visit w bias schedule m ⟨f.site, some f.addend⟩ distinct (same.mem_iff.mpr a)
        simpa [intended, k] using result
  · intro p hp
    exact no_visit w bias p schedule m (fun h => absent p fs hp (mapped.mem_iff.mp h))

end Relr.Mixed
