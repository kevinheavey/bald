import DynImportsMir
import DynIncrementalBare

/-! Projection of Requirements::read, require, had, keep and weaken.
The library and version lookup has already selected a key. The input to
read consists of raw Vernaux indices, including any hidden bits. -/
namespace Relr.Dynamic.Incremental

def normalized (t : Table) : Table := t.map fun e => (e.1 % 32768,e.2)

theorem masked (raw : Nat) : Mir.reuse raw = raw % 32768 :=
  Nat.and_two_pow_sub_one_eq_mod raw 15

private theorem scan (t : Table) (n : Nat) (base : 2 ≤ n) :
    (t.map Prod.fst).foldl Mir.scan n = max n (next (normalized t)) := by
  induction t generalizing n with
  | nil => simp [normalized,next,Nat.max_eq_left base]
  | cons e t ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih (Mir.scan n e.1) (Nat.le_trans base (Nat.le_max_left _ _))]
    have mask := masked e.1
    simp only [Mir.scan,normalized, List.map_cons,next,← Nat.max_assoc]
    rw [show e.1 &&& 32767 = e.1 % 32768 from mask]

theorem read_next (t : Table) :
    (t.map Prod.fst).foldl Mir.scan Mir.start = next (normalized t) := by
  rw [scan _ _ (by decide)]
  apply Nat.max_eq_right
  generalize normalized t = xs
  induction xs with
  | nil => exact Nat.le_refl 2
  | cons e xs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- Follow the normal return or the version-index exhaustion branch.
The table order here is logical allocation order, independent of the
provider grouping used during serialization. -/
def appendKey (t : Table) (k : Key) : Option Table :=
  if k ∈ keys t then some t else
    (Mir.allocate (next t)).map fun e => t ++ [(e.1,k)]

def reserve : Table → List Key → Option Table
  | t, [] => some t
  | t, k :: ks => (appendKey t k).bind fun u => reserve u ks

theorem exhausted (t : Table) (k : Key) :
    appendKey t k = none ↔ k ∉ keys t ∧ 32768 ≤ next t + 1 := by
  simp only [appendKey,Mir.allocate]
  split
  · simp_all
  · split <;> simp_all <;> omega

theorem reserve_exact (t u : Table) (ks : List Key) (h : reserve t ks = some u) :
    u = extend t ks := by
  induction ks generalizing t with
  | nil => exact (Option.some.inj h).symm
  | cons k ks ih =>
    have step : ∀ v, appendKey t k = some v → v = require t k := by
      intro v
      simp only [appendKey,require,Mir.allocate]
      split
      · exact fun h => (Option.some.inj h).symm
      · split <;> simp <;> exact Eq.symm
    rw [reserve] at h
    cases hv : appendKey t k with
    | none => simp [hv] at h
    | some v =>
      rw [hv] at h
      exact (ih v h).trans (by rw [step v hv]; rfl)

private theorem advanced (t : Table) (e : Nat × Key) :
    next (t ++ [e]) = max (next t) (e.1 + 1) := by
  induction t with
  | nil => simp [next,Nat.max_comm]
  | cons a t ih => simp [next,ih,Nat.max_assoc]

private theorem monotone (t : Table) (ks : List Key) : next t ≤ next (extend t ks) := by
  induction ks generalizing t with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    apply Nat.le_trans _ (ih (require t k))
    unfold require
    split
    · exact Nat.le_refl _
    · rw [advanced]; exact Nat.le_max_left _ _

/-- Every accepted fast publication has room for each checked allocation,
including requirements that are pruned after the final allocation. -/
theorem reserve_fast {p : Image} {r : Revision} (ok : fast p r) :
    ∃ t, reserve p.table r.keys = some t ∧
      t.filter (fun e => decide (e.2 ∈ r.keys)) = (publish p r).table := by
  rw [publish,ite_eq_left ok]
  have top : next (extend p.table r.keys) < 32768 :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2
  refine ⟨extend p.table r.keys,?_,rfl⟩
  generalize p.table = t, r.keys = ks at top ⊢
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    have step : appendKey t k = some (require t k) := by
      have lt : next (require t k) < 32768 := Nat.lt_of_le_of_lt (monotone (require t k) ks) top
      by_cases h : k ∈ keys t
      · simp [appendKey,require,h]
      · rw [require,ite_eq_right h,advanced] at lt
        have lim : next t + 1 < 32768 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) lt
        simp [appendKey,require,h,Mir.allocate,lim]
    rw [reserve,step]
    exact ih (require t k) top

theorem retain (p : Image) (had used : List Nat) (x : Bare.Entry) :
    x ∈ Bare.keep p.table had used ↔
      x ∈ p.table ∧ Mir.keep (used.contains x.1) (Mir.bare (had.contains x.1)) := by
  rw [Bare.keep_exact]
  by_cases h : x.1 ∈ used <;> simp [Mir.keep,Mir.bare,h]

def flag (required : Bool) : BitVec 16 := if required then 0 else 2

theorem flag_exact (old had strong : Bool) :
    Mir.flags (flag old) (Mir.bare had) strong = flag (if had then strong else old) := by
  cases old <;> cases had <;> cases strong <;> decide

theorem weaken (p : Image) (v : Valid p.table) (had used strong : List Nat)
    (x : Bare.Entry) (h : x ∈ Bare.keep p.table had used) :
    Mir.flags (flag (p.must.contains x.1)) (Mir.bare (had.contains x.1)) (strong.contains x.1) =
      flag ((Bare.weaken p had used strong).contains x.1) := by
  rw [flag_exact]
  congr 1
  apply Bool.eq_iff_iff.mpr
  by_cases hx : x.1 ∈ had <;> simp [Bare.weaken_exact v h,hx]

end Relr.Dynamic.Incremental
