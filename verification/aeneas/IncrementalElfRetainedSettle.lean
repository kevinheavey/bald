import IncrementalElfRetained
import SettledObjects

/-! The work list in the general liveness path. In the absence of GC,
all eligible sections of replaced and added objects seed the rounds.
We need only bounds on the local callback and that it marks eligible
seeds. In particular, it need not compute any transitive closure here. -/
open Aeneas Aeneas.Std Result SettledObjects bald_elf_replace_settle
namespace IncrementalElfRetained

variable {T O : Type}

def marked (g : Rules T) (out : List (Option T)) (k i : Nat) : Prop :=
  ∃ state, out[k]? = some (some state) ∧ g.has state i = true

def allowed (t : Tables) (k i : Nat) : Prop :=
  ∃ o, t.batch[k]? = some o ∧ i ∈ o.eligible

/-- Checks against input headers before any round. The local callback
need only respect bounds on legal roots. Whole-object requests are
empty in the ordinary liveness path. -/
structure Seeds (t : Tables) (g : Rules T) (seed : List (alloc.vec.Vec Std.Usize)) : Prop where
  length : seed.length = t.batch.length
  all : ∀ k o, t.batch[k]? = some o → ∀ i ∈ o.eligible, i ∈ rootsOf seed k
  marks : ∀ k o, t.batch[k]? = some o → ∀ r i, i ∈ o.eligible → i ∈ r → g.has (g.keep k r) i = true
  initial : ∀ k, ∀ i ∈ rootsOf seed k, allowed t k i
  bounds : ∀ k r, (∀ x ∈ r, allowed t k x) → ∀ i, g.has (g.keep k r) i = true → allowed t k i
  asks : ∀ k i, allowed t k i → ∀ x ∈ g.uses k i, allowed t x.1.val x.2.val
  whole : ∀ k state, g.whole k state = []

theorem settled {t : Tables} {inst : rounds.Objects O T} {obj : O} {g : Rules T}
    (rules : Follows inst obj g) (grows : Grows g)
    {seed : alloc.vec.Vec (alloc.vec.Vec Std.Usize)} {read : alloc.vec.Vec (alloc.vec.Vec Bool)}
    {states out : alloc.vec.Vec (Option T)}
    (start : Seeds t g seed.val)
    (unread : ∀ row ∈ read.val, ∀ mark ∈ row.val, mark = false)
    (empty : ∀ s ∈ states.val, s = none) (size : states.val.length = seed.val.length)
    (ran : rounds.settle inst seed read states obj = ok (.Ok out)) :
    Exact t (marked g out.val) := by
  obtain ⟨len,R,done⟩ := settle_exact rules grows seed read states unread empty size _ ran out rfl
  have legal := done.least (allowed t) ⟨start.bounds,start.asks,by
    intro j r _ x h
    rw [start.whole] at h
    cases h⟩ start.initial
  intro k o get i
  have lt : k < out.val.length := by
    rw [len,start.length]
    exact List.getElem?_eq_some_iff.mp get |>.choose
  have row := done.keeps k lt
  constructor
  · rintro ⟨state,h,bit⟩
    rw [row] at h
    cases h
    obtain ⟨a,h,mem⟩ := start.bounds k _ (legal k) i bit
    rw [get] at h
    cases h
    exact mem
  · intro mem
    exact ⟨_,row,start.marks k o get _ i mem (done.given k i (start.all k o get i mem))⟩

#print axioms settled
end IncrementalElfRetained
