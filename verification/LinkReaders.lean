import IndexedList
import LinkAdoption
import LinkPrefilter

/-! Direct ET_REL users, in stable file order. Table and symbol ordinals
refer to the decoded population, even after narrowing. Empty metadata,
changed objects and collisions are all permitted. -/
namespace LinkReaders
open LinkClosure LinkResolve

structure Index where
  objects : List Object
  metadata : Nat → List LinkPrefilter.Key
  placed : Nat → Bool
  fingerprint : Nat → LinkPrefilter.Key
  hash : Nat → Nat
  unreadable : List Nat → Bool

/-- A populated cache entry describes the names of that file unless it
is re-placed. This is independent of any particular query or edit. -/
def Coherent (d : Index) :=
  ∀ p ∈ d.objects.indexed, ∀ k ∈ names p.2,
    d.metadata p.1 = [] ∨ d.fingerprint k ∈ d.metadata p.1 ∨ d.placed p.1 = true

def keep (d : Index) (ks : List Nat) (i : Nat) :=
  LinkPrefilter.Mir.named (d.metadata i).isEmpty
    ((d.metadata i).any (ks.map d.fingerprint).contains) (d.placed i)

def rows (d : Index) (ks : List Nat) : List Mir.Row :=
  ((d.objects.indexed.filter fun p => keep d ks p.1).flatMap fun p =>
    (names p.2).indexed.map fun s => (d.hash s.2,p.1,s.1)).mergeSort
      (fun a b => decide (a.1 ≤ b.1))

theorem sorted (d : Index) (ks : List Nat) : Sorted (rows d ks) := by
  unfold Sorted rows
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun a b : Mir.Row => decide (a.1 ≤ b.1))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp; intros; omega)
    ((d.objects.indexed.filter fun p => keep d ks p.1).flatMap fun p =>
      (names p.2).indexed.map fun s => (d.hash s.2,p.1,s.1))

def spelling (d : Index) (i j : Nat) :=
  d.objects[i]?.bind fun o => (names o)[j]?

/-- Project the map keyed by file ordinal after re-reading exact names.
A failed table or name read has no successful answer. -/
def hits (d : Index) (ks : List Nat) :=
  ks.flatMap fun k =>
    (Mir.matching (rows d ks) (d.hash k)).filterMap fun ij =>
      if spelling d ij.1 ij.2 = some k then some ij.1 else none

def select (d : Index) (ks : List Nat) :=
  (List.range d.objects.length).filter (hits d ks).contains

theorem exact_users {d : Index} (ok : Coherent d) (ks : List Nat) (i : Nat) :
    i ∈ select d ks ↔ i ∈ expected d.objects ks := by
  simp only [select, List.mem_filter, List.mem_range, show ∀ xs : List Nat, xs.contains i = true ↔ i ∈ xs from by simp, hits,
    List.mem_flatMap, List.mem_filterMap, expected, List.mem_map, List.any_eq_true]
  constructor
  · rintro ⟨_,k,asked,⟨f,j⟩,_,hit⟩
    change (if spelling d f j = some k then some f else none) = some i at hit
    split at hit
    · rename_i same
      cases hit
      unfold spelling at same
      cases get : d.objects[i]? with
      | none => simp [get] at same
      | some o =>
        simp only [get, Option.bind_some] at same
        exact ⟨(i,o),⟨List.mem_indexed_iff_getElem?.mpr get,k,List.mem_of_getElem? same,
          by simpa using asked⟩,rfl⟩
    · contradiction
  · rintro ⟨⟨f,o⟩,⟨mem,k,used,ask⟩,rfl⟩
    have asked : k ∈ ks := by simpa using ask
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp used
    have kept : keep d ks f := LinkPrefilter.candidate _ _ _ _
      (List.mem_map_of_mem (f := d.fingerprint) asked) (ok _ mem k used)
    have entry : (d.hash k,f,j) ∈ rows d ks := by
      unfold rows
      apply List.mem_mergeSort.mpr
      exact List.mem_flatMap.mpr ⟨(f,o),List.mem_filter.mpr ⟨mem,kept⟩,
        List.mem_map.mpr ⟨(j,k),List.mem_indexed_iff_getElem?.mpr get,rfl⟩⟩
    refine ⟨(List.mem_indexed mem).1,k,asked,(f,j),?_,?_⟩
    · rw [matching_eq (sorted d ks)]
      exact List.mem_map.mpr ⟨(d.hash k,f,j),List.mem_filter.mpr ⟨entry,by simp⟩,rfl⟩
    · have atFile : d.objects[f]? = some o := List.mem_indexed_iff_getElem?.mp mem
      simp [spelling,atFile,get]

/-- The direct shelf may omit all inputs already held whole at the
start. An initially partial input still needs discovery and upgrading. -/
def remaining (d : Index) (o : LinkAdoption.Objects) (ks : List Nat) :=
  (select d ks).filter fun i => !o.whole.contains i

theorem remaining_iff {d : Index} (ok : Coherent d) (o : LinkAdoption.Objects)
    (ks : List Nat) (i : Nat) :
    i ∈ remaining d o ks ↔ i ∈ expected d.objects ks ∧ i ∉ o.whole := by
  simp [remaining,exact_users ok]

def users (d : Index) (o : LinkAdoption.Objects) (ks : List Nat) :=
  if d.unreadable ks then none else some (remaining d o ks)

def service (c : LinkAdoption.Env) (d : Index) (o : LinkAdoption.Objects) :=
  { c with users := users d o }

theorem distinct (c : LinkAdoption.Env) (d : Index) (o : LinkAdoption.Objects) :
    LinkAdoption.Distinct (service c d o) := by
  intro ks us h
  change users d o ks = some us at h
  unfold users at h
  split at h
  · contradiction
  cases h
  exact List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_range))

end LinkReaders

namespace LinkReaders
open LinkAdoption LinkClosure LinkResolve

/-- Connection of a named site to its owner's decoded symbol table. -/
def Uses (d : Index) (i k : Nat) :=
  ∃ p ∈ d.objects.indexed, p.1 = i ∧ k ∈ names p.2

variable {d : Index} {c : Env} {o : Objects} {rs : List Round} {t : State}

private theorem complete {s : State} (coherent : Coherent d)
    (ran : run (service c d o) s rs = some t) {i k : Nat}
    (use : Uses d i k) (prior : k ∈ s.names → i ∈ s.whole)
    (excluded : i ∈ o.whole → i ∈ s.whole) :
    k ∈ t.names → i ∈ t.whole := by
  induction rs generalizing s with
  | nil => cases ran; exact prior
  | cons r rest ih =>
    rw [run] at ran
    cases step : advance (service c d o) s r with
    | none => simp [step] at ran
    | some u =>
      rw [step] at ran
      obtain ⟨_,us,reply,_,whole⟩ := reached step (distinct c d o)
      have held := fun h => (whole i).mpr (.inr (excluded h))
      apply ih ran _ held
      intro asked
      by_cases covered : i ∈ o.whole
      · exact held covered
      change users d o u.names = some us at reply
      unfold users at reply
      split at reply
      · contradiction
      cases reply
      apply (whole i).mpr
      left
      apply (remaining_iff coherent _ _ _).mpr
      obtain ⟨p,mem,id,used⟩ := use
      exact ⟨List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mem,
        List.any_eq_true.mpr ⟨k,used,by simpa using asked⟩⟩,id⟩,covered⟩

/-- Initially the movable set is empty. Each successful round looks
up the union of names and preserves the objects previously covered. -/
theorem readers (coherent : Coherent d)
    (ran : run (service c d o) (initial o) rs = some t)
    {i k : Nat} (use : Uses d i k) (movable : k ∈ t.names) : i ∈ t.whole :=
  complete coherent ran use (by simp [initial]) (fun h => h) movable

/-- A successful retry never forgets a previously whole object. -/
theorem grows {s : State} (ran : run (service c d o) s rs = some t) :
    ∀ i ∈ s.whole, i ∈ t.whole := by
  induction rs generalizing s with
  | nil => cases ran; exact fun _ h => h
  | cons r rest ih =>
    rw [run] at ran
    cases step : advance (service c d o) s r with
    | none => simp [step] at ran
    | some u =>
      rw [step] at ran
      intro i mem
      exact ih ran i (((reached step (distinct c d o)).2.choose_spec.2.2 i).mpr (.inr mem))

theorem promoted {s : State} (ran : run c s rs = some t)
    (inv : ∀ k ∈ s.promotions, k ∈ s.names) : ∀ k ∈ t.promotions, k ∈ t.names := by
  induction rs generalizing s with
  | nil => cases ran; exact inv
  | cons r rest ih =>
    rw [run] at ran
    cases step : advance c s r with
    | none => simp [step] at ran
    | some u =>
      rw [step] at ran
      apply ih ran
      obtain ⟨_,_,_,_,_,_,keys,ps⟩ := advance_exact.mp step
      rw [keys,ps]
      cases r.move <;> simp only [promote, Move.keys, List.mem_append]
      · exact fun k mem => .inl (inv k mem)
      · exact fun k mem => mem.imp (inv k) id

end LinkReaders
