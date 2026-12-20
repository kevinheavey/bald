import IndexedList
import LinkClosure
import LinkPrefilterMir

/-! A non-TLS pinned entry keeps its address or reports the old entry.
Check which addresses still require a user query. Follow the cache
predicate into the exact symbol lookup, keeping original file ordinals. -/
namespace LinkPrefilter
open LinkClosure LinkResolve

theorem pinned (p : Mir.Pin) (alias : Option Mir.Pin) (goes : Bool) (atNew : Nat) :
    Mir.publish (some p) alias goes false atNew =
      if goes then (atNew,some (p.address,if p.shared then 0 else p.room))
      else (p.address,none) := by
  cases goes <;> rfl

theorem pending_exact (moved seen : List Nat) (k : Nat) :
    k ∈ Mir.pending moved seen ↔ k ∈ moved ∧ k ∉ seen := by
  simp [Mir.pending]

theorem settled (moved seen : List Nat) :
    Mir.request moved seen = none ↔ ∀ k ∈ moved, k ∈ seen := by
  have empty : Mir.pending moved seen = [] ↔ ∀ k ∈ moved, k ∈ seen := by
    constructor
    · intro eq k mem
      by_cases h : k ∈ seen
      · exact h
      have bad := (pending_exact moved seen k).mpr ⟨mem,h⟩
      simp [eq] at bad
    · intro all
      cases h : Mir.pending moved seen with
      | nil => rfl
      | cons k rest =>
        have hit := (pending_exact moved seen k).mp (by simp [h])
        exact False.elim (hit.2 (all k hit.1))
  rw [← empty]
  unfold Mir.request
  cases Mir.pending moved seen <;> simp

/-- Every changed public address of a previously pinned name contributes
a retirement. Projecting those retirements into plan.moved and applying
the pending filter cannot silently lose an outstanding request. -/
theorem outstanding (k atNew : Nat) (p : Mir.Pin) (alias : Option Mir.Pin) (goes : Bool)
    (before after seen : List Nat)
    (changed : (Mir.publish (some p) alias goes false atNew).1 ≠ p.address)
    (needed : k ∉ seen) :
    let record := Mir.record k (Mir.publish (some p) alias goes false atNew)
    ∃ names, Mir.request (before ++ record ++ after) seen = some names ∧ k ∈ names := by
  intro record
  let moved := before ++ record ++ after
  have mem : k ∈ moved := by
    rw [pinned] at changed
    cases goes
    · contradiction
    · simp [moved,record,Mir.record,pinned]
  change ∃ names, Mir.request moved seen = some names ∧ k ∈ names
  have found := (pending_exact moved seen k).mpr ⟨mem,needed⟩
  refine ⟨_,?_,found⟩
  unfold Mir.request
  cases h : Mir.pending moved seen with
  | nil => simp [h] at found
  | cons => rfl

private theorem fold_or (xs : List Bool) (a : Bool) :
    xs.foldl (fun seen b => seen || b) a = true ↔ a = true ∨ true ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons,ih]
    cases b <;> simp

theorem keep_exact (own : Bool) (members : List Bool) :
    Mir.keep own members = true ↔ (members = [] ∧ own = true) ∨ true ∈ members := by
  unfold Mir.keep
  split
  · rename_i h
    simp at h
    simp [h]
  · rename_i h
    simp at h
    simp [fold_or,h]

abbrev Key := Nat × Nat × Nat

/-- The hashes may collide. The only requirement for a populated,
unchanged record is that it covers the spelling actually being asked. -/
theorem candidate (metadata wanted : List Key) (placed : Bool) (key : Key)
    (asked : key ∈ wanted)
    (accounted : metadata = [] ∨ key ∈ metadata ∨ placed = true) :
    Mir.named metadata.isEmpty (metadata.any wanted.contains) placed = true := by
  rcases accounted with rfl | mem | rfl
  · rfl
  · have matchKey : metadata.any wanted.contains = true :=
      List.any_eq_true.mpr ⟨key,mem,by simpa using asked⟩
    simp [Mir.named,matchKey]
  · simp [Mir.named]

/-- Newly edited or unrecorded objects can be read directly. A direct
path uses its own record. An archive uses the union over its recorded
members, even if the archive's own row has no metadata. -/
structure Evidence where
  direct : Bool
  own : Bool
  archive : List Bool

def Evidence.keep (r : Evidence) := r.direct || Mir.keep r.own r.archive

def justified (r : Evidence) : Bool :=
  r.direct || (r.archive.isEmpty && r.own) || r.archive.contains true

theorem keep_iff (r : Evidence) : r.keep ↔ justified r := by
  simp only [Evidence.keep,justified,Bool.or_eq_true,Bool.and_eq_true,keep_exact]
  simp [or_assoc]

def queries (e : Edit) (seen : List Nat) :=
  seen ++ (Mir.request (requested e) seen).getD []

theorem query_exact {e : Edit} {seen : List Nat}
    (prior : ∀ k ∈ seen, k ∈ requested e) (k : Nat) :
    k ∈ queries e seen ↔ k ∈ requested e := by
  have eq : (Mir.request (requested e) seen).getD [] = Mir.pending (requested e) seen := by
    unfold Mir.request
    cases Mir.pending (requested e) seen <;> rfl
  rw [queries,eq,List.mem_append,pending_exact]
  constructor
  · exact fun h => h.elim (prior k) And.left
  · intro h
    by_cases mem : k ∈ seen
    · exact .inl mem
    · exact .inr ⟨h,mem⟩

def narrowed (os : List Object) (ks : List Nat) (row : Nat → Evidence) :=
  (os.indexed.filter fun p =>
    (row p.1).keep && (names p.2).any (fun k => ks.contains k)).map Prod.fst

/-- Test coverage against spellings decoded from the actual objects,
independently of the cache's hash function and of the filtered answer. -/
def covered (os : List Object) (ks : List Nat) (row : Nat → Evidence) :=
  os.indexed.all fun p =>
    !(names p.2).any (fun k => ks.contains k) || justified (row p.1)

theorem complete {os : List Object} {e : Edit} {seen users : List Nat} {row : Nat → Evidence}
    (prior : ∀ k ∈ seen, k ∈ requested e)
    (indexedOk : indexed e os)
    (coverage : covered os (requested e) row)
    (observed : users = narrowed os (queries e seen) row) :
    LinkClosure.check e os users := by
  refine (Bool.and_eq_true _ _).mpr ⟨indexedOk,decide_eq_true ?_⟩
  rw [observed,narrowed,expected]
  congr 1
  apply List.filter_congr
  intro p mem
  have cov := List.all_eq_true.mp coverage _ mem
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,keep_iff,List.any_eq_true]
  simp only [Bool.or_eq_true,Bool.not_eq_true'] at cov
  have exactKeys (k : Nat) : (queries e seen).contains k = true ↔
      (requested e).contains k = true := by simpa using query_exact prior k
  simp only [exactKeys]
  constructor
  · exact And.right
  · intro hit
    exact ⟨cov.resolve_left (by rw [List.any_eq_true.mpr hit]; decide),hit⟩

/-- A production plan may request more names than the independent
closure, or retain earlier requests that a later round no longer needs.
It suffices that every necessary name is in the plan or already seen. -/
theorem retained {os : List Object} {e : Edit} {seen plan users changed : List Nat}
    {row : Nat → Evidence} {a : LinkPlan.Site}
    (planned : ∀ k ∈ requested e, k ∈ plan ∨ k ∈ seen)
    (indexedOk : indexed e os)
    (coverage : covered os (requested e) row)
    (observed : users = narrowed os (seen ++ (Mir.request plan seen).getD []) row)
    (mem : a ∈ liveSites e.next) (skip : owner a ∉ adopt e changed users) :
    a ∈ liveSites e.prior ∧
    LinkPlan.place e.after (LinkPlan.oracle e.next.input) a =
      LinkPlan.place e.before (LinkPlan.oracle e.prior.input) a := by
  have asked (k : Nat) (need : k ∈ requested e) :
      k ∈ seen ++ (Mir.request plan seen).getD [] := by
    rw [List.mem_append]
    by_cases hit : k ∈ seen
    · exact .inl hit
    · right
      have h := (pending_exact plan seen k).mpr ⟨(planned k need).resolve_right hit,hit⟩
      unfold Mir.request
      cases p : Mir.pending plan seen with
      | nil => simp [p] at h
      | cons => rw [p] at h; exact h
  have sub (i : Nat) (hi : i ∈ expected os (requested e)) : i ∈ users := by
    obtain ⟨p,found,id⟩ := List.mem_map.mp hi
    obtain ⟨present,test⟩ := List.mem_filter.mp found
    have cov := List.all_eq_true.mp coverage _ present
    simp only [test,Bool.not_true,Bool.false_or] at cov
    obtain ⟨k,sym,req⟩ := List.any_eq_true.mp test
    rw [observed,narrowed]
    refine List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨present,?_⟩,id⟩
    exact (Bool.and_eq_true _ _).mpr ⟨(keep_iff _).mpr cov,
      List.any_eq_true.mpr ⟨k,sym,by simpa using asked k (by simpa using req)⟩⟩
  have ok : LinkClosure.check e os (expected os (requested e)) := by
    simp [LinkClosure.check,indexedOk]
  apply LinkClosure.retained (changed := changed) ok mem
  simp only [adopt,List.mem_append,not_or] at skip ⊢
  exact ⟨⟨skip.1.1,fun h => skip.1.2 (sub _ h)⟩,skip.2⟩

end LinkPrefilter
