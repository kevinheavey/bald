import LinkKeyWindow

/-! One aligned range per shard. The archive supplies only the widths.
The starts, presence bytes, unkeyed rows and zero-filled output buffers
come from a single walk in shard order. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 2800000

abbrev Widths := List Std.Usize
def extent (ns : Widths) := (ns.map (·.val)).sum
def boundary (ns : Widths) (i : Nat) := extent (ns.take i)

def extrasAt (qs : List Label) (i : Nat) : List Stamp :=
  qs.filterMap fun q => match q.symbol with
    | .key _ => none
    | .extra s => if q.shard = i then some s else none

theorem extra_at {qs : List Label} {i : Nat} {s : Stamp} :
    s ∈ extrasAt qs i ↔ ⟨i,.extra s⟩ ∈ qs := by
  rw [extrasAt,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,x⟩,h,keep⟩
    cases x with
    | key => contradiction
    | extra v =>
      simp only at keep
      split at keep
      · rename_i eq
        cases eq
        cases Option.some.inj keep
        exact h
      · contradiction
  · exact fun h => ⟨_,h,by simp⟩

def makeWork (xs : List Std.U8) (qs : List Label) (idx start : Nat) (n : Std.Usize) : Work :=
  ⟨⟨start,groupsAt xs start n,extrasAt qs idx⟩,
   .from (List.replicate n.val 0#u32) (by simp; scalar_tac),
   .from (List.replicate n.val 0#u64) (by simp; scalar_tac)⟩

def divide (xs : List Std.U8) (qs : List Label) : Nat → Nat → Widths → List Work
  | _, _, [] => []
  | i, start, n::ns => makeWork xs qs i start n :: divide xs qs (i+1) (start+n.val) ns

def plan (xs : List Std.U8) (qs : List Label) := divide xs qs 0 0

theorem dimensions (xs : List Std.U8) (qs : List Label) (i start : Nat) (ns : Widths) :
    (divide xs qs i start ns).length = ns.length ∧
    Consecutive start ((divide xs qs i start ns).map Work.shard) ∧
    wordCount ((divide xs qs i start ns).map Work.shard) = extent ns := by
  induction ns generalizing i start with
  | nil => exact ⟨rfl,trivial,rfl⟩
  | cons n ns ih =>
    obtain ⟨len,ok,size⟩ := ih (i+1) (start+n.val)
    rw [divide,List.length_cons,len,List.map_cons,Consecutive]
    refine ⟨rfl,⟨rfl,?_⟩,?_⟩
    · simpa only [makeWork,groups_length] using ok
    · rw [wordCount,List.map_cons,List.sum_cons,makeWork]
      simp only [groups_length]
      unfold wordCount at size
      rw [size]
      simp [extent]

private theorem divide_at (xs : List Std.U8) (qs : List Label) (idx start : Nat) {ns : Widths}
    {i : Nat} {n : Std.Usize} (h : ns[i]? = some n) :
    (divide xs qs idx start ns)[i]? = some (makeWork xs qs (idx+i) (start+boundary ns i) n) := by
  induction ns generalizing i idx start with
  | nil => simp at h
  | cons m ns ih =>
    cases i with
    | zero =>
      simp at h
      subst n
      simp [divide,boundary,extent]
    | succ i =>
      rw [divide,List.getElem?_cons_succ,ih _ _ (show ns[i]? = some n from h)]
      have eq : boundary (m::ns) (i+1) = m.val + boundary ns i := by simp [boundary,extent]
      rw [eq, Nat.add_assoc start, Nat.add_assoc idx, Nat.add_comm 1 i]

theorem plan_at (xs : List Std.U8) (qs : List Label) (ns : Widths) (i : Nat) :
    (plan xs qs ns)[i]? = ns[i]?.map (makeWork xs qs i (boundary ns i)) := by
  cases h : ns[i]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp h
    rw [List.getElem?_eq_none (by rw [plan,(dimensions ..).1]; exact bound)]
    rfl
  | some n => simpa [plan] using divide_at xs qs 0 0 h

end LinkReference.Keys
