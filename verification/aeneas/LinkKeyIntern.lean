import LinkKeyExtra

/-! Model the shard's hash table by its entries in insertion order.
A probe selects a matching entry or establishes that none matches.
The bucket layout and the hash table implementation are abstract. -/
open Aeneas Aeneas.Std Result KeyNumbers KeyNumbers.bald_resolve_names
namespace LinkReference.Keys.Extra
set_option maxHeartbeats 3000000

def entries : Nat → List Stamp → List ShardEntry
  | _, [] => []
  | n, s :: ss => entry s n :: entries (n+1) ss

def search (q : Stamp) : List ShardEntry → Result (Option ShardEntry)
  | [] => ok none
  | e :: es => do
    let hit ← probes e q
    if hit then ok (some e) else search q es

theorem search_ok (base : Nat) (ss : List Stamp) (q : Stamp) :
    search q (entries base ss) =
      ok (if q ∈ ss then some (entry q (base + ss.idxOf q)) else none) := by
  induction ss generalizing base with
  | nil => simp [entries,search]
  | cons s ss ih =>
    by_cases same : s = q
    · subst s
      simp [entries,search,probes_ok]
    · have shift : base + 1 + ss.idxOf q = base + (ss.idxOf q + 1) := by omega
      simp [entries,search,probes_ok,same,Ne.symm same,ih,shift]

theorem snoc (base : Nat) (ss : List Stamp) (q : Stamp) :
    entries base (ss ++ [q]) = entries base ss ++ [entry q (base + ss.length)] := by
  induction ss generalizing base with
  | nil => simp [entries]
  | cons s ss ih =>
    have shift : base + 1 + ss.length = base + (ss.length + 1) := by omega
    simp [entries,ih,shift]

abbrev State := Std.U32 × List ShardEntry

def table (keyed : Std.U32) (ss : List Stamp) : State :=
  (narrow ss.length,entries keyed.val ss)

def appendNew (ss : List Stamp) (q : Stamp) :=
  if q ∈ ss then ss else ss ++ [q]

def assigned (keyed : Std.U32) (ss : List Stamp) (q : Stamp) :=
  entry q (keyed.val + ss.idxOf q)

def intern (keyed : Std.U32) (st : State) (q : Stamp) : Result (ShardEntry × State) := do
  let found ← search q st.2
  match found with
  | some e => ok (e,st)
  | none =>
    let (e,count) ← fresh_entry keyed st.1 q.confirm q.length
    ok (e,count,st.2 ++ [e])

theorem intern_ok (keyed : Std.U32) (ss : List Stamp) (q : Stamp)
    (room : keyed.val + (appendNew ss q).length < 2^32) :
    intern keyed (table keyed ss) q =
      ok (assigned keyed (appendNew ss q) q,table keyed (appendNew ss q)) := by
  unfold intern table
  simp only [search_ok,bind_ok]
  by_cases hit : q ∈ ss
  · simp [appendNew,hit,assigned]
  · rw [appendNew,ite_eq_right hit,List.length_append,List.length_singleton,← Nat.add_assoc] at room
    simp [appendNew,hit,fresh_ok _ _ _ room,snoc,assigned,List.idxOf_append]

end LinkReference.Keys.Extra
