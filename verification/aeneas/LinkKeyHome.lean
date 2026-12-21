import LinkKeyPlan

/-! Adjacent archive ranges may be empty. A one-based key still belongs
to at most one range. Its local position is the marked byte minus the
number of bytes owned by earlier shards. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 2600000

def InRange (start : Nat) (count : Std.Usize) (k : Std.U32) : Prop :=
  start * 64 < k.val ∧ k.val ≤ (start + count.val) * 64

def Home (ns : Widths) (q : Label) : Prop :=
  ∃ count, ns[q.shard]? = some count ∧ match q.symbol with
    | .key k => InRange (boundary ns q.shard) count k
    | .extra _ => True

variable {ns : Widths} {i j : Nat} {n : Std.Usize} {k : Std.U32}

theorem boundary_step (hit : ns[i]? = some n) :
    boundary ns (i+1) = boundary ns i + n.val := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [boundary,boundary,List.take_succ_eq_append_getElem lt,eq,extent,extent,
    List.map_append,List.sum_append]
  simp

theorem boundary_le (ns : Widths) (le : i ≤ j) : boundary ns i ≤ boundary ns j := by
  have split : ns.take j = ns.take i ++ (ns.drop i).take (j-i) := by
    rw [← List.take_add,Nat.add_sub_of_le le]
  rw [boundary,boundary,split,extent,extent,List.map_append,List.sum_append]
  omega

theorem within_table (hit : ns[i]? = some n) : boundary ns i + n.val ≤ extent ns := by
  rw [← boundary_step hit]
  have h := boundary_le ns (show i+1 ≤ ns.length from (List.getElem?_eq_some_iff.mp hit).1)
  rwa [show boundary ns ns.length = extent ns by simp [boundary]] at h

private theorem apart (left : Home ns ⟨i,.key k⟩) (right : Home ns ⟨j,.key k⟩)
    (lt : i < j) : False := by
  obtain ⟨u,first,a⟩ := left
  obtain ⟨v,_,b⟩ := right
  have bound := boundary_le ns (show i+1 ≤ j from lt)
  rw [boundary_step first] at bound
  change boundary ns i + u.val ≤ boundary ns j at bound
  have high : k.val ≤ (boundary ns i + u.val)*64 := a.2
  have low : boundary ns j * 64 < k.val := b.1
  omega

theorem same_home (left : Home ns ⟨i,.key k⟩) (right : Home ns ⟨j,.key k⟩) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (apart left right lt)
  · exact eq
  · exact False.elim (apart right left gt)

variable {qs : List Label} {xs : List Std.U8} {is : List Nat}

theorem keyed_at (order : is.Perm (touched qs)) (run : Marks is (List.replicate n.val 0#u8) xs)
    (i start : Nat) (count : Std.Usize) (k : Std.U32) :
    (makeWork xs qs i start count).shard.Occurs (.key k) ↔
      k.val < 2^31 ∧ InRange start count k ∧ k.val-1 ∈ touched qs := by
  simp only [makeWork,Shard.Occurs,Covers,cell_length,groups_length,wide,slot,InRange,Nat.add_mul]
  by_cases low : start*64 < k.val
  · by_cases high : k.val ≤ start*64 + count.val*64
    · rw [present_at order run (by omega), Nat.add_sub_of_le (show start*64 ≤ k.val-1 by omega)]
    · simp [high]
  · simp [low]

end LinkReference.Keys
