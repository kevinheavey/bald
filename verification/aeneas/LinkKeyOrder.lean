import LinkKeyIntern

/-! The first occurrence order of each name determines its final index.
In particular, every number handed to an earlier file remains valid
after all the later insertions. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_names
namespace LinkReference.Keys.Extra
set_option maxHeartbeats 3000000

def order (ss xs : List Stamp) := xs.foldl appendNew ss

theorem append_mem (ss : List Stamp) (s q : Stamp) :
    q ∈ appendNew ss s ↔ q ∈ ss ∨ q = s := by
  unfold appendNew
  split
  · rename_i hit
    exact ⟨.inl,fun h => h.elim id (fun eq => eq ▸ hit)⟩
  · simp

theorem member (ss xs : List Stamp) (q : Stamp) :
    q ∈ order ss xs ↔ q ∈ ss ∨ q ∈ xs := by
  induction xs generalizing ss with
  | nil => simp [order]
  | cons x xs ih =>
    change q ∈ order (appendNew ss x) xs ↔ _
    rw [ih,append_mem,List.mem_cons,or_assoc]

theorem unique (xs : List Stamp) {ss : List Stamp} (nodup : ss.Nodup) : (order ss xs).Nodup := by
  induction xs generalizing ss with
  | nil => exact nodup
  | cons x xs ih =>
    apply ih
    unfold appendNew
    split
    · exact nodup
    · rename_i miss
      rw [List.nodup_append]
      refine ⟨nodup,by simp,?_⟩
      intro v mem q one
      have eq := List.mem_singleton.mp one
      subst q
      exact fun eq => miss (eq ▸ mem)

theorem extends_order (ss xs : List Stamp) : ∃ rest, order ss xs = ss ++ rest := by
  induction xs generalizing ss with
  | nil => exact ⟨[],by simp [order]⟩
  | cons x xs ih =>
    obtain ⟨rest,h⟩ := ih (appendNew ss x)
    change ∃ rest, order (appendNew ss x) xs = _
    rw [h,appendNew]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,List.append_assoc ..⟩

theorem stable (ss xs : List Stamp) (q : Stamp) (mem : q ∈ ss) :
    (order ss xs).idxOf q = ss.idxOf q := by
  obtain ⟨rest,h⟩ := extends_order ss xs
  rw [h,List.idxOf_append,ite_eq_left mem]

def scan (keyed : Std.U32) : State → List Stamp → Result (List ShardEntry × State)
  | st, [] => ok ([],st)
  | st, q :: qs => do
    let first ← intern keyed st q
    let rest ← scan keyed first.2 qs
    ok (first.1 :: rest.1,rest.2)

theorem scan_ok (keyed : Std.U32) (ss xs : List Stamp)
    (room : keyed.val + (order ss xs).length < 2^32) :
    scan keyed (table keyed ss) xs =
      ok (xs.map (assigned keyed (order ss xs)),table keyed (order ss xs)) := by
  induction xs generalizing ss with
  | nil => rfl
  | cons q qs ih =>
    change keyed.val + (order (appendNew ss q) qs).length < 2^32 at room
    have small : keyed.val + (appendNew ss q).length < 2^32 := by
      obtain ⟨rest,h⟩ := extends_order (appendNew ss q) qs
      rw [h,List.length_append] at room
      omega
    have hit := (append_mem ss q q).mpr (.inr rfl)
    have early : assigned keyed (order (appendNew ss q) qs) q = assigned keyed (appendNew ss q) q := by
      rw [assigned,assigned,stable _ _ _ hit]
    rw [scan,intern_ok _ _ _ small,bind_ok]
    simp only [ih _ room,bind_ok,List.map_cons]
    change ok (assigned keyed (appendNew ss q) q :: _,_) =
      ok (assigned keyed (order (appendNew ss q) qs) q :: _,_)
    rw [early]
    rfl

end LinkReference.Keys.Extra
