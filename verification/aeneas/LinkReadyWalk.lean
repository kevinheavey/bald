import LinkReadyRegion

/-! Run a shard over an arbitrary stream of records. The return
value of each visit identifies its payload and whether this was
the first write to the slot. Repeated visits bypass construction. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Ready
set_option maxHeartbeats 3400000

variable {α β : Type}

def walk (index : β → Std.U32) (init : β → Result α) :
    Region α → List β → Result (List (Bool × α) × Region α)
  | s, [] => ok ([],s)
  | s, x::xs => do
    let step ← touch s (index x) (fun _ => init x)
    let tail ← walk index init step.2 xs
    ok (step.1 :: tail.1,tail.2)

def visits (index : β → Std.U32) (owner : Nat → α) :
    List Nat → List β → List (Bool × α)
  | _, [] => []
  | seen, x::xs =>
    let i := (index x).val
    (decide (i ∉ seen),owner i) :: visits index owner (extend seen i) xs

def finish (index : β → Std.U32) : List Nat → List β → List Nat
  | seen, [] => seen
  | seen, x::xs => finish index (extend seen (index x).val) xs

variable {size : Std.Usize} {owner : Nat → α} {s : Region α} {seen : List Nat}
    {index : β → Std.U32} {init : β → Result α} {xs : List β}

theorem finish_mem (index : β → Std.U32) (seen : List Nat) (xs : List β) (i : Nat) :
    i ∈ finish index seen xs ↔ i ∈ seen ∨ ∃ x ∈ xs, (index x).val = i := by
  induction xs generalizing seen with
  | nil => simp [finish]
  | cons x xs ih =>
    rw [finish,ih]
    have contains : i ∈ extend seen (index x).val ↔ i ∈ seen ∨ (index x).val = i := by
      unfold extend
      split
      · rename_i live
        exact ⟨Or.inl,fun h => h.elim id (fun eq => eq ▸ live)⟩
      · rw [List.mem_cons,or_comm,eq_comm]
    rw [contains,or_assoc,List.exists_mem_cons_iff]

theorem Occupied.step (h : Occupied size owner seen s) {v : Std.U32} {make : Unit → Result α}
    (lt : v.val < size.val) (value : make () = ok (owner v.val)) :
    ∃ after, touch s v make = ok ((decide (v.val ∉ seen),owner v.val),after) ∧
      Occupied size owner (extend seen v.val) after := by
  by_cases live : v.val ∈ seen
  · exact ⟨s,by simpa [live] using (h.reuse make lt live).2,by simpa [extend,live]⟩
  · obtain ⟨_,after,call,valid⟩ := h.write lt live value
    exact ⟨after,by simpa [live] using call,by simpa [extend,live]⟩

theorem Occupied.walk (h : Occupied size owner seen s)
    (valid : ∀ x ∈ xs, (index x).val < size.val ∧ init x = ok (owner (index x).val)) :
    ∃ after, Ready.walk index init s xs = ok (visits index owner seen xs,after) ∧
      Occupied size owner (finish index seen xs) after := by
  induction xs generalizing seen s with
  | nil => exact ⟨s,rfl,h⟩
  | cons x xs ih =>
    obtain ⟨⟨lt,value⟩,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨mid,step,good⟩ := h.step (make := fun _ => init x) lt value
    obtain ⟨after,run,done⟩ := ih good rest
    refine ⟨after,?_,done⟩
    rw [Ready.walk,step,bind_ok]
    simp only [run,bind_ok,visits]

end LinkReference.Ready
