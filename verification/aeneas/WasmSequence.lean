import WasmWriteback

/-! A left-to-right model over unbounded natural numbers. Successful
entries keep their sizes. On error, all unvisited slots are untouched. -/
open Aeneas Aeneas.Std Result memory
namespace Wasm.Room

abbrev Trace := Status × Nat × List Count

def execute (start : Nat) : List Count → Trace
  | [] => (.Ok (),start,[])
  | (p,n)::xs =>
    let (r,pos,addr) := allocate start p n
    match r with
    | .Err e => (.Err e,pos,(addr,n)::xs)
    | .Ok _ =>
      let (last,cursor,tail) := execute pos xs
      (last,cursor,(addr,n)::tail)

def prepend (saved : List Count) (tr : Trace) : Trace :=
  (tr.1,tr.2.1,saved ++ tr.2.2)

set_option maxHeartbeats 800000 in
theorem suffix (s : Slice Slot) (xs : List Slot) (i : Nat) (start : Std.U64)
    (back : Back) (saved : List Count) (room : i ≤ s.val.length)
    (rest : s.val.drop i = xs) (prev : Prefix back i saved) :
    place_allocations_loop ⟨s,i⟩ back start ⦃ r =>
      (r.1,r.2.1.val,snapshot r.2.2) =
        prepend saved (execute start.val (xs.map quantities)) ⦄ := by
  induction xs generalizing i start back saved with
  | nil =>
    have stop : ¬ i < s.val.length := by simpa using rest
    rw [place_allocations_loop,loop.eq_def]
    simp [place_allocations_loop.body,core.slice.iter.IteratorIterMut.next,stop,
      prev ⟨s,i⟩ room,rest,prepend,execute]
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    obtain ⟨read,inRange,drop⟩ := consume s i (p,n) xs rest
    obtain ⟨r,pos,addr,ideal,step⟩ := cell _ _ back _ start p n read
    have saved' := savedAfter prev (addr,n)
    rw [place_allocations_loop,loop.eq_def]
    simp only [step,bind_ok,List.map_cons,quantities,execute,ideal]
    cases r with
    | Err e =>
      have touched := saved' ⟨s,i+1⟩ inRange
      simp [effect,touched,drop,prepend,quantities]
    | Ok u =>
      cases u
      have again := ih (i+1) pos _ _ inRange drop saved'
      unfold place_allocations_loop at again
      simpa only [effect,prepend,quantities,List.append_assoc,List.singleton_append] using again

theorem allSlots (s : Slice Slot) (start : Std.U64) :
    visit s start ⦃ r =>
      (r.1,r.2.2.val,r.2.1.val.map quantities) = execute start.val (s.val.map quantities) ⦄ := by
  have beginAt : Prefix id 0 [] := by intro t _; simp [snapshot]
  obtain ⟨⟨r,pos,it⟩,run,e⟩ := result
    (suffix s s.val 0 start id [] (by omega) (by simp) beginAt)
  simp only [visit,core.slice.Slice.iter_mut,bind_ok,uncurry,place_allocations]
  change place_allocations_loop ⟨s,0⟩ (fun im => im) start = ok (r,pos,it) at run
  rw [run]
  simpa [prepend,snapshot] using e

#print axioms allSlots
end Wasm.Room
