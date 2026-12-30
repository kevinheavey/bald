import MachoNumberLists

/-! The lists of numbers of a small link: names 1, 7 and 2 of a file, of which no archive member defines the 7th. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
namespace MachoNumberListsExample
open MachoNumberLists

/-- Archive members define names below 5. Name n has the number n+10. -/
def number (n : Nat) : Option Std.Usize := if n < 5 then some (Std.Usize.ofNat (n % 5 + 10) (by scalar_tac)) else none

def look : core.ops.function.Fn Unit Nat (Option Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (number n) }, call_mut := fun _ n => ok (number n,()) }
  call _ n := ok (number n)

def slice {T : Type} (l : List T) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice T := Slice.from l h

theorem slice_val {T : Type} (l : List T) (h) : (slice l h).val = l := Slice.from_val _ _

/-- Two lists follow the numbers of the names, and then 3 objects ahead of 2 archive members change places with them. -/
theorem listed : ∃ v w u, lists.numbers_loop (core.iter.traits.iterator.IteratorSliceIter Nat) look ⟨slice [1,7,2],0⟩ () (.new _) = ok v ∧ v.val.map (·.val) = [11,12] ∧
    lists.join (core.iter.traits.iterator.IteratorSliceIter (Slice Std.Usize)) v ⟨slice [slice [4#usize],slice [0#usize,1#usize]],0⟩ = ok w ∧ w.val.map (·.val) = [11,12,4,0,1] ∧
    lists.members_first (slice [0#usize,3#usize,1#usize,4#usize,2#usize]) 3#usize 2#usize = ok u ∧ u.val.map (·.val) = [2,0,3,1,4] := by
  obtain ⟨v,run,is⟩ := numbers_from (fn := look) (number := ()) (g := number) (fun _ => rfl) (IteratorStream.slice (slice [1,7,2])) (.new _) (by simp [slice_val]; scalar_tac)
  have is : v.val.map (·.val) = [11,12] := by rw [is]; simp [slice_val,number]
  have two : v.val.length = 2 := by simpa using congrArg List.length is
  obtain ⟨w,join,all⟩ := join_is (IteratorStream.slice (slice [slice [4#usize],slice [0#usize,1#usize]])) v (by rw [two]; simp [slice_val]; scalar_tac)
  obtain ⟨u,moved,places⟩ := members_first_is 3#usize 2#usize (slice [0#usize,3#usize,1#usize,4#usize,2#usize]) (fun i _ lt => by scalar_tac)
  exact ⟨v,w,u,run,is,join,by rw [all,List.map_append,is]; simp [slice_val],moved,by rw [places]; simp [slice_val]⟩

#print axioms listed
end MachoNumberListsExample
