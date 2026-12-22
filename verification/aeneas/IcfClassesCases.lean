import IcfPartition

/-! Four items in one bucket, with values 0, 1, 2 and 0. -/
open Aeneas Aeneas.Std Result bald_icf_partition
namespace IcfClassesCases

def same (i j : Std.Usize) : Bool := i.val % 3 = j.val % 3

def test : core.ops.function.Fn Unit (Std.Usize × Std.Usize) Bool where
  FnMutInst := {
    FnOnceInst := { call_once := fun _ (i,j) => ok (same i j) }
    call_mut := fun _ (i,j) => ok (same i j,()) }
  call _ := fun (i,j) => ok (same i j)

def visit : List Std.Usize → Std.U32 → Slice Std.U32 → Std.Usize → Result (List Nat × Nat)
  | [], _, _, count => ok ([],count.val)
  | i :: rest, head, next, count => do
    let (id,head,next,count) ← representative test i head next count ()
    let (ids,total) ← visit rest head next count
    ok (id.val :: ids,total)

def classes : Option (List Nat × Nat) :=
  match (visit [0#usize,1#usize,2#usize,3#usize] core.num.U32.MAX
    (Array.repeat 4#usize core.num.U32.MAX).to_slice 0#usize).match with
  | .ok r => some r
  | _ => none

def MEM9 := classes
def IcfCount := classes

end IcfClassesCases
