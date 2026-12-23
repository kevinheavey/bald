import InputDedup

/-! Remove inputs 1 and 2 of four, and force providers. -/
open Aeneas Aeneas.Std Result bald_input_dedup
namespace KeptInputsCases

def removed : Slice Std.Usize := Slice.from [1#usize,2#usize] (by scalar_tac)

def moved (positions : List Std.U32) (h : positions.length ≤ Usize.max := by scalar_tac) : Option (List Nat) :=
  match (shift_positions (Slice.from positions h) removed).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

def flags : Nat → Survivors → List Bool
  | 0, _ => []
  | n + 1, s => match (Survivors.keep s).match with
    | .ok (b,s) => b :: flags n s
    | _ => []

def RES9 := (moved [4#u32,2#u32],flags 4 ⟨removed,0#usize,0#usize⟩)
def RES9.edges := moved [0#u32,1#u32,2#u32,3#u32,4#u32]
def RES9.survivors := flags 4 ⟨removed,0#usize,0#usize⟩

def forced (provider : Option Std.Usize) (as_needed lld : Bool) : Option (Bool × List Nat) :=
  match (keep_library provider as_needed lld (alloc.vec.Vec.new Std.Usize)).match with
  | .ok (b,out) => some (b,out.val.map (·.val))
  | _ => none

def RES9.library := [forced (some 1#usize) false true,forced (some 1#usize) true true,forced none false true]

end KeptInputsCases
