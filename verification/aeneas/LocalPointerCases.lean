import PeLocalImports

/-! Two pointers of an image at 0x140000000, in a section at address 0x1000 and at byte 2 of the file: to 0x2010, and to the number 5. -/
open Aeneas Aeneas.Std Result bald_pe_local_imports
namespace LocalPointerCases

instance : Foreign Unit := ⟨⟩
instance : Calls Unit := by constructor <;> intros <;> exact fail .panic

def over {T : Type} : core.iter.traits.iterator.Iterator (List T) T where
  next l := ok (l.head?,l.tail)

def file : Slice Std.U8 := .from (List.replicate 18 0xcc#u8) (by simp; scalar_tac)
def output : bald_pe_write_plan.OutSec := ⟨none,alloc.vec.Vec.new _,0#u32,8#u64,16#u64,0x1000#u64,2#u64,true,none⟩

/-- The bytes and the base relocations. -/
def written : Option (List Nat × List (Nat × Nat)) :=
  match (pointers.write over file output 0x140000000#u64 false [.Ok (0#u64,⟨0x2010#u64,.Image none⟩),.Ok (8#u64,⟨5#u64,.Absolute⟩)]).match with
  | .ok (.Ok moves,out) => some (out.val.map (·.val),moves.val.map fun e => (e.1.val,e.2.val))
  | _ => none

def PointerMoved := written
def PointerPlace := written

end LocalPointerCases
