import PeWriteImage
import ByName

/-! A file of twelve bytes, with two bytes of data at 0 and three bytes of code at 4. -/
open Aeneas Aeneas.Std Result bald_pe_write_image
namespace TrapCases

by_name Foreign Unit where
  else by first | exact Unit | exact fun _ => Unit
by_name Calls Unit where
  else by intros; exact fail .panic

def part (chars : Std.U32) (size at_ : Std.U64) : bald_pe_write_plan.OutSec := ⟨none,alloc.vec.Vec.new _,chars,4#u64,size,0#u64,at_,true,none⟩

def prepared : bald_pe_write_prepare.Prepared :=
  let p : bald_pe_write_prepare.Prepared := by blank
  {p with file_align := 4#u64, order := .from [0#u32,1#u32] (by simp; scalar_tac), outsecs := .from [part 64#u32 2#u64 0#u64,part 32#u32 3#u64 4#u64] (by simp; scalar_tac)}

def file : Slice Std.U8 := .from (List.replicate 12 0#u8) (by simp; scalar_tac)

def filled (par : bald_par.Par) := fill_code_padding par file prepared

/-- Where there are traps. -/
def traps : Option (List Nat) :=
  match (filled default).match with
  | .ok (.Ok _,out) => some ((List.range 12).filter fun i => out.val[i]? == some 0xcc#u8)
  | _ => none

def TrapCode := traps
def TrapWidth := traps

end TrapCases
