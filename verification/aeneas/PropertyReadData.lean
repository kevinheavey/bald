import Aeneas

/-! The property notes of an object as a compiler writes them, for the example and the mutants of `PropertyRead`. The first note has IBT, the second SHSTK and a second
property. -/
open Aeneas Aeneas.Std Result
namespace PropertyReadData

/-- A note with the owner "GNU" and this type. -/
def note (kind : Std.U8) (rest : List Std.U8) : List Std.U8 :=
  [4#u8,0#u8,0#u8,0#u8,⟨BitVec.ofNat 8 rest.length⟩,0#u8,0#u8,0#u8,kind,0#u8,0#u8,0#u8,71#u8,78#u8,85#u8,0#u8] ++ rest

/-- A property with a word, padded to 8 bytes. -/
def property (low high value : Std.U8) : List Std.U8 :=
  [low,0#u8,high,0xc0#u8,4#u8,0#u8,0#u8,0#u8,value,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]

/-- `GNU_PROPERTY_X86_FEATURE_1_AND`, and then the levels of x86-64 that the code uses. -/
def example_ : List Std.U8 := note 5#u8 (property 2#u8 0#u8 1#u8) ++ note 5#u8 (property 2#u8 0#u8 2#u8 ++ property 2#u8 1#u8 1#u8)

/-- The properties that hold a word here. -/
def four (k : Std.U32) : Bool := k = 0xc0000002#u32 || k = 0xc0010002#u32

def worded : core.ops.function.Fn Unit Std.U32 Bool :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ k => ok (four k) }, call_mut := fun s k => ok (four k,s) }, call := fun _ k => ok (four k) }

end PropertyReadData
