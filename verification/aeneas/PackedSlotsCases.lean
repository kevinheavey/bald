import RelrCollect

/-! Observations of the words of the GOT that the packed table has. -/
open Aeneas Aeneas.Std Result bald_relr_collect bald_relr_collect.bald_got_key
namespace PackedSlotsCases

instance : Foreign Unit := by constructor <;> exact Unit
instance : Calls Unit := by constructor <;> (intros; first | exact ok none | exact ok false | exact ok 0#u8 | exact fail .panic)

/-- One name with these flags, whose word is at 0x1010. -/
def slots (flags : Std.U8) (imports : List Std.U32) : GotSlots (σ := Unit) where
  arch := .X86_64
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  files := .from [] (by simp)
  flags := .from [flags] (by scalar_tac)
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  imports := .Sparse ⟨imports⟩
  tags := ()
  resolution := ()

/-- The address in the table, or 0 without one. -/
def shown (s : GotSlots (σ := Unit)) : Option Nat := match (s.site (.Addr (.Global 0#u32)) (0x1000#u64,16#u64)).match with
  | .ok r => some (r.elim 0 (·.val))
  | _ => none

def PackedNamed : Option Nat := shown (slots 4#u8 [0#u32])
def PackedFixed : Option Nat := shown (slots 0#u8 [])
end PackedSlotsCases
