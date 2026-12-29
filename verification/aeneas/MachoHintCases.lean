import MachoLoh

/-! Optimization hints where one step more or less would change what the code does. -/
open Aeneas Aeneas.Std Result bald_macho_loh
namespace MachoHintCases

def seen {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok x => some (f x)
  | _ => none

/-- Words from address 0 on, with nothing in the GOT. -/
def memory : Code (List Std.U32) where
  locate x args three :=
    let place (k : Nat) : Place := ⟨UScalar.cast .Usize args.val[k]!,args.val[k]!⟩
    ok (some ⟨place 0,place 1,if three then some (place 2) else none⟩,x)
  word x p := ok (x[p.field.val/4]!)
  put x p w := ok (x.set (p.field.val/4) w)
  pointer _ _ := ok none

/-- `adrp x0, 0; add x0, x0, #8` twice, and what the hints say of these. -/
def twice : List Std.U32 := [0x90000000#u32,0x91002000#u32,0x90000000#u32,0x91002000#u32]
def hints : Slice bald_macho_read.hints.MachoLoh := .from [
  ⟨1#u8,Std.Array.make 3#usize [0#u64,8#u64,0#u64]⟩,⟨7#u8,Std.Array.make 3#usize [0#u64,4#u64,0#u64]⟩,⟨7#u8,Std.Array.make 3#usize [8#u64,12#u64,0#u64]⟩]
  (by change 3 ≤ Std.Usize.max; scalar_tac)

/-- The third word: `adr`, or nothing if the page went first. -/
def HintOrder := seen (carry_out_all memory twice hints) fun r => r.2[2]!.val
/-- `str x0, [x0]` keeps the address that `add` made. -/
def HintStore := seen (fold_pageoff_into_memory 0xf9000000#u32 8#u64 false) fun o => o.map (·.val)
def HintUnits := seen (with_offset 0x39000000#u32 0#u32 0x1000#u64) fun o => o.map (·.val)
def HintWhole := seen (literal_load 0xb9400000#u32 0#u64 2#u64) fun o => o.map (·.val)
def HintReach := seen (encode_adr 0#u64 0x100000#u64 0#u32) fun o => o.map (·.val)
def HintRegister := seen (same_page 0x90000000#u32 0#u64 0x90000001#u32 0#u64) fun b => b

end MachoHintCases
