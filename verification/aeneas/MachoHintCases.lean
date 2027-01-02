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

/-! An object with three sections of 16 bytes, the second of which is folded, and a slot of the GOT at 0x2000 with 0x1234 in it. -/

def few {α} (l : List α) (h : l.length ≤ 8 := by decide) : Slice α := .from l (by have : 8 ≤ Std.Usize.max := by scalar_tac
                                                                                  omega)
def sect (title : String) (addr size : Std.U64) (offset : Std.U32) : bald_macho_core.OutSec :=
  ⟨"__TEXT",title,0#u32,0#u32,⟨size,0#u64⟩,addr,offset,false,0#u32,0#u32,⟨few []⟩⟩
def sections : List (Std.U64 × Std.U64 × Std.Usize) := [(0#u64,16#u64,0#usize),(16#u64,32#u64,1#usize),(32#u64,48#u64,2#usize)]
def object (slots : List Std.U64) (last : Option Placed) : ObjectCode where
  out := ⟨⟨.from (List.replicate 512 0#u8 ++ [0x34#u8,0x12#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]) (by
    have : 520 ≤ Std.Usize.max := by scalar_tac
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]; omega),520#usize,()⟩⟩
  inputs := ⟨few [sect "__text" 0x1000#u64 0x30#u64 256#u32,sect "__got" 0x2000#u64 8#u64 512#u32],
    ⟨⟨few [0#usize,3#usize],⟨few [some ⟨0#u32,0#u64⟩,some ⟨0#u32,16#u64⟩,some ⟨0#u32,32#u64⟩]⟩⟩⟩,⟨slots⟩,⟨0#u64,4096#u64⟩⟩
  folds := fun a => a.section.val == 1
  object := 0#u32
  sections := ⟨few sections⟩
  last := last
def second : Option Placed := some ⟨16#u64,32#u64,32#u64,1#u32,some (272#u64,0x1010#u64)⟩
def locate (last : Option Placed) (a b : Std.U64) : Option (Option (Nat × Nat)) :=
  seen (ObjectCode.Insts.Bald_macho_lohCode.locate (object [] last) (Std.Array.make 3#usize [a,b,0#u64]) false) fun r =>
    r.1.map fun p => (p.first.pc.val,p.second.pc.val)

/-- The start of a section belongs to that one. -/
def HintSection := (seen (Placed.find (object [] none).inputs (few sections) 0#u32 16#u64) fun o => o.map (·.section.val)).join
def HintPlace := (locate none 32#u64 36#u64).join.map (·.2)
/-- A folded section has the code of another one, whose hints change it. -/
def HintFolded := (locate none 16#u64 20#u64).map (·.isSome)
/-- The next section starts where the one before ends. -/
def HintNext := (locate second 32#u64 36#u64).map (·.isSome)
/-- dyld may fill in a slot that it doesn't merely slide. -/
def HintSlide := seen (ObjectCode.Insts.Bald_macho_lohCode.pointer (object [] none) 0x2000#u64) (·.isSome)
def HintSlot := (seen (ObjectCode.Insts.Bald_macho_lohCode.pointer (object [0x2000#u64] none) 0x2000#u64) (·.map (·.val))).join
/-- Only code has hints. -/
def HintCode := seen (code_ranges ⟨none,"",few [],0#i32,0#i32,0#u32,0#u32,0#u8,0#u32,false,false,0#u32,none,false,
  ⟨few [⟨toStr "__TEXT",toStr "__const",0#u64,8#u64,0#u32,0#u32,0#u64,0#u32,0#u32,⟨few []⟩,none⟩]⟩,⟨few []⟩,(),false,few [],few [],few [],
  ⟨few []⟩,⟨few []⟩,(0#u32,0#u32),⟨few []⟩,0#usize,0#usize⟩) fun v => v.val.length

end MachoHintCases
