import LinkFields
import MachoInput
import MachoLinkReadObject

/-! A small object that Bald's reader and the Lean linker's take apart. -/
open Aeneas Aeneas.Std Result bald_macho_input bald_macho_types
namespace MachoInputCases

/-! ## The functions that the translation leaves open

Every record is read from 80 bytes, the size of the largest one, since `size_of` can't tell which one it is asked about. So
the object ends in enough zeros, and its commands are at least this long. -/

def num (s : Slice Std.U8) (p n : Nat) : Nat := Stub.unsigned (Stub.field s.val p n)
def u8 (s : Slice Std.U8) (p : Nat) : Std.U8 := ⟨BitVec.ofNat _ (num s p 1)⟩
def u16 (s : Slice Std.U8) (p : Nat) : Std.U16 := ⟨BitVec.ofNat _ (num s p 2)⟩
def u32 (s : Slice Std.U8) (p : Nat) : Std.U32 := ⟨BitVec.ofNat _ (num s p 4)⟩
def u64 (s : Slice Std.U8) (p : Nat) : Std.U64 := ⟨BitVec.ofNat _ (num s p 8)⟩
def i32 (s : Slice Std.U8) (p : Nat) : Std.I32 := ⟨BitVec.ofNat _ (num s p 4)⟩
def text (s : Slice Std.U8) (p : Nat) : Std.Array Std.U8 16#usize := .make 16#usize ((List.range 16).map fun i => u8 s (p+i)) (by simp)

unsafe def readRun {T : Type} (pod : bytemuck.anybitpattern.AnyBitPattern T) (s : Slice Std.U8) : Result T :=
  match pod.zeroableZeroableInst.tag with
  | "Std.U32" => ok (unsafeCast (u32 s 0))
  | "Std.U64" => ok (unsafeCast (u64 s 0))
  | "bald_macho_types.MachHeader64" => ok (unsafeCast (⟨u32 s 0,i32 s 4,i32 s 8,u32 s 12,u32 s 16,u32 s 20,u32 s 24,u32 s 28⟩ : MachHeader64))
  | "bald_macho_types.LoadCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4⟩ : LoadCommand))
  | "bald_macho_types.SegmentCommand64" => ok (unsafeCast (⟨u32 s 0,u32 s 4,text s 8,u64 s 24,u64 s 32,u64 s 40,u64 s 48,i32 s 56,i32 s 60,u32 s 64,u32 s 68⟩ : SegmentCommand64))
  | "bald_macho_types.Section64" =>
    ok (unsafeCast (⟨text s 0,text s 16,u64 s 32,u64 s 40,u32 s 48,u32 s 52,u32 s 56,u32 s 60,u32 s 64,u32 s 68,u32 s 72,u32 s 76⟩ : Section64))
  | "bald_macho_types.SymtabCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4,u32 s 8,u32 s 12,u32 s 16,u32 s 20⟩ : SymtabCommand))
  | "bald_macho_types.DysymtabCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4,u32 s 8,u32 s 12,u32 s 16,u32 s 20,u32 s 24,u32 s 28,u32 s 32,u32 s 36,u32 s 40,u32 s 44,
      u32 s 48,u32 s 52,u32 s 56,u32 s 60,u32 s 64,u32 s 68,u32 s 72,u32 s 76⟩ : DysymtabCommand))
  | "bald_macho_types.Nlist64" => ok (unsafeCast (⟨u32 s 0,u8 s 4,u8 s 5,u16 s 6,u64 s 8⟩ : Nlist64))
  | "bald_macho_types.RelocationInfo" => ok (unsafeCast (⟨i32 s 0,u32 s 4⟩ : RelocationInfo))
  | _ => fail .undef

@[implemented_by readRun]
def read {T : Type} (_ : bytemuck.anybitpattern.AnyBitPattern T) (_ : Slice Std.U8) : Result T := fail .undef

def size (_ : Type) : Result Std.Usize := ok 80#usize
def pair {A B : Type} (a : core.default.Default A) (b : core.default.Default B) : Result (A × B) := do
  let x ← a.default
  let y ← b.default
  ok (x,y)
def unsigned (x : Std.I32) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) := ok (if x.val < 0 then .Err () else .Ok ⟨x.bv.setWidth 64⟩)
def fresh {T : Type} (inst : core.default.Default T) : Result T := inst.default
def called {T : Type} (_ : core.default.Default T) (f : Result T) (_ : Unit) : Result T := f
def find (b : Std.U8) (s : Slice Std.U8) : Result (Option Std.Usize) :=
  if h : s.val.findIdx (· == b) < s.val.length then ok (some (.ofNatCore (s.val.findIdx (· == b)) (by have := s.property; scalar_tac))) else ok none

instance : Foreign Unit where
  type0 := Unit

-- The functions are found by their types, whatever their numbers are. The other ones only run for a broken file.
instance : Calls Unit := by
  constructor
  all_goals first
    | exact size
    | exact read
    | exact pair
    | exact find
    | exact fresh
    | exact unsigned
    | exact called
    | exact fun (r : bald_macho_references.References) _ _ => ok r
    | exact fun (_ : Slice Std.U8) => ok 0#u64
    | exact fun _ => ok ()
    | exact ok ""
    | (intros; exact fail .undef)

/-! ## The object -/

def le (n v : Nat) : List Nat := (List.range n).map fun i => v/256^i%256
def word (v : Nat) : List Nat := le 4 v
def zeros (n : Nat) : List Nat := List.replicate n 0
def named (s : String) (n : Nat) : List Nat := let b := s.toUTF8.toList.map (·.toNat); b ++ zeros (n-b.length)

def segment (own part : String) (address size offset align reloff nreloc flags reserved1 : Nat) : List Nat :=
  named part 16 ++ named own 16 ++ le 8 address ++ le 8 size ++ word offset ++ word align ++ word reloff ++ word nreloc ++ word flags ++ word reserved1 ++ zeros 8

/-- `r_info` of a record for an address of 8 bytes. -/
def info (number length code : Nat) (external pcrel : Bool) : Nat := number + 2^24*pcrel.toNat + 2^25*length + 2^27*external.toNat + 2^28*code

def commands : List Nat :=
  word 0x19 ++ word 472 ++ zeros 56 ++ word 5 ++ word 0 ++
    segment "__TEXT" "__text" 0 8 672 2 760 1 0x80000400 0 ++
    segment "__TEXT" "__literal4_named" 8 4 680 0 0 0 3 0 ++
    segment "__DATA" "__la_symbol_ptr" 16 24 688 3 768 1 7 1 ++
    segment "__DATA" "__nl_symbol_ptr" 40 16 712 3 0 0 6 4 ++
    segment "__DWARF" "__debug_info" 56 8 728 0 776 1 0x02000000 0 ++
  word 2 ++ word 80 ++ word 784 ++ word 3 ++ word 856 ++ word 24 ++ zeros 56 ++
  word 0xb ++ word 80 ++ zeros 48 ++ word 832 ++ word 6 ++ zeros 16

def sample : List Nat :=
  word 0xfeedfacf ++ word 0x0100000c ++ word 0 ++ word 1 ++ word 3 ++ word commands.length ++ word 0x2000 ++ word 0 ++ commands ++ zeros 8 ++
  -- 672: the contents of the sections. Two lazy pointers have an initial value.
  word 0x94000000 ++ word 0xd65f03c0 ++ word 7 ++ zeros 4 ++
  le 8 5 ++ le 8 9 ++ le 8 0 ++ le 8 0 ++ le 8 8 ++ le 8 0 ++ zeros 24 ++
  -- 760: a branch to `_g`, a lazy pointer that has a relocation, and debug information
  word 0 ++ word (info 2 2 2 true true) ++ word 8 ++ word (info 1 3 0 false false) ++ word 0 ++ word (info 1 3 0 false false) ++
  -- 784: a row for debuggers, `_f` and `_g`
  word 0 ++ [0x64,1] ++ le 2 0 ++ le 8 0 ++ word 1 ++ [0x0f,1] ++ le 2 0 ++ le 8 0 ++ word 4 ++ [1,0] ++ le 2 0 ++ le 8 0 ++
  -- 832: the first entry is not for a pointer of this object
  [0,1,2,2,0x80000000,1].flatMap word ++
  named "\x00_f\x00_g" 24 ++ zeros 80

def slice (l : List Std.U8) : Slice Std.U8 := if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by scalar_tac)

def file : Slice Std.U8 := slice (sample.map fun v => ⟨BitVec.ofNat _ v⟩)

def run : Except String MachoObject :=
  match (parse_bytes_impl (σ := Unit) (.from [] (by scalar_tac)) file).match with
  | .ok (.Ok o) => .ok o
  | .ok (.Err _) => .error "refused"
  | _ => .error "failed"
/-- Something of what Bald keeps, if it accepts the object. -/
def seen {A : Type} (f : MachoObject → A) : Option A := match run with
  | .ok o => some (f o)
  | .error _ => none

def section_ {A : Type} (k : Nat) (f : MachoSection → A) : Option A := (seen fun o => o.sections.val[k]?.map f).join
def records (s : MachoSection) : List (Int × Nat) := s.relocs.val.map fun (r : RelocationInfo) => (r.r_address.val,r.r_info.val)
def cleared (s : MachoSection) : Option (List Nat) := (s.extras.bind (·.rewritten)).map fun (w : alloc.vec.Vec Std.U8) => w.val.map (·.val)

/-! ## What the mutants change -/

/-- A literal is aligned to 4 bytes, though its header says 1. -/
def InputAlign : Option Nat := section_ 1 (·.align_pow2.val)
/-- The relocations of debug information are left out, and those of code are not. -/
def InputDebug : List (Option Nat) := [section_ 0,section_ 4].map fun f => f fun s => (records s).length
def InputRecord : Option (List (Int × Nat)) := section_ 0 records
/-- This name fills its field. -/
def InputName : Option (List Nat) := section_ 1 fun s => s.sectname.val.map (·.val)
def InputCommand : Option Nat := seen (·.sections.val.length)
def InputStrings : Option (Nat × Nat) := seen fun o => (o.strtab_off.val,o.strtab_len.val)
def InputRow : Option (List (Nat × Nat × Nat)) := seen fun o => o.symbols.val.map fun (y : Nlist64) => (y.n_strx.val,y.n_type.val,y.n_sect.val)
/-- The three lazy pointers. The second one's own relocation is replaced. -/
def lazy_ : Option (List (Int × Nat)) := section_ 2 records
def InputListed := lazy_
def InputExternal := lazy_
def InputReplaced := lazy_
/-- The initial values are cleared. -/
def InputInitial : Option (Option (List Nat)) := section_ 2 cleared
def InputCleared := InputInitial
/-- The first pointer of `__nl_symbol_ptr` leads to the start of section 1. -/
def InputLocal : Option (List (Int × Nat)) := section_ 3 records
def InputKinds := InputLocal
def InputFlags : Option Nat := seen (·.flags.val)

end MachoInputCases
