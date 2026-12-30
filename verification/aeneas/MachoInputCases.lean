import LinkFields
import MachoAtoms
import MachoLinkReadObject

/-! A small object that Bald's reader and the Lean linker's take apart. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input bald_macho_types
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
  | "bald_macho_types.LinkeditDataCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4,u32 s 8,u32 s 12⟩ : LinkeditDataCommand))
  | "bald_macho_types.BuildVersionCommand" => ok (unsafeCast (⟨u32 s 0,u32 s 4,u32 s 8,u32 s 12,u32 s 16,u32 s 20⟩ : BuildVersionCommand))
  | _ => fail .undef

@[implemented_by readRun]
def read {T : Type} (_ : bytemuck.anybitpattern.AnyBitPattern T) (_ : Slice Std.U8) : Result T := fail .undef

def size (_ : Type) : Result Std.Usize := ok 80#usize
def unsigned (x : Std.I32) : Result (core.result.Result Std.U64 core.num.error.TryFromIntError) := ok (if x.val < 0 then .Err () else .Ok ⟨x.bv.setWidth 64⟩)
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
    | exact find
    | exact unsigned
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

def parse (s : Slice Std.U8) : Except String MachoObject :=
  match (parse_bytes_impl (σ := Unit) (.from [] (by scalar_tac)) s).match with
  | .ok (.Ok o) => .ok o
  | .ok (.Err _) => .error "refused"
  | _ => .error "failed"
def run : Except String MachoObject := parse file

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

/-! ## Commands without sections

A number is also read from 80 bytes, so these commands have 96. -/

def object (cpu subtype : Nat) (commands : List (List Nat)) (data : List Nat) : Option MachoObject :=
  let all := commands.flatMap fun c => c ++ zeros (96-c.length)
  let b := word 0xfeedfacf ++ word cpu ++ word subtype ++ word 1 ++ word commands.length ++ word all.length ++ zeros 8 ++ all ++ data ++ zeros 80
  match parse (slice (b.map fun v => ⟨BitVec.ofNat _ v⟩)) with
  | .ok o => some o
  | .error _ => none

/-- Two platforms, two commands that add arguments, five hints and two ranges of data. The second hint has too many addresses, and nobody knows the fourth one's kind. -/
def others : Option MachoObject := object 0x0100000c 0
  [word 0x32 ++ word 96 ++ word 1 ++ word 0xb0000 ++ word 0xc0000,word 0x2d ++ word 96 ++ word 2 ++ named "-framework\x00Foo\x00" 15,word 0x2d ++ word 96 ++ word 0,
    word 0x2e ++ word 96 ++ word 608 ++ word 24,word 0x29 ++ word 96 ++ word 632 ++ word 16,word 0x32 ++ word 96 ++ word 6 ++ word 0xe0000 ++ word 0xe0001]
  ([7,2,200,1,4] ++ [1,3,0,4,8] ++ [8,2,16,20] ++ [9,1,0] ++ zeros 7 ++ word 8 ++ le 2 4 ++ le 2 1 ++ word 16 ++ le 2 8 ++ le 2 3)

def InputWords : Option (List (List String)) := others.map fun o => o.linker_options.val.map fun (a : alloc.vec.Vec String) => a.val
def InputHints : Option (List (Nat × List Nat)) := others.map fun o => o.optimization_hints.val.map fun h => (h.kind.val,h.args.val.map (·.val))
def InputNumber := InputHints
def InputRanges : Option (Nat × Nat) := others.map fun o => (o.data_in_code.1.val,o.data_in_code.2.val)
def InputLast : Option (Nat × Nat) := others.map fun o => (o.platform.val,o.minimum_os.val)
/-- The command for iOS on an Intel processor means its simulator. -/
def InputDevice : Option (Nat × Nat) := (object 0x01000007 3 [word 0x25 ++ word 96 ++ word 0xc0000 ++ word 0xd0000] []).map fun o => (o.platform.val,o.minimum_os.val)

/-! ## Cutting

Another object, which has a section for each way that relocations go to pieces. -/

/-- A pointer to a section, as a record. -/
def pointer (place number : Nat) : RelocationInfo := ⟨⟨BitVec.ofNat _ place⟩,⟨BitVec.ofNat _ (info number 3 0 false false)⟩⟩

def part_ (address size offset flags : Nat) (relocs : List RelocationInfo) : MachoSection :=
  { segname := .make 16#usize (List.replicate 16 0#u8) (by simp), sectname := .make 16#usize (List.replicate 16 0#u8) (by simp), addr := ⟨BitVec.ofNat _ address⟩, size := ⟨BitVec.ofNat _ size⟩,
    offset := ⟨BitVec.ofNat _ offset⟩, align_pow2 := 3#u32, alignment_offset := 0#u64, flags := ⟨BitVec.ofNat _ flags⟩, input_section := 0#u32,
    relocs := if h : relocs.length ≤ Std.Usize.max then .from relocs h else alloc.vec.Vec.new _, extras := none }

def vec {A : Type} (l : List A) : alloc.vec.Vec A := if h : l.length ≤ Std.Usize.max then .from l h else alloc.vec.Vec.new _

/-- The object after it is cut. -/
def after (cputype : Std.I32) (contents : List Nat) (sections : List MachoSection) (cuts : List (List Nat)) (symbols : List (Nat × Nat)) : Option MachoObject :=
  match run with
  | .error _ => none
  | .ok o =>
    let o := { o with
      cputype, data := slice (contents.map fun v => ⟨BitVec.ofNat _ v⟩), sections := alloc.vec.Vec.new _
      symbols := vec (symbols.map fun (sect,value) => ⟨0#u32,0xf#u8,⟨BitVec.ofNat _ sect⟩,0#u16,⟨BitVec.ofNat _ value⟩⟩)
      sym_sect := vec (symbols.map fun (sect,_) => ⟨BitVec.ofNat _ (sect-1)⟩) }
    let keep : Slice Bool := if h : (sections.map fun _ => false).length ≤ Std.Usize.max then .from (sections.map fun _ => false) h else .from [] (by scalar_tac)
    match (cut o (vec sections) keep (vec (cuts.map fun c => vec (c.map fun v => ⟨BitVec.ofNat _ v⟩)))).match with
    | .ok o => some o
    | _ => none

/-- Three pieces that pointers lead to, a section whose relocations descend, one whose relocations ascend, and a difference, which leaves its section whole. -/
def pieces : Option MachoObject := after 0x0100000c#i32
  (zeros 24 ++ le 8 276 ++ le 8 264 ++ le 8 256 ++ zeros 16 ++ le 8 4 ++ zeros 8)
  [part_ 256 24 0 0 [],part_ 280 24 24 0 [pointer 16 1,pointer 8 1,pointer 0 1],part_ 304 16 48 0 [pointer 0 1,pointer 8 1],
    part_ 320 8 64 0 [⟨0#i32,⟨BitVec.ofNat _ (info 4 3 1 false false)⟩⟩,pointer 0 5],part_ 328 8 72 0 []]
  [[16,8],[8],[8],[],[4]] [(1,264),(2,303)]

/-- An x86-64 instruction that has one byte after its distance. -/
def distance : Option MachoObject := after 0x01000007#i32 (zeros 16 ++ le 4 (2^32-13) ++ zeros 4)
  [part_ 256 16 0 0 [],part_ 272 8 16 0 [⟨0#i32,⟨BitVec.ofNat _ (info 1 2 6 false true)⟩⟩]] [[8],[]] []

def places (o : MachoObject) : List (Nat × Nat × Nat) := o.sections.val.map fun s => (s.addr.val,s.size.val,s.offset.val)
/-- For each piece, the place of each of its relocations and the number that it names. -/
def named_ (o : MachoObject) : List (List (Int × Nat)) := o.sections.val.map fun s => s.relocs.val.map fun (r : RelocationInfo) => (r.r_address.val,r.r_info.val % 2^24)

def CutOrder := pieces.map places
def CutNumber := pieces.map places
def CutPart := pieces.map places
def CutBuild := pieces.map places
def CutHalf := pieces.map places
def CutFind := pieces.map named_
def CutRetarget := pieces.map named_
def CutRuns := pieces.map named_
def CutSingly := pieces.map named_
def CutWhole := pieces.map named_
def CutNames := distance.map named_
def CutProtect := distance.map places
def CutPlace : Option (List Nat) := pieces.map fun o => o.sym_sect.val.map fun p => UScalar.val p

/-! ## Where to cut

A function with a weak symbol, one with a second entry, numbers, strings and string objects, and two sections that are never cut. Each section has symbols that must not cut it. -/

def name16 (s : String) : bald_macho_section_name.SectionName := .make 16#usize ((List.range 16).map fun i => ⟨BitVec.ofNat _ ((named s 16)[i]?.getD 0)⟩) (by simp)

def titled (own part : String) (s : MachoSection) : MachoSection := { s with segname := name16 own, sectname := name16 part }

/-- The offset and the size of each piece after a link that proposes cuts as `narrow` says. -/
def split (narrow : Option offsets.Narrow) : Option (List (Nat × Nat)) :=
  let sections := [titled "__TEXT" "__text" (part_ 0 32 0 0x80000400 []),titled "__TEXT" "__literal8" (part_ 32 24 32 4 []),{ titled "__TEXT" "__cstring" (part_ 56 8 56 2 []) with align_pow2 := 0#u32 },
    titled "__DATA" "__cfstring" (part_ 64 96 64 0 []),titled "__LD" "__compact_unwind" (part_ 160 32 160 0 []),titled "__TEXT" "__eh_frame" (part_ 192 16 192 0 [])]
  -- Section, address, other bits of the type, description.
  let symbols : List (Nat × Nat × Nat × Nat) := [(1,0,1,0x80),(1,8,1,0x200),(1,16,1,0),(1,24,0,0),(2,36,1,0x80),(2,40,1,0x80),(3,57,1,0x80),(3,59,1,0x80),(4,72,1,0),(4,128,1,0x80),(5,176,1,0),(6,200,1,0)]
  match run with
  | .error _ => none
  | .ok o =>
    let o := { o with
      cputype := 0x0100000c#i32, data := slice ((zeros 56 ++ [97,98,0,99,0,100,101,0] ++ zeros 144).map fun v => ⟨BitVec.ofNat _ v⟩), sections := vec sections
      symbols := vec (symbols.map fun (sect,value,type,desc) => ⟨0#u32,⟨BitVec.ofNat _ (0xe+type)⟩,⟨BitVec.ofNat _ sect⟩,⟨BitVec.ofNat _ desc⟩,⟨BitVec.ofNat _ value⟩⟩)
      sym_name_starts := slice (symbols.map fun _ => 95#u8)
      sym_sect := vec (symbols.map fun (sect,_) => ⟨BitVec.ofNat _ (sect-1)⟩) }
    match (split_object false o narrow).match with
    | .ok o => some (o.sections.val.map fun s => (s.offset.val,s.size.val))
    | _ => none

/-- As for `-dead_strip`. -/
def SplitNumber := split none
def SplitString := split none
def SplitObjects := split none
def SplitAlternate := split none
def SplitInner := split none
def SplitUnwind := split none
def SplitKept := split none
/-- Only around weak functions. -/
def SplitWeak := split (some (.Functions false))
/-- Also around the literals that are marked. -/
def marked : Option (List (Nat × Nat)) := split (some (.WithLiterals false (some (vec [vec [],vec [false,true,false],vec [false,true,false],vec [],vec [],vec []]).slice)))
def SplitMarked := marked
def SplitShared := marked

end MachoInputCases
