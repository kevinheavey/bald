import Dynamic

/-! Tables of a library with a few entries. -/
open Aeneas Aeneas.Std Result
open bald_dynamic bald_dynamic.bald_dso_tables bald_dynamic.bald_dso_gnu_hash
namespace DynamicCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- Two versions with a gap before each. A later entry replaces an earlier one. -/
def Stored : Option (List (Option Nat)) := value do
  let a ← put_version core.marker.CopyU32 (.from [] (by simp)) 1#u16 7#u32
  let b ← put_version core.marker.CopyU32 a 3#u16 8#u32
  let c ← put_version core.marker.CopyU32 b 1#u16 9#u32
  ok (c.val.map (·.map UScalar.val))

instance : Foreign Unit := by constructor <;> first | exact Unit | exact fun _ => Unit | exact fun _ _ => Unit

/-- Sizes are 1, and a cast gives no records. Nothing else returns. -/
instance : Calls Unit := by
  constructor <;> intros <;>
    first
    | exact ok 1#usize
    | exact ok (.Ok (Slice.from [] (by simp)))
    | exact fail .undef

/-- What a reader makes of its result: `none` for a panic, and `some none` for an error. -/
def outcome {α : Type} (r : Result (core.result.Result α anyhow.Error)) (n : α → Nat) : Option (Option Nat) :=
  (value r).map fun | .Ok a => some (n a) | .Err _ => none

/-- Four bytes with a string table of three and other sections of this kind. -/
def file : Slice Std.U8 := (Array.make 4#usize [0#u8,65#u8,0#u8,7#u8]).to_slice

def section_ (kind : Std.U32) (size : Std.U64) (link info : Std.U32) : bald_elf_abi.Shdr :=
  ⟨0#u32,kind,0#u64,0#u64,0#u64,size,link,info,0#u64,2#u64⟩

def sections (kind : Std.U32) (size : Std.U64) (link info : Std.U32) : Slice bald_elf_abi.Shdr :=
  (Array.make 2#usize [section_ 3#u32 3#u64 0#u32 0#u32,section_ kind size link info]).to_slice

/-- The bytes of the table that is linked, and an error for another section. -/
def Linked := [0#u32,1#u32].map fun link =>
  outcome (linked_strtab (σ := Unit) file (sections 6#u32 0#u64 0#u32 0#u32) (section_ 6#u32 0#u64 link 0#u32) (toStr "a",toStr "b",toStr "c"))
    (·.val.length)

/-- A cast of bytes to the end of the file, and one too many. -/
def Bytes := [4#usize,5#usize].map fun n => outcome (cast_slice (σ := Unit) U8.Insts.BytemuckPodPod file 0#u64 n (toStr "x")) (·.val.length)

/-- An empty section of definitions, with a link to its strings and with one to no section. -/
def Defined := [0#u32,9#u32].map fun link =>
  outcome (parse_verdef (σ := Unit) (toStr "a") file (sections 0x6ffffffd#u32 0#u64 link (if link = 0#u32 then 9#u32 else 0#u32))) (·.val.length)

/-- Entries of whole and of half symbols. -/
def Entries := [2#u64,3#u64].map fun size =>
  outcome (parse_versym (σ := Unit) (toStr "a") file (sections 0x6fffffff#u32 size 0#u32 0#u32)) fun o => o.elim 0 fun t => t.val.length+1

/-! Three definitions in one bucket: `AB`, a weak `A` and a strong `A`. All have the same hash. -/

def seen {α β : Type} (r : Result α) (f : α → β) : Option β := (value r).map f

def sym (at_ : Std.U32) (info : Std.U8) (index : Std.U16) : bald_elf_abi.Sym := ⟨at_,info,0#u8,index,0#u64,0#u64⟩
def buckets : GnuHash :=
  ⟨1#u32,5#u32,.Wide (Array.make 1#usize [18446744073709551615#u64]).to_slice,(Array.make 1#usize [1#u32]).to_slice,
    (Array.make 3#usize [100#u32,100#u32,101#u32]).to_slice⟩
def lookup : Lookup :=
  ⟨(Array.make 4#usize [sym 0#u32 0#u8 0#u16,sym 1#u32 16#u8 1#u16,sym 4#u32 32#u8 1#u16,sym 4#u32 16#u8 1#u16]).to_slice,
    (Array.make 6#usize [0#u8,65#u8,66#u8,0#u8,65#u8,0#u8]).to_slice,none,(Array.make 0#usize []).to_slice,1#usize,false,some buckets⟩
def text : Slice Std.U8 := (Array.make 1#usize [65#u8]).to_slice

/-- The symbol that `A` finds. -/
def RES6 : Option (Option Nat) := seen (lookup.find_hashed (σ := Unit) text 100#u32) (·.map UScalar.val)

/-- The first three candidates for the hash. -/
def HashChain : Option (List (Option Nat)) :=
  seen (do
    let c ← buckets.bucket 100#u32
    let (a,c) ← Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next c
    let (b,c) ← Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next c
    let (d,_) ← Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next c
    ok [a,b,d]) (·.map (·.map UScalar.val))

/-- Whether symbol 1, which is `AB`, passes for `A`. -/
def HashPrefix : Option Bool := seen (lookup.named 1#usize text) (·.isSome)

/-- Whether a filter word with bits 0 and 32 lets a hash through that has bits 1 and 32. -/
def HashFilter : Option Bool :=
  seen (GnuHash.may_have { buckets with bloom := .Wide (Array.make 1#usize [4294967297#u64]).to_slice } 32#u32) id

/-- Hash 64 asks for bits 0 and 2 of the second 64-bit word. -/
def HashWord : Option Bool :=
  seen (GnuHash.may_have { buckets with bloom := .Wide (Array.make 2#usize [0#u64,5#u64]).to_slice } 64#u32) id

/-- Whether no name has two definitions. `A` has two. -/
def HashRepeat : Option Bool := seen lookup.distinct id

/-! # Records and the map -/
open bald_dynamic.bald_dso_definitions (DsoSym KeyListBuilder bind)

def record (info : Std.U8) (size : Std.U64) : Result DsoSym := DsoSym.new ⟨1#u32,info,0#u8,1#u16,0#u64,size⟩ 0#u16 false none

/-- Whether the record of a weak symbol is weak. -/
def LibraryWeak := seen (record 32#u8 1#u64) (·.weak)

/-- The size of the symbol for `A` in the map: a weak one, or the strong one that has the version `A`. -/
def MapSettled := seen (do
  let weak ← record 32#u8 1#u64
  let strong ← record 16#u8 2#u64
  let m ← bind ⟨[]⟩ text false weak
  bind m text true strong) (·.entries.head?.map (·.2.size.val))

/-- The text of `A` with the version `A`. -/
def KeySpelled := seen (do
  let b ← KeyListBuilder.with_capacity 1#usize
  b.push text 0#usize false (some text)) (·.bytes.val.map (·.val))

/-- Whether `@A` has a second `@` behind the first. -/
def NameDoubled := seen (SharedObject.default_version.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut
  (Array.make 2#usize [64#u8,65#u8]).to_slice 0#usize) (·.1)

def header : bald_elf_abi.Ehdr := ⟨Array.repeat 16#usize 0#u8,0#u16,0#u16,0#u32,0#u64,0#u64,0#u64,0#u32,0#u16,0#u16,0#u16,0#u16,0#u16,0#u16⟩

/-- What symbol 0 asks for in a library without needed versions: the length of the name, and whether it is weak. -/
def ask (info : Std.U8) (index : Std.U16) : Option (Option (Nat × Bool)) := seen (do
  let keys ← KeyListBuilder.with_capacity 1#usize
  let part ← DynsymPart.new keys
  let library : Library (σ := Unit) :=
    ⟨toStr "a",text,header,
      .from [] (by simp),.from [] (by simp),(),some (Array.make 1#usize [index]).to_slice,.from [] (by simp),false⟩
  let read : Dynsyms (σ := Unit) := ⟨library,lookup.syms,lookup.strtab,0#usize⟩
  read.symbol 0#usize (sym 1#u32 info 0#u16) part) (·.2.refs.val.head?.map fun r => (r.«name».val.length,match r.kind with | .Weak => true | _ => false))

/-- A weak and a strong request. -/
def AskWeak := [ask 32#u8 0#u16,ask 16#u8 0#u16]

/-- A request whose index has the hidden bit and no version. -/
def AskHidden := ask 16#u8 32769#u16

/-- A library without anything. No lookup in it returns. -/
def bare : SharedObject (σ := Unit) :=
  ⟨0#usize,0#u32,false,false,false,false,false,"a",alloc.vec.Vec.new _,⟨(),none,false,⟨none⟩⟩,alloc.vec.Vec.new _,⟨[]⟩,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,false,false,none,false,false,false,0#u16,false,false,
    ⟨0#u8,false,.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩,0#u32,0#u32⟩

/-- A name without an `@` is not looked up a second time. -/
def PlainOnce := seen (first_definition.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared8Shared9DsoSym.call_once
  (core.iter.traits.collect.IntoIteratorVec (Unit × SharedObject (σ := Unit)))
  (false,bare,(Array.make 2#usize [64#u8,64#u8]).to_slice) ()) (·.isNone)

/-! # A definition and its section -/

/-- A library with an empty section 1, without a file for its contents, and with this alignment. -/
def owner (align : Std.U64) : SharedObject (σ := Unit) :=
  ⟨0#usize,0#u32,false,false,false,false,false,"",alloc.vec.Vec.new _,⟨(),none,false,⟨none⟩⟩,alloc.vec.Vec.new _,⟨[]⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,false,false,none,false,false,false,62#u16,false,false,
    ⟨0#u8,false,(Array.make 2#usize [section_ 0#u32 0#u64 0#u32 0#u32,{ section_ 8#u32 0#u64 0#u32 0#u32 with sh_addralign := align }]).to_slice,
      .from [] (by simp),.from [] (by simp)⟩,0#u32,0#u32⟩

def definition (kind : Std.U8) : DsoSym := ⟨0#u8,false,false,false,kind,false,1#u16,0#u64,8#u64,none⟩

/-- The alignment that address 8 has in a section with alignment 0. -/
def CopyAlign := seen ((owner 0#u64).copy_alignment (definition 1#u8)) UScalar.val

/-- Whether a variable and an indirect function can grow tentative storage. -/
def CommonGrows := [1#u8,10#u8].map fun kind => seen ((owner 1#u64).enlarges_common (definition kind)) id

/-- Whether an empty variable takes the place of tentative storage. -/
def CommonTaken := seen ((owner 1#u64).displaces_common (definition 1#u8)) id

/-- The range that the loader protects, of a header with 3 bytes in the file and 5 in memory. -/
def RelroRange := seen (relro (Array.make 1#usize [⟨0x6474e552#u32,4#u32,0#u64,16#u64,0#u64,3#u64,5#u64,1#u64⟩]).to_slice)
  (·.val.map fun r => (r.1.val,r.2.val))

/-- Whether a filter can shift hashes by 32 bits. -/
def HashShift := seen (GnuHash.parse (σ := Unit) (Array.make 28#usize [1#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,32#u8,0#u8,0#u8,0#u8,
  0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]).to_slice 1#usize false) (·.isSome)

/-- The highest index after a needed version with index 2 and the hidden bit. -/
def NeedHidden := seen (put_need (σ := Unit) (alloc.vec.Vec.new _) lookup.strtab ⟨1#u16,1#u16,1#u32,16#u32,0#u32⟩ ⟨0#u32,0#u16,32770#u16,1#u32,0#u32⟩) (·.val.length)

/-! # Libraries that Bald has to accept -/

/-- Whether Bald reads a symbol table of one symbol, all of whose symbols are local. -/
def AllLocal := outcome (dynsym (σ := Unit) (toStr "a") file header (sections 11#u32 1#u64 0#u32 1#u32)
  { section_ 11#u32 1#u64 0#u32 1#u32 with sh_entsize := 1#u64 } none false) fun _ => 0

def library (versym : Option (Slice Std.U16)) : Library (σ := Unit) :=
  ⟨toStr "a",file,header,.from [] (by simp),sections 6#u32 0#u64 0#u32 0#u32,(),versym,.from [] (by simp),false⟩

/-- Whether it reads a definition of the version `global`. -/
def PlainVersion := (value do
  let keys ← KeyListBuilder.with_capacity 1#usize
  let part ← DynsymPart.new keys
  let read : Dynsyms (σ := Unit) := ⟨library (some (Array.make 1#usize [1#u16]).to_slice),lookup.syms,lookup.strtab,0#usize⟩
  read.symbol 0#usize (sym 1#u32 16#u8 1#u16) part).map fun r => match r.1 with | .Ok _ => true | .Err _ => false

/-- Whether it reads a dynamic section of one entry. -/
def OneEntry := (value do
  let d ← DynamicEntries.Insts.CoreDefaultDefault.default
  (library none).read_dynamic (σ := Unit) { section_ 6#u32 16#u64 0#u32 0#u32 with sh_entsize := 16#u64 } d).map fun r =>
    match r.1 with | .Ok _ => true | .Err _ => false

/-- Whether `keys` takes the list of the parser if somebody has changed the definitions. -/
def KeysEdited := seen (do
  let one ← bald_par.Once.new Bool
  let two ← bald_par.RaceOnce.new Unit
  let three ← bald_par.RaceOnce.new bald_dso_definitions.Confirms
  bald_dso_definitions.Definitions.keys.closure.Insts.CoreOpsFunctionFnOnceTupleShared5Shared1SourceBool.call_once (σ := Unit) ⟨(),none,true,three⟩
    ⟨lookup,(),.from [] (by simp),.from [] (by simp),false,one,two,⟨.from [] (by simp),.from [] (by simp),0#usize⟩⟩) id

/-! # The rules of LLD -/

/-- What LLD mode makes of symbol 0 in a library whose version table has this one entry. -/
def lldRead (index : Std.U16) (y : bald_elf_abi.Sym) := (value do
  let keys ← KeyListBuilder.with_capacity 1#usize
  let part ← DynsymPart.new keys
  let library := { library (some (Array.make 1#usize [index]).to_slice) with lld := true }
  let read : Dynsyms (σ := Unit) := ⟨library,lookup.syms,lookup.strtab,0#usize⟩
  read.symbol 0#usize y part).map fun r => match r.1 with | .Ok _ => true | .Err _ => false

/-- A definition with the version index 1, which is not local. -/
def LocalVersion := lldRead 1#u16 (sym 1#u32 16#u8 1#u16)

/-- A request with a version index behind all needed versions. -/
def NeedGap := lldRead 2#u16 (sym 1#u32 16#u8 0#u16)

/-- Whether LLD mode reads a symbol table with one local symbol. -/
def LocalFirst := outcome (dynsym (σ := Unit) (toStr "a") file header (sections 11#u32 1#u64 0#u32 1#u32)
  { section_ 11#u32 1#u64 0#u32 1#u32 with sh_entsize := 1#u64 } none true) fun _ => 0

/-- A string table and one library with one needed version. -/
def needed : Slice Std.U8 := (Array.make 36#usize [0#u8,65#u8,0#u8,0#u8,
  1#u8,0#u8,1#u8,0#u8,1#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
  0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]).to_slice

/-- Whether LLD's check accepts it. -/
def NeedLast := outcome (bald_input_policy.versions.check (σ := Unit) (toStr "a") needed
  (Array.make 2#usize [section_ 3#u32 3#u64 0#u32 0#u32,{ section_ 0x6ffffffe#u32 32#u64 0#u32 1#u32 with sh_offset := 4#u64 }]).to_slice) fun _ => 0

end DynamicCases
