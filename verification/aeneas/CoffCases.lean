import Coff

/-! Observations of symbol records. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
namespace CoffCases

/-- Two records after three other bytes: a name in place in section 0xff01, or -255, and one in the string table with an auxiliary record. -/
def file (big : Bool) : Slice Std.U8 :=
  let text := [97#u8,98#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
  let last := if big then [255#u8,255#u8] else []
  let data := [9#u8,9#u8,9#u8] ++ text ++ [1#u8,2#u8,0#u8,0#u8] ++ [1#u8,255#u8] ++ last ++ [32#u8,0#u8,2#u8,1#u8] ++ List.replicate 20 7#u8
  if h : data.length ≤ Std.Usize.max then .from data h else .from [] (by simp)

/-- The value, section, type, class, number of auxiliary records and place of the first, and whether the second record is a symbol. -/
def first (big : Bool) : Option (List Int × Bool) :=
  let r := do
    match ← symbols.Records.new (file big) 3#usize 2#usize big with
    | some r => do
      let r ← symbols.Records.set_auxiliary r ⟨1#usize,2#usize⟩
      let a ← symbols.Records.at r 0#usize
      let b ← symbols.Records.at r 1#usize
      ok ([(a.value.val : Int),a.section_number.val,a.sym_type.val,a.storage_class.val,a.aux_count.val,a.at.val],b.value.val != 0)
    | none => fail .panic
  match r.match with | .ok a => some a | _ => none

def RecordPlace : Option (List Int × Bool) := first false
def BigSection : Option (List Int × Bool) := first true
def AuxiliaryRecord : Option (List Int × Bool) := first false

/-! ### A whole object -/

def little (n : Nat) (v : Nat) : List Std.U8 := (List.range n).map fun k => ⟨BitVec.ofNat 8 (v/256^k)⟩

def letters (s : String) (n : Nat) : List Std.U8 :=
  let l : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩
  l ++ List.replicate (n-l.length) 0#u8

def symbol (name_ : List Std.U8) (value sect type storage aux : Nat) : List Std.U8 :=
  name_ ++ little 4 value ++ little 2 sect ++ little 2 type ++ little 1 storage ++ little 1 aux

/-- A section with a long name, four bytes and a relocation. A function in it has an auxiliary record, and another symbol declares a section. -/
def wholeBytes : List Std.U8 :=
  little 2 0x8664 ++ little 2 1 ++ little 4 0 ++ little 4 74 ++ little 4 3 ++ little 4 0 ++
  letters "/4" 8 ++ little 8 0 ++ little 4 4 ++ little 4 60 ++ little 4 64 ++ little 4 0 ++ little 2 1 ++ little 2 0 ++ little 4 0x60500020 ++
  [1#u8,2#u8,3#u8,4#u8] ++ little 4 1 ++ little 4 2 ++ little 2 4 ++
  symbol (letters "f" 8) 2 1 32 2 1 ++ List.replicate 18 7#u8 ++ symbol (letters ".data$b" 8) 0xc0500040 0 0 104 0 ++
  little 4 15 ++ letters ".text$long" 11

def whole : Slice Std.U8 := if h : wholeBytes.length ≤ Std.Usize.max then .from wholeBytes h else .from [] (by simp)

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- What a result has if it is one. -/
def good {α : Type} : core.result.Result α anyhow.Error → Result α
  | .Ok a => ok a
  | .Err _ => fail .panic

def parsed (file : Slice Std.U8) : Result CoffObject := do
  let r ← ParsedHeaders.read "a" file
  let p ← good r
  let (r,p) ← ParsedHeaders.decode_symbols p
  let s ← good r
  let r ← ParsedHeaders.finish p s
  good r

def text (s : Slice Std.U8) : String := String.ofList (s.val.map fun b => Char.ofNat b.val)

/-- The names of both sections, the contents of the first and the flags of the second. -/
def sections : Option (String × String × List Nat × Nat) := value do
  let o ← parsed whole
  let v ← section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref o.sections
  let a ← Slice.index_usize v 0#usize
  let b ← Slice.index_usize v 1#usize
  let s ← CoffObject.section_name_at o 0#usize
  let t ← CoffObject.section_name_at o 1#usize
  let d ← CoffObject.section_data o a
  ok (text s,text t,d.val.map (·.val),b.characteristics.val)

/-- Value and section of the function, and the section of the other symbol. -/
def named : Option (Nat × Int × Int) := value do
  let o ← parsed whole
  let a ← symbols.Symbols.at o.symbols 0#usize
  let b ← symbols.Symbols.at o.symbols 2#usize
  ok (a.value.val,a.section_number.val,b.section_number.val)

/-- Offset, symbol and type of the relocation. -/
def relocation : Option (Nat × Nat × Nat) := value do
  let o ← parsed whole
  let it ← CoffObject.relocs o 0#usize
  let (r,_) ← core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorSliceIter (Array Std.U8 10#usize))
    bald_coff_types.RelocationTable.iter.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU810Reloc it
  match r with
  | some r => ok (r.virtual_address.val,(show Std.U32 from r.symbol).val,r.rtype.val)
  | none => fail .panic

def HeaderRows := named
def DeclaredSection := named
def AuxiliarySkip := named
def DeclaredFlags := sections
def LongStart := sections
def LongRank := sections
def InlineEnd := sections
def VirtualData := sections
def RelocationType := relocation

/-! ### Options -/

def firstText : List Std.U8 := letters " /export:f " 11
def secondText : List Std.U8 := letters " /include:\"g\" -x " 17

/-- Two `.drectve` sections with these texts, and a symbol that declares a third. -/
def optionBytes : List Std.U8 :=
  let part (size at_ : Nat) := letters ".drectve" 8 ++ little 8 0 ++ little 4 size ++ little 4 at_ ++ little 12 0 ++ little 4 0x100a00
  little 2 0x8664 ++ little 2 2 ++ little 4 0 ++ little 4 128 ++ little 4 1 ++ little 4 0 ++ part 11 100 ++ part 17 111 ++
  firstText ++ secondText ++ symbol (letters ".drectve" 8) 0 0 0 104 0 ++ little 4 4

/-- How many options there are, and where those begin that count. -/
def options : Option (Nat × Nat) := value do
  let o ← parsed (if h : optionBytes.length ≤ Std.Usize.max then .from optionBytes h else .from [] (by simp))
  ok (o.notes.directives.val.length,o.notes.directive_start.val)

def OptionsDeclared := options
def OptionsLast := options

/-! ### The index of the symbols -/

/-- A defined symbol, an undefined one, common storage and a weak symbol with its auxiliary record. -/
def nameBytes : List Std.U8 :=
  let part := letters ".text" 8 ++ little 28 0 ++ little 4 0x60500020
  little 2 0x8664 ++ little 2 1 ++ little 4 0 ++ little 4 60 ++ little 4 5 ++ little 4 0 ++ part ++
  symbol (letters "f" 8) 0 1 32 2 0 ++ symbol (letters "u" 8) 0 0 32 2 0 ++ symbol (letters "c" 8) 4 0 0 2 0 ++ symbol (letters "w" 8) 0 0 0 105 1 ++
  little 4 1 ++ little 4 3 ++ little 10 0 ++ little 4 4

/-- The rows of external, undefined and weak symbols, and whether there is common storage. -/
def index : Option (List Nat × List Nat × List Nat × Bool) := value do
  let o ← parsed (if h : nameBytes.length ≤ Std.Usize.max then .from nameBytes h else .from [] (by simp))
  match o.symbols.index with
  | some x => ok (x.externals.val.map (·.index.val),x.undefined.val.map (·.val),x.weaks.val.map (·.val),x.common)
  | none => fail .panic

def IndexUndefined := index
def IndexWeak := index

/-- The rows of the external symbols of the first object, whose index is made again. -/
def IndexAgain : Option (List Nat) := value do
  let o ← parsed whole
  let x ← CoffObject.symbol_index o
  ok (x.externals.val.map (·.index.val))

/-- The digit `b` of base 64. -/
def Base64Digit : Option (Option Nat) := value do
  let o ← bald_coff_types.sections.base64_digit 98#u8
  ok (o.map (·.val))

/-- Where the last string ends. -/
def StringEnd : Option (Option Nat) := value do
  let t ← StringTable.new 0#usize (Array.make 6#usize [6#u8,0#u8,0#u8,0#u8,97#u8,0#u8]).to_slice
  ok (t.last_nul.map (·.val))

/-- Three symbols `@feat.00`, of which the last is not absolute. -/
def featureBytes : List Std.U8 :=
  let part := letters ".text" 8 ++ little 28 0 ++ little 4 0x60500020
  let feature (n sect : Nat) := symbol (letters "@feat.00" 8) n sect 0 3 0
  little 2 0x8664 ++ little 2 1 ++ little 4 0 ++ little 4 60 ++ little 4 3 ++ little 4 0 ++ part ++ feature 0x4800 0xffff ++ feature 0x11 0xffff ++ feature 0x800 1 ++ little 4 4

/-- What `@feat.00` says of the object. -/
def features : Option Nat := value do
  let o ← parsed (if h : featureBytes.length ≤ Std.Usize.max then .from featureBytes h else .from [] (by simp))
  let v ← CoffObject.features o
  ok v.val

/-- The length of its first name. -/
def SymbolName : Option Nat := value do
  let o ← parsed (if h : featureBytes.length ≤ Std.Usize.max then .from featureBytes h else .from [] (by simp))
  let t ← o.symbols.at 0#usize
  let v ← CoffObject.symbol_name o t
  ok v.val.length

def FeatureLast := features
def FeatureAbsolute := features

/-! ### COMDAT sections and a weak symbol -/

/-- Two COMDAT sections, of which the second follows the first, whose leader comes right after its definition. Then a weak symbol. -/
def groupBytes : List Std.U8 :=
  let part (name_ : String) := letters name_ 8 ++ little 28 0 ++ little 4 0x60501020
  let defines (name_ : String) (n sum parent choice : Nat) := symbol (letters name_ 8) 0 n 0 3 1 ++ little 8 0 ++ little 4 sum ++ little 2 parent ++ little 1 choice ++ little 3 0
  little 2 0x8664 ++ little 2 2 ++ little 4 0 ++ little 4 100 ++ little 4 7 ++ little 4 0 ++ part ".text" ++ part ".xdata" ++
  defines ".text" 1 0x04030201 0 2 ++ symbol (letters "f" 8) 0 1 32 2 0 ++ defines ".xdata" 2 0 1 5 ++
  symbol (letters "w" 8) 0 0 0 105 1 ++ little 4 2 ++ little 4 3 ++ little 10 0 ++ little 4 4

def group : Slice Std.U8 := if h : groupBytes.length ≤ Std.Usize.max then .from groupBytes h else .from [] (by simp)

/-- Section, checksum or parent, next symbol, selection and leader (1 for an external one) of each definition. -/
def shownDefinitions (defs : Slice comdats.ComdatDefinition) : List (List Nat) := defs.val.map fun d =>
  [d.«section».val,(core.num.U32.from_le_bytes d.detail).val,d.next.val,d.selection.val,match d.leader with | .External => 1 | .Local => 2 | .Elsewhere => 3]

/-- The definitions that parsing notes. -/
def definitions : Option (List (List Nat)) := value do
  let o ← parsed group
  match o.symbols.comdats with
  | some defs => ok (shownDefinitions defs)
  | none => fail .panic

/-- The ones that Bald finds later. -/
def later : Option (List (List Nat)) := value do
  let o ← parsed group
  let defs ← CoffObject.comdat_definitions o
  ok (shownDefinitions defs)

def ComdatAgain := later
def ComdatPlace := later

/-- The index of the symbol that a weak one falls back to, and how to look for its name. -/
def weak : Option (Option (Nat × Nat)) := value do
  let o ← parsed group
  let w ← CoffObject.weak_external o 5#u32
  ok (w.map fun (i,n) => ((show Std.U32 from i).val,n.val))

def ComdatSelection := definitions
def ComdatParent := definitions
def ComdatLeader := definitions
def ComdatStart := definitions
def WeakSearch := weak
def WeakRecord := weak

/-! ### An import record -/

/-- `_f@8` of `a.dll`, whose export has the name without decoration. -/
def recordBytes : List Std.U8 :=
  little 2 0 ++ little 2 0xffff ++ little 2 0 ++ little 2 0x14c ++ little 4 0 ++ little 4 11 ++ little 2 7 ++ little 2 12 ++ letters "_f@8" 5 ++ letters "a.dll" 6

def record : Slice Std.U8 := if h : recordBytes.length ≤ Std.Usize.max then .from recordBytes h else .from [] (by simp)

/-- The names of symbol, library and export, and the hint. -/
def imported : Option (String × String × String × Nat) := value do
  let r ← bald_coff_archive.parse_short_import_ref record
  let r ← good r
  ok (text r.«name»,text r.dll,text r.import_name,r.ordinal_or_hint.val)

def ImportHint := imported
def ImportDecorated := imported
def ImportPrefix := imported
def ImportCut := imported

/-! ### A library -/

/-- A header of a member. -/
def header (name_ size : String) : List Std.U8 := spaces name_ 48 ++ spaces size 10 ++ [96#u8,10#u8]
where spaces (s : String) (n : Nat) : List Std.U8 := letters s s.length ++ List.replicate (n-s.length) 32#u8

/-- A table of long names, and a member of twelve bytes. -/
def libraryBytes : List Std.U8 := letters "!<arch>\n" 8 ++ header "//" "3" ++ [1#u8,2#u8,3#u8,10#u8] ++ header "a.o/" "12" ++ List.replicate 12 5#u8

def library : Slice Std.U8 := if h : libraryBytes.length ≤ Std.Usize.max then .from libraryBytes h else .from [] (by simp)

/-- Name and size of what is at a place, whether it is a table, and where the next header is. -/
def member (at_ : Std.Usize) : Option (String × Nat × Bool × Nat) := value do
  let r ← bald_coff_archive.stored library at_ false
  let t ← good r
  let table ← bald_coff_archive.is_linker_member t.«name»
  ok (text t.«name»,t.body.val.length,table,t.next.val)

def ArchiveTable := member 8#usize
def ArchiveSize := member 72#usize
def ArchiveNext := member 72#usize

/-- What an import record is in a library: 1 for an object, 2 for an import record and 3 for neither. -/
def ArchiveImport : Option Nat := value do
  let r ← bald_coff_archive.contents record
  match r with
  | .Ok (.Coff _) => ok 1
  | .Ok (.Import _) => ok 2
  | _ => ok 3

end CoffCases
