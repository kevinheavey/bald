import LinkBuckets
import LinkDefinitionIndex
import LinkOnce
import LinkSteady
import IndexedList
import DynScriptInsert
import LinkScriptKeep
import LinkScriptCommon
import LinkCfiStream
import LinkLegacy
import LinkProperty
import LinkNote
import LinkStringUnits

/-! Static ELF64. Names are length-sensitive base-257 numbers, with no
hashing. Local labels can locate an input section even when its weak
global definition loses. The input reader never sees an output file. -/
namespace LinkObjects
open LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects

abbrev ResultOf := Except String

def key (name : List Nat) := name.foldl (fun n b => n * 257 + b + 1) 0

/-- Gather seven characters in a machine word before each step of the large
number: `done * scale + part` is the key so far. -/
private def gather (done part scale : Nat) : List Nat → Nat
  | [] => done * scale + part
  | b::bs =>
    if scale < 257^6 then gather done (part * 257 + b + 1) (scale * 257) bs
    else gather (done * (scale * 257) + (part * 257 + b + 1)) 0 1 bs

private theorem gather_eq (name : List Nat) (done part scale : Nat) :
    gather done part scale name = name.foldl (fun n b => n * 257 + b + 1) (done * scale + part) := by
  induction name generalizing done part scale with
  | nil => rfl
  | cons b bs ih =>
    have step : done * (scale * 257) + (part * 257 + b + 1) = (done * scale + part) * 257 + b + 1 := by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    rw [gather,List.foldl_cons,← step]
    split
    · exact ih ..
    · simpa using ih (done * (scale * 257) + (part * 257 + b + 1)) 0 1

private def gathered (name : List Nat) := gather 0 0 1 name

@[csimp] theorem key_gathered : key = gathered := by
  funext name
  simp [key,gathered,gather_eq]

inductive ReadMode where
  | certificate
  | reference
  | runtime
  /-- Preserve GOT field widths and symbol dependencies through GC.
  The PIC planner redirects the field to a slot or relaxes it. -/
  | pic
  /-- Preserve GOT uses while lowering local-exec TLS and compacting live FDEs. -/
  | picRuntime
  deriving BEq

-- A local reference is identified by its input symbol table slot, even
-- for an unnamed section symbol. Keep these out of the GNU archive index.
-- Every nonempty byte string ends in a base-257 digit from 1 to 256.
-- Reserve positive multiples of the radix for locals.
def localKey (file index : Nat) := (file * 2^32 + index + 1) * 257
def external (k : Nat) := k % 257 != 0

structure Part where
  block : Block
  size : Nat
  flags : Nat
  zeroFill : Bool
  name : List Nat
  alignment : Nat
  labels : List Symbol
  stride : Nat
  /-- Input offsets and raw ELF codes of the GOT fields. -/
  got : List (Nat × Nat)
  note : Bool
  /-- SORT_BY_ALIGNMENT sees the original input, even if SUBALIGN
  subsequently replaces its placement requirement. -/
  inputAlignment : Option Nat := none

def shnAbs := 0xfff1
export LinkIndex (inputAbs inputCommon inputLargeCommon isCommon)

/-- Largest power of two with a positive multiple below the reference
linker's exclusive virtual address bound. -/
abbrev maxAlignment : Nat := 2^46

def fromSymbol (file i : Nat) (sym : Symbol) : Defn :=
  let k := if sym.binding = 0 then localKey file i else key sym.name
  ⟨k,sym.sect + LinkIndex.stride * file,sym.value,sym.binding,sym.size,
    -- STT_OBJECT and STT_COMMON both request object storage for either COMMON index.
    if isCommon sym.sect then 1 else sym.kind,
    if isCommon sym.sect then some sym.name else none⟩

/-- A non-file SHN_ABS symbol retains a file-qualified identity for
winner selection and a zero base for address arithmetic. -/
structure Absolute where
  defn : Defn
  symbol : Symbol

def constants (file : Nat) (f : FileInfo) :=
  f.symbols.toList.indexed.filterMap fun (i,s) =>
    if s.sect == inputAbs && s.kind != 4 then some (Absolute.mk (fromSymbol file i s) s)
    else none

structure UnitFile where
  object : Object
  parts : List Part
  absolute : List Absolute

def kindOf : Nat → ResultOf Kind
  | 1 => return .abs64
  | 2 => return .pc32
  | 4 => return .plt32
  | 10 => return .abs32
  | 11 => return .signed32
  | 12 => return .abs16
  | 13 => return .pc16
  | 14 => return .abs8
  | 15 => return .pc8
  | 24 => return .pc64
  | 32 => return .size32
  | 33 => return .size64
  | _ => throw "unsupported x86-64 relocation"

structure SizeSite where
  sectionId : Nat
  offset : Nat
  key : Nat
  wide : Bool
  addend : Int
  deriving DecidableEq

def tablesFor (file : FileInfo) (sec : Section) : List Section :=
  file.sections.toList.filter fun t =>
    t.info == sec.index && t.relocations

def offsetsOf (tables : List Section) :=
  tables.flatMap fun t =>
    if t.kind == 4 then (List.range (t.size / 24)).map fun j => t.start + j * 24
    else []

def rowOffsets (file : FileInfo) (sec : Section) :=
  offsetsOf (tablesFor file sec)

/-- NONE occupies no bytes and may be at the end of the section.
We read its symbol dependency separately from the write sites. -/
def skipRow (b : ByteArray) (sec : Section) (p : Nat) : Bool :=
  number b (p+8) 4 == 0 && number b p 8 ≤ sec.size

def activeRows (b : ByteArray) (sec : Section) (ps : List Nat) :=
  ps.filter fun p => !skipRow b sec p

/-- NONE has no field. Every other write to a note must leave the
owner, type, lengths and record padding intact. The usual RELA and
symbol checks still apply when decoding the sites. -/
def noteFields (b : ByteArray) (sec : Section) (ps : List Nat) :=
  (activeRows b sec ps).all fun p =>
    number b 18 2 == 62 && (kindOf (number b (p+8) 4)).toOption.any fun k =>
      LinkNote.descriptor b (sec.start+sec.size) (sec.start+number b p 8)
        k.form.width (sec.size/12) sec.start

abbrev RelocRow := Sum Site SizeSite

def SizeSite.site (s : SizeSite) : Site :=
  ⟨s.sectionId,s.offset,if s.wide then .size64 else .size32,some s.key,s.addend,false⟩

/-- The history checker tracks size-only invalidations and LLD mode
separately. Both consumers decode and bound the same ELF field first. -/
def classify (mode : ReadMode) (id off : Nat) (kind : Kind) (k : Nat) (addend : Int)
    (weakUndef : Bool) : RelocRow :=
  if mode == .certificate && kind.isSize then
    .inr ⟨id, off, k, decide (kind = .size64), addend⟩
  else .inl ⟨id, off, kind, some k, addend, mode == .reference && weakUndef⟩

theorem classify_exact (mode id off kind k addend weakUndef) :
    (classify mode id off kind k addend weakUndef).elim (fun a => a) SizeSite.site =
      ⟨id, off, kind, some k, addend, mode == .reference && weakUndef⟩ := by
  cases mode <;> cases kind <;> rfl

/-- GNU C++ inline variables commonly use a unique object binding in
a COMDAT. The static linker keeps its binding in the output and applies
strong definition rules after group selection. -/
def externalBinding (mode : ReadMode) (sym : Symbol) :=
  sym.binding == 1 || sym.binding == 2 ||
    (mode == .reference && sym.binding == 10 && sym.kind == 1 &&
      sym.sect > 0 && sym.sect < 0x100000000)

def rowKey (mode : ReadMode) (idx : Nat) (file : FileInfo) (index : Nat) (sym : Symbol) :
    ResultOf Nat :=
  if sym.binding == 0 && mode == .reference then do
    need (index != 0 && index < 2^32 && sym.sect > 0 && (sym.sect < file.sections.size ||
      (sym.sect == inputAbs && sym.kind != 4)))
      "invalid local target"
    pure (localKey idx index)
  else do
    need (externalBinding mode sym) "expected external binding"
    pure (key sym.name)

def weakZero (sym : Symbol) :=
  sym.binding == 2 && sym.sect == 0 && LinkReserved.ordinary sym.name

def markersIn (b : ByteArray) (sec : Section) (ps : List Nat) :=
  ps.filter fun p => skipRow b sec p && number b (p+12) 4 != 0

def markerPositions (b : ByteArray) (f : FileInfo) (sec : Section) :=
  markersIn b sec (rowOffsets f sec)

def readMarker (idx : Nat) (b : ByteArray) (f : FileInfo) (p : Nat) : ResultOf Ref := do
  let i := number b (p+12) 4
  let some sym := f.symbols[i]? | throw "bad marker symbol index"
  let k ← rowKey .reference idx f i sym
  return ⟨k,weakZero sym⟩

def readMarkers (mode : ReadMode) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (sec : Section) (ps : List Nat) : ResultOf (List Ref) :=
  match mode with
  | .certificate => .ok []
  | .reference | .runtime | .pic | .picRuntime => (markersIn b sec ps).mapM (readMarker idx b f)

/-- Symbol table slot zero is reserved. Also check st_name itself,
since a nonzero string offset can still decode to an empty name. -/
def nullEntry (b : ByteArray) (f : FileInfo) (sym : Symbol) : Bool :=
  (f.sections[f.table]?).any (fun st => number b st.start 4 == 0) &&
    sym.name.isEmpty && sym.info == 0 && sym.other == 0 && sym.sect == 0 &&
    sym.value == 0 && sym.size == 0

def readRow (mode : ReadMode) (idx : Nat) (b : ByteArray) (file : FileInfo)
    (sec : Section) (id p : Nat) : ResultOf RelocRow := do
  let off := number b p 8
  let code := number b (p+8) 4
  let index := number b (p+12) 4
  let some sym := file.symbols[index]? | throw "bad symbol index"
  let addend := signed64 (number b (p+16) 8)
  let kind ← kindOf code
  need (off + kind.form.width ≤ sec.size) "out-of-section relocation"
  if mode == .reference && index == 0 then
    return .inl ⟨id,off,kind,none,addend,false⟩
  let k ← rowKey mode idx file index sym
  let dest := if mode == .reference then LinkLegacy.destination b file sec p else off
  return classify mode id dest kind k addend (weakZero sym)

def gotDeclaration (sym : Symbol) :=
  sym.sect == 0 && sym.info == 16 && sym.other == 0 &&
    sym.name == "_GLOBAL_OFFSET_TABLE_".toList.map Char.toNat

/-- GOTPC32 and GOTPC64 name the table itself. GOTOFF64 and
PLTOFF64 in a closed static link measure a definition from that
base. None of these four references needs a per-symbol slot. -/
def gotBaseRef (code : Nat) := code == 26 || code == 29
def fromGot (code : Nat) := code == 25 || code == 31
def needsBase (code : Nat) := gotBaseRef code || fromGot code

/-- An initial-exec slot holds an offset from the thread pointer. The
object pass already rewrites MOV and ADD, so only other instructions
still read a slot here. -/
def gotTp (code : Nat) := code == 22 || code == 44 || code == 47 || code == 50

/-- DTPOFF outside code measures from the start of the TLS block. The
PIC planner records the raw code, since the site itself has no base. -/
def moduleOffset (code : Nat) := code == 17 || code == 21
def slotless (code : Nat) := needsBase code || moduleOffset code

def gotKind : Nat → Option Kind
  | 3 => some .signed32                  -- GOT32
  | 9 | 26 | 41 | 42 => some .pc32       -- GOTPCREL, GOTPC32, GOTPCRELX
  | 43 | 46 | 49 => some .pc32           -- CODE_4/5/6_GOTPCRELX, kept indirect
  | 25 | 27 | 30 | 31 => some .abs64     -- GOTOFF64, GOT64, GOTPLT64, PLTOFF64
  | 28 | 29 => some .pc64                -- GOTPCREL64, GOTPC64
  | 22 | 44 | 47 | 50 => some .pc32      -- GOTTPOFF, CODE_4/5/6_GOTTPOFF
  | 17 => some .abs64                    -- DTPOFF64
  | 21 => some .signed32                 -- DTPOFF32
  | _ => none

def gotEntries (b : ByteArray) (ps : List Nat) : List (Nat × Nat) :=
  ps.filterMap fun p =>
    let code := number b (p+8) 4
    if (gotKind code).isSome then some (number b p 8,code) else none

def gotRows (b : ByteArray) (f : FileInfo) (sec : Section) :=
  gotEntries b (rowOffsets f sec)

def picRow (idx : Nat) (b : ByteArray) (file : FileInfo)
    (sec : Section) (id p : Nat) : ResultOf RelocRow := do
  let code := number b (p+8) 4
  let some kind := gotKind code |
    return ← readRow .reference idx b file sec id p
  let index := number b (p+12) 4
  let some sym := file.symbols[index]? | throw "bad GOT symbol index"
  let off := number b p 8
  need (off + kind.form.width ≤ sec.size) "out-of-section GOT relocation"
  need ((gotTp code || moduleOffset code) == (sym.kind == 6)) "inconsistent TLS relocation"
  let addend := signed64 (number b (p+16) 8)
  if gotBaseRef code then
    need (gotDeclaration sym) "expected _GLOBAL_OFFSET_TABLE_ for GOTPC"
    return .inl ⟨id,off,kind,none,addend,false⟩
  let k ← rowKey .reference idx file index sym
  return .inl ⟨id,off,kind,some k,addend,weakZero sym⟩

def isTls (flags : Nat) := flags &&& 0x400 != 0

/-- Accesses with a paired call or descriptor. An executable has no
module index to pass to __tls_get_addr, so they must be rewritten. -/
def dynamicTls (code : Nat) := [19,20,34,35,45,48,51].contains code

/-- Local-exec fields use the ordinary signed/wide writer once the TLS
layout is known. Reject address uses of a TLS declaration here. The
runtime planner also checks declaration types against the winner. -/
def runtimeRow (idx : Nat) (b : ByteArray) (file : FileInfo)
    (sec : Section) (id p : Nat) : ResultOf RelocRow := do
  let code := number b (p+8) 4
  let index := number b (p+12) 4
  let some sym := file.symbols[index]? | throw "bad symbol index"
  need (!dynamicTls code) "unrecognized TLS instruction sequence"
  if code != 23 && code != 18 then
    let tls := sym.kind == 6 || file.sections[sym.sect]?.any (fun s => isTls s.flags)
    need (!tls || code == 32 || code == 33) "expected TLS relocation"
    return ← readRow .reference idx b file sec id p
  need (sym.kind == 6) "expected STT_TLS for TPOFF"
  let k ← rowKey .reference idx file index sym
  let kind : Kind := if code == 23 then .signed32 else .abs64
  let off := number b p 8
  need (off + kind.form.width ≤ sec.size) "out-of-section TLS relocation"
  return .inl ⟨id,off,kind,some k,signed64 (number b (p+16) 8),false⟩

def coversByte (a : Site) (i : Nat) := decide (a.offset ≤ i ∧ i < a.offset + a.kind.form.width)

def literal (b : ByteArray) (sec : Section) (id i : Nat) : Site :=
  ⟨id, i, .literal, none, bytes b (sec.start+i), false⟩

/-- Keep SIZE distinct from absolute fields, including when marking
the bytes that must not also be copied as literals. -/
def completeSites (b : ByteArray) (sec : Section) (id : Nat)
    (rs : List Site) (sizes : List SizeSite) :=
  let gap := fun i => !rs.any (fun r => coversByte r i) && !sizes.any (fun r =>
    decide (r.offset ≤ i ∧ i < r.offset + (if r.wide then 8 else 4)))
  rs ++ ((List.range sec.size).filter gap).map (literal b sec id)

/-- A pointer table can have a relocation at every word. Mark their
byte positions once before copying the uncovered bytes. Preserve the
original site list, including any overlaps for the validator to reject. -/
def indexedSites (b : ByteArray) (sec : Section) (id : Nat)
    (rs : List Site) (sizes : List SizeSite) :=
  if rs.isEmpty && sizes.isEmpty then (List.range sec.size).map (literal b sec id) else
  let marked := Std.HashSet.ofList ((rs.flatMap fun r =>
    List.range' r.offset r.kind.form.width) ++ (sizes.flatMap fun r =>
    List.range' r.offset (if r.wide then 8 else 4)))
  rs ++ ((List.range sec.size).filter fun i => !marked.contains i).map (literal b sec id)

@[csimp] theorem completeSites_indexed : completeSites = indexedSites := by
  funext b sec id rs sizes
  unfold completeSites indexedSites
  split
  · rename_i empty
    simp only [Bool.and_eq_true, List.isEmpty_iff] at empty
    simp [empty.1, empty.2]
    rw [List.filter_eq_self.mpr (by simp)]
  · dsimp only
    congr 3
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [Std.HashSet.contains_ofList, coversByte]

/-- A slot holds an address or an offset from the thread pointer.
Local-exec fields and TLS declaration checks belong to the runtime reader. -/
def picRuntimeRow (idx : Nat) (b : ByteArray) (file : FileInfo)
    (sec : Section) (id p : Nat) : ResultOf RelocRow := do
  let code := number b (p+8) 4
  if (gotKind code).isNone then return ← runtimeRow idx b file sec id p
  let some sym := file.symbols[number b (p+12) 4]? | throw "bad GOT symbol index"
  need (gotTp code || moduleOffset code || sym.kind != 6 && !file.sections[sym.sect]?.any (fun s => isTls s.flags))
    "expected TLS relocation"
  picRow idx b file sec id p

def readSites (mode : ReadMode) (idx : Nat) (b : ByteArray) (file : FileInfo) (sec : Section) (id : Nat)
    (tables : List Section) (ps : List Nat) : ResultOf (List Site × List SizeSite) := do
  if sec.kind == 8 then
    need (!tables.any fun t => t.size > 0) "relocation applied to NOBITS"
    return ([],[])
  need (tables.all fun t => t.kind == 4 && t.stride == 24 &&
    t.size % 24 == 0 && t.link == file.table) "expected RELA"
  let positions := match mode with
    | .reference | .runtime | .pic | .picRuntime => activeRows b sec ps
    | .certificate => ps
  let row := match mode with
    | .pic => picRow idx b file sec id
    | .picRuntime => picRuntimeRow idx b file sec id
    | .runtime => runtimeRow idx b file sec id
    | _ => readRow mode idx b file sec id
  let rows ← positions.mapM row
  let rs := rows.filterMap Sum.getLeft?
  let sizes := rows.filterMap Sum.getRight?
  return (completeSites b sec id rs sizes, sizes)

def sitesOf (mode : ReadMode) (idx : Nat) (b : ByteArray) (file : FileInfo) (sec : Section) (id : Nat) :=
  readSites mode idx b file sec id (tablesFor file sec) (rowOffsets file sec)

structure Metadata where
  object : Object
  strings : Section

abbrev Declaration := Option Defn × Option Ref

def readDeclaration (idx : Nat) (mode : ReadMode) (f : FileInfo) (row : Nat × Symbol) : ResultOf Declaration := do
  let (i,sym) := row
  let defn := fromSymbol idx i sym
  if sym.binding == 0 then
    -- objcopy can change the binding without clearing the visibility.
    -- The binding keeps these names private, including absolute labels.
    if mode == .reference && sym.sect == inputAbs then
      if sym.kind == 4 then return (none,none)
      need (i > 0 && sym.kind ≤ 2 && sym.other ≤ 3) "unsupported local absolute"
      return (some defn,none)
    if mode == .reference && sym.sect != 0 then
      if let some sec := f.sections[sym.sect]? then
        if sec.flags &&& 2 != 0 then
          need (i > 0 && sym.value + sym.size ≤ sec.size &&
            sym.kind ≤ 3 && sym.other ≤ 3)
            "unsupported local symbol"
          return (some defn,none)
    return (none,none)
  need (externalBinding mode sym && !sym.name.isEmpty &&
    (sym.other == 0 || (mode == .reference && (sym.other == 1 || (sym.other == 2 || sym.other == 3)))) &&
    (sym.kind ≤ 2 || (mode == .reference && sym.kind == 5 &&
      (isCommon sym.sect && sym.binding == 1))))
    "unsupported external symbol or visibility"
  let k := key sym.name
  let weak := sym.binding == 2
  if sym.sect == 0 then return (none,some ⟨k,weak⟩)
  if mode == .reference && sym.sect == inputAbs then return (some defn,none)
  if mode == .reference && isCommon sym.sect then
    need (sym.binding == 1 && (sym.kind == 1 || sym.kind == 5) &&
      sym.value > 0 && maxAlignment % sym.value == 0) "unsupported COMMON declaration"
    return (some defn,none)
  let some sec := f.sections[sym.sect]? | throw "bad definition section"
  need (sym.value + sym.size ≤ sec.size) "out-of-section symbol"
  return (some defn,none)

/-- GNU as uses an unnamed local STT_SECTION when a COMDAT signature
is the section itself, for example .stapsdt.base in libsupc++.a. -/
def groupName (b : ByteArray) (f : FileInfo) (sym : Symbol) : ResultOf (List Nat) := do
  if !sym.name.isEmpty then return sym.name
  need (sym.info == 3 && sym.other == 0 && sym.value == 0 && sym.size == 0 && sym.sect > 0)
    "invalid section group signature"
  let some sec := f.sections[sym.sect]? | throw "bad group signature section"
  let some names := f.sections[sectionNames b]? | throw "missing group section names"
  need (names.kind == 3 && names.start+names.size ≤ b.size) "invalid group section names"
  nameAt b names (number b (number b 40 8 + 64*sec.index) 4)

def readGroupAs (flags idx : Nat) (b : ByteArray) (f : FileInfo) (sec : Section) : ResultOf Group := do
  need (sec.link == f.table && sec.size ≥ 8 && sec.size % 4 == 0 &&
    number b sec.start 4 == flags) "invalid ELF section group"
  let some sym := f.symbols[sec.info]? | throw "bad group signature"
  let signature ← groupName b f sym
  let members := (List.range (sec.size/4 - 1)).map fun j =>
    number b (sec.start+4+j*4) 4
  need (!signature.isEmpty && members.all fun n =>
    decide (0 < n ∧ n < f.sections.size)) "out-of-file section group member"
  return ⟨key signature,members.map (· + LinkIndex.stride * idx)⟩

def readGroup := readGroupAs 1

/-- Partition every SHT_GROUP before decoding. The second reader
accepts only zero, so unknown flags cannot silently become ordinary. -/
def groupHeaders (b : ByteArray) (f : FileInfo) (comdat : Bool) :=
  f.sections.toList.filter fun s => s.kind == 17 && (number b s.start 4 == 1) == comdat

/-- The symbol table's sh_info is the index of its first nonlocal row,
or the row count when all symbols are local. Missing tables have no prefix. -/
def firstNonlocal (f : FileInfo) : Nat :=
  ((f.sections[f.table]?).map (·.info)).getD 0

def orderedBindings (f : FileInfo) : Bool :=
  let first := firstNonlocal f
  0 < first && first ≤ f.symbols.size &&
    f.symbols.toList.indexed.all fun (i,s) => decide (i < first) == (s.binding == 0)

def tlsBinding (s : Symbol) :=
  (s.other == 0 || (s.other == 2 && s.binding != 0)) &&
    s.binding ≤ 2 && (s.binding == 0 || !s.name.isEmpty)

def runtimeDeclaration (idx : Nat) (f : FileInfo) (row : Nat × Symbol) : ResultOf Declaration := do
  let (i,sym) := row
  -- GNU as emits this declaration for local-exec code even though
  -- no GOT slot is used. Actual relocation targets still need a winner.
  if gotDeclaration sym then
    return (none,none)
  let tls := f.sections[sym.sect]?.any (fun s => isTls s.flags)
  if sym.kind != 6 then
    need (!tls || (sym.binding == 0 && sym.kind == 3 && sym.name.isEmpty))
      "non-TLS symbol in TLS section"
    return ← readDeclaration idx .reference f row
  need (tlsBinding sym) "unsupported TLS binding or visibility"
  if sym.sect == 0 then
    need (sym.binding != 0 && sym.value == 0) "invalid undefined TLS declaration"
    return (none,some ⟨key sym.name,sym.binding == 2⟩)
  need (tls && f.sections[sym.sect]?.any (fun sec => sym.value + sym.size ≤ sec.size))
    "STT_TLS outside TLS section"
  return (some (fromSymbol idx i sym),none)

def visibilityRequests (f : FileInfo) :=
  f.symbols.toList.filterMap fun s =>
    if s.binding != 0 && s.other != 0 then some (s.name,s.other) else none

/-- Only the dynamic writer has a lowering for GNU indirect functions.
An IFUNC definition names the resolver, which must lie inside code. -/
def resolverDeclaration (idx : Nat) (f : FileInfo) (next : Nat × Symbol → ResultOf Declaration)
    (row : Nat × Symbol) : ResultOf Declaration := do
  let (i,s) := row
  if s.kind != 10 then return ← next row
  need (i > 0 && s.sect != 0 && s.binding ≤ 2 && (s.binding == 0 || !s.name.isEmpty) &&
    (s.other == 0 || (s.binding != 0 && [2,3].contains s.other)) &&
    f.sections[s.sect]?.any (fun sec => sec.kind == 1 && sec.flags &&& 7 == 6 &&
      s.value < sec.size && s.value+s.size ≤ sec.size)) "invalid GNU IFUNC resolver"
  return (some (fromSymbol idx i s),none)

/-- A static archive may contain thread-local variables or IFUNC resolvers
in unrelated files. Their declarations participate in index validation
and extraction. Loading the file still requires the appropriate linker. -/
def ordinaryKind (s : Symbol) :=
  s.sect == inputAbs || isCommon s.sect || (s.kind != 6 && s.kind != 10)

def indexDeclaration (idx : Nat) (f : FileInfo) (row : Nat × Symbol) :
    ResultOf Declaration := do
  let (i,s) := row
  if ordinaryKind s then return ← readDeclaration idx .reference f row
  need (i > 0 && s.binding ≤ 2 && s.other ≤ 3 &&
    (s.binding == 0 || !s.name.isEmpty)) "bad archive declaration"
  if s.sect == 0 then
    need (s.binding != 0 && s.value == 0) "bad undefined archive declaration"
    return (none,some ⟨key s.name,s.binding == 2⟩)
  let some sec := f.sections[s.sect]? | throw "bad archive declaration section"
  need (sec.flags &&& 2 != 0 && s.value+s.size ≤ sec.size &&
    (if s.kind == 6 then isTls sec.flags else sec.kind == 1 && sec.flags &&& 7 == 6 &&
      s.value < sec.size)) "bad archive definition"
  return (some (fromSymbol idx i s),none)

/-- The section numbers in a group. -/
def groupMembers (b : ByteArray) (t : Section) : List Nat :=
  (List.range (t.size/4 - 1)).map fun j => number b (t.start+4+j*4) 4

def distinctIn : Std.HashSet Nat → List Nat → Bool
  | _,[] => true
  | seen,x::xs => !seen.contains x && distinctIn (seen.insert x) xs

theorem distinctIn_sound {seen : Std.HashSet Nat} {xs : List Nat} (h : distinctIn seen xs = true) : xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [distinctIn,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨apart,new⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun mem => new x mem (by simp),apart⟩,fun y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · intro inside
      rw [← Std.HashSet.contains_iff_mem,h.1] at inside
      cases inside
    · exact fun inside => new y mem (by simp [inside])

/-- No section is in two groups. -/
def singleGroups (b : ByteArray) (f : FileInfo) : Bool :=
  distinctIn {} ((f.sections.toList.filter (·.kind == 17)).flatMap (groupMembers b))

theorem singleGroups_sound {b : ByteArray} {f : FileInfo} (h : singleGroups b f = true) {t t' : Section} (mt : t ∈ f.sections.toList)
    (mt' : t' ∈ f.sections.toList) (kind : t.kind = 17) (kind' : t'.kind = 17) {n : Nat} (here : n ∈ groupMembers b t)
    (there : n ∈ groupMembers b t') : t = t' := by
  have all := (distinctIn_sound h).1
  have mem : t ∈ f.sections.toList.filter (·.kind == 17) := List.mem_filter.mpr ⟨mt,by simp [kind]⟩
  have mem' : t' ∈ f.sections.toList.filter (·.kind == 17) := List.mem_filter.mpr ⟨mt',by simp [kind']⟩
  rw [List.Nodup,List.pairwise_flatMap] at all
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem'
  have apart := List.pairwise_iff_getElem.mp all.2
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact absurd rfl (apart i j hi hj lt n here n there)
  · rfl
  · exact absurd rfl (apart j i hj hi lt n there n here)

/-- An unloaded section that section GC scans does not have the name of a stack table. GNU ld goes by the name of `.eh_frame` and
follows none of its relocations, and Bald follows those of a retained section. -/
def tablesLoaded (b : ByteArray) (f : FileInfo) : Bool := f.sections.toList.all fun s =>
  s.flags &&& 2 != 0 || !LinkReference.Edited.scanned s || match f.sections[sectionNames b]? with
    | none => true
    | some t => match nameAt b t (number b (number b 40 8 + 64*s.index) 4) with
      | .ok n => n != ".eh_frame".toList.map Char.toNat && !(".eh_frame.".toList.map Char.toNat).isPrefixOf n &&
          n != ".sframe".toList.map Char.toNat
      | .error _ => true

/-- No section is in two groups, and section GC meets only sections with contents and no unloaded stack table. No compiler writes
anything else. -/
def tidy (b : ByteArray) (f : FileInfo) : Bool := singleGroups b f && LinkReference.Edited.steady f && tablesLoaded b f

def declarationTable (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo)
    (read : Nat × Symbol → ResultOf Declaration) : ResultOf Metadata := do
  let some strings := f.sections[sectionNames b]? | throw "missing section names"
  need (strings.kind == 3) "expected section name table"
  let groups ← (groupHeaders b f true).mapM (readGroup idx b f)
  let ordinary ← (groupHeaders b f false).mapM (readGroupAs 0 idx b f)
  need (decide (f.symbols.size ≤ 2^32) && tidy b f) "symbol table too large, a section in two groups, a symbol or a loaded section that is a table, or an unloaded stack table"
  need (if f.table == 0 then mode != .certificate && f.symbols.isEmpty &&
      f.sections.toList.all symbolIndependent
    else mode == .certificate || f.symbols[0]?.any (nullEntry b f)) "malformed STN_UNDEF"
  let rows ← f.symbols.toList.indexed.mapM read
  need (mode == .certificate || f.table == 0 || orderedBindings f) "invalid symbol table sh_info"
  let properties ← LinkProperty.read b f strings
  let refs := rows.filterMap Prod.snd
  let obj : Object := ⟨groups,rows.filterMap Prod.fst,if mode == .certificate then refs else [],
    some idx,visibilityRequests f,properties,ordinary,if mode == .certificate then [] else refs,
    if mode == .certificate then {} else LinkOnce.read key idx b f strings groups⟩
  return ⟨obj,strings⟩

def runtimeKind (s : Symbol) := s.kind != 10 && (s.kind != 6 || tlsBinding s)

def catalogue (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo) :=
  declarationTable idx b mode f (match mode with
    | .certificate => readDeclaration idx mode f
    | .reference => indexDeclaration idx f
    | .pic => fun row =>
      if gotDeclaration row.2 then pure (none,none) else indexDeclaration idx f row
    | .runtime | .picRuntime => fun row =>
      if runtimeKind row.2 then runtimeDeclaration idx f row else indexDeclaration idx f row)

def metadata (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo)
    (allowIfunc : Bool := false) : ResultOf Metadata := do
  -- Archive indexing reads declarations only. A selected compact table
  -- must go through the checked decoder before any reader uses its rows.
  need (!f.sections.any fun s => s.kind == crelKind) "unexpanded CREL table"
  if allowIfunc then
    let read := match mode with
      | .pic => fun row => if gotDeclaration row.2 then pure (none,none)
          else readDeclaration idx .reference f row
      | .runtime | .picRuntime => runtimeDeclaration idx f
      | _ => readDeclaration idx mode f
    return ← declarationTable idx b mode f (resolverDeclaration idx f read)
  let md ← catalogue idx b mode f
  need ((mode != .reference && mode != .pic) || f.symbols.toList.all ordinaryKind)
    "unsupported external symbol or visibility"
  need ((mode != .runtime && mode != .picRuntime) || f.symbols.toList.all runtimeKind)
    "unsupported TLS binding or visibility or GNU IFUNC definition"
  return md

def isUnwind (name : List Nat) := name == ".eh_frame".toList.map Char.toNat

/-- Executable fragments with the exact name form a single routine.
A branch to the first contribution does not name the later ones. -/
def startup (name : List Nat) (flags : Nat) :=
  (name == ".init".toList.map Char.toNat || name == ".fini".toList.map Char.toNat) &&
  flags &&& 0x407 == 6

def retainedFlag (sec : Section) :=
  sec.flags &&& 0x200000 != 0 || LinkArrays.isArray sec.kind || sec.kind == 7

/-- Preserve SHF_X86_64_LARGE in the ELF directory. It is a code model
attribute, never a load permission. -/
abbrev outputMask : Nat := 0x10000087

def orderedOwner (idx : Nat) (s : Section) : Option Nat :=
  if s.flags &&& 0x80 == 0 || s.link == 0 then none else some (s.link + LinkIndex.stride * idx)

/-- Follow the owners of a record to one that is not itself a record. -/
def rooted (f : FileInfo) : Nat → Section → Bool
  | 0,_ => false
  | n+1,s => s.flags &&& 0x80 == 0 || s.link == 0 || f.sections[s.link]?.any (rooted f n)

/-- An associated record has one allocated owner, or none if sh_link is
zero. The owner can be a record too, but not in a cycle. -/
def orderedOk (b : ByteArray) (f : FileInfo) (s : Section) :=
  s.flags &&& 0x80 == 0 || (number b 18 2 == 62 && (s.kind == 1 || s.kind == 8) && s.flags &&& 0x400 == 0 &&
    (s.link == 0 || f.sections[s.link]?.any fun owner =>
      owner.flags &&& 0x80000002 == 2 && rooted f f.sections.size owner))

private def inputMask (mode : ReadMode) (b : ByteArray) (sec : Section) : Nat :=
  let base := if mode == .runtime || mode == .picRuntime then 0x2006b7 else 0x2002b7
  -- Clang uses SHF_X86_64_LARGE for .ltext with and without PIC.
  let code := sec.kind == 1 && sec.flags &&& 0x407 == 6
  if number b 18 2 == 62 && (sec.kind == 1 || sec.kind == 8) && (sec.flags &&& 0x404 == 0 || code) then
    base ||| 0x10000000
  else base

/-- SHF_MERGE permits pooling and never requires it. A section whose
units do not add up, or which is writable or relocated, stays whole. -/
def validFlags (mode : ReadMode) (b : ByteArray) (f : FileInfo) (sec : Section) : Bool :=
  match mode with
  | .certificate => sec.flags &&& 0xdf8 == 0 && sec.flags < 4096
  | .reference | .runtime | .pic | .picRuntime =>
    orderedOk b f sec && (sec.flags &&& inputMask mode b sec) == sec.flags

def flagsOk (mode : ReadMode) (b : ByteArray) (f : FileInfo) (sec : Section) :=
  validFlags mode b f sec

/-- Only ASCII C identifiers admit automatic section bounds. -/
def sectionIdentifier : List Nat → Bool
  | [] => false
  | c :: cs =>
    let alpha := fun n : Nat => n == 95 || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)
    alpha c && cs.all fun n => alpha n || (48 ≤ n && n ≤ 57)

/-- Preserve empty targets, including unnamed STT_SECTION symbols,
owners of link-order records and tables that can be addressed by an automatic section boundary.
Ignore the empty placeholder sections emitted by assemblers. -/
def emptyAnchor (b : ByteArray) (strings : Section) (f : FileInfo) (sec : Section) :=
  (sec.kind == 1 || sec.kind == 8) && sec.flags &&& 0x400 == 0 &&
    (f.symbols.any (fun s => s.sect == sec.index && (!s.name.isEmpty || s.kind == 3)) ||
      f.sections.any (fun s => s.flags &&& 0x82 == 0x82 && s.link == sec.index) ||
      (number b 18 2 == 62 &&
        (nameAt b strings (number b (number b 40 8 + sec.index*64) 4)).toOption.any sectionIdentifier))

/-- SHF_EXCLUDE suppresses the contribution even without section GC.
Keep symbol and archive metadata available for resolution diagnostics. -/
def excluded (sec : Section) := sec.flags &&& 0x80000000 != 0

/-- Properties are merged over selected files. Input build IDs are
consumed without being copied to the output. -/
def specialNote (b : ByteArray) (f : FileInfo) (sec : Section) :=
  f.sections[sectionNames b]?.any fun strings =>
    (nameAt b strings (number b (number b 40 8 + 64*sec.index) 4)).toOption.any fun n =>
      n == LinkProperty.name || n == LinkNote.buildId

/-- Section GC treats unwind records in a way of their own, so they are in no group and no section describes them. -/
def solitary (idx : Nat) (f : FileInfo) (md : Metadata) (sec : Section) : Bool :=
  md.object.sectionGroups.all (fun g => !g.sections.contains (sec.index + LinkIndex.stride * idx)) &&
    f.sections.all fun s => s.flags &&& 0x80 == 0 || s.link != sec.index

def partFrom (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo)
    (md : Metadata) (sec : Section) (tables : List Section) (labels : List Symbol) :
    ResultOf (Option (Part × List SizeSite)) := do
  if sec.flags &&& 2 == 0 || (mode != .certificate && (excluded sec ||
      (sec.kind == 7 && sec.flags == 2 && specialNote b f sec))) ||
      (sec.size == 0 &&
      !((mode == .reference || mode == .pic || mode == .picRuntime) && emptyAnchor b md.strings f sec)) then return none
  let off := number b 40 8 + sec.index*64
  let name ← nameAt b md.strings (number b off 4)
  if isUnwind name && mode == .certificate then
    need (sec.flags == 2 && sec.kind == 1) "invalid unwind section"
    return none
  let offsets := offsetsOf tables
  need ((sec.kind == 1 || (mode != .certificate && sec.kind == 8) ||
    (mode != .certificate && sec.kind == 7 && LinkNote.family name &&
      LinkNote.valid b sec && noteFields b sec offsets) ||
    ((mode == .runtime || mode == .pic || mode == .picRuntime) && sec.kind == Cfi.x86Unwind && isUnwind name) ||
    (mode != .certificate && LinkArrays.valid name sec.kind sec.flags sec.size sec.stride (number b (off+48) 8))) &&
    (mode == .certificate || (LinkArrays.family name).isNone || LinkArrays.isArray sec.kind ||
      LinkLegacy.valid b sec name offsets labels (number b (off+48) 8)) &&
    validFlags mode b f sec && (!isUnwind name || solitary idx f md sec) && (!isUnwind name || Cfi.valid b f sec offsets ||
      ((mode == .reference || mode == .pic) && Cfi.terminator b sec tables) ||
      (mode == .picRuntime && Cfi.stream b f sec offsets)))
    "unsupported allocated section type, flags or unwind record"
  let id := sec.index + LinkIndex.stride * idx
  let (sites,extra) ← readSites mode idx b f sec id tables offsets
  let markers ← readMarkers mode idx b f sec offsets
  let got := if mode == .pic || mode == .picRuntime then gotEntries b offsets else []
  let legacy := mode != .certificate && (LinkArrays.legacy name).isSome
  let hook := mode == .picRuntime && isUnwind name && Cfi.ends b sec ||
    mode != .certificate && startup name sec.flags && number b 18 2 == 62
  return some (⟨⟨md.object,id,sites,retainedFlag sec || legacy || hook,isUnwind name,markers,orderedOwner idx sec⟩,
    sec.size,sec.flags,sec.kind == 8,name,
    if LinkArrays.isArray sec.kind || legacy then 8 else number b (off+48) 8,labels,sec.stride,got,sec.kind == 7,none⟩,extra)

def readPart (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo)
    (md : Metadata) (sec : Section) :=
  partFrom idx b mode f md sec (tablesFor f sec)
    (f.symbols.toList.filter fun sym => sym.sect == sec.index && !sym.name.isEmpty)

def readParts (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo) (md : Metadata) :=
  f.sections.toList.mapM (readPart idx b mode f md)

/-- Group only relocation tables and named symbols. Padding sections
and anonymous section labels need no entries in either index. -/
def indexedParts (idx : Nat) (b : ByteArray) (mode : ReadMode) (f : FileInfo) (md : Metadata) :=
  let sections := f.sections.toList
  let tables := LinkBuckets.build Section.info (sections.filter fun s => s.relocations)
  let labels := LinkBuckets.build Symbol.sect (f.symbols.toList.filter fun s => !s.name.isEmpty)
  sections.mapM fun sec => partFrom idx b mode f md sec
    (LinkBuckets.get tables sec.index) (LinkBuckets.get labels sec.index)

@[csimp] theorem readParts_indexed : readParts = indexedParts := by
  funext idx b mode f md
  simp only [readParts,indexedParts,LinkBuckets.exact_rows,List.filter_filter]
  rfl

/-- Live code retains the exception table and personality routine that
its unwind records name. The records themselves never keep code alive. -/
def withUnwind (idx : Nat) (b : ByteArray) (f : FileInfo) (rows : List (Option (Part × List SizeSite))) :=
  let base := LinkIndex.stride * idx
  let links := rows.flatMap fun row => match row with
    | none => []
    | some (p,_) => if !p.block.unwind then [] else
      let refs := Std.HashMap.ofList (p.block.sites.filterMap fun a =>
        a.key.map fun k => (a.offset,Ref.mk k a.weakUndef))
      (f.sections[p.block.id-base]?).toList.flatMap fun sec => (Cfi.companions b f sec (rowOffsets f sec)).map fun (k,os) => (k+base,os.filterMap (refs[·]?))
  if links.isEmpty then rows else
  let index := LinkBuckets.build Prod.fst links
  rows.map fun row => row.map fun (p,sizes) =>
    let extra := ((LinkBuckets.get index p.block.id).flatMap Prod.snd).eraseDups
    ({p with block := {p.block with markers := p.block.markers ++ extra}},sizes)

def readUnit (idx : Nat) (b : ByteArray) (mode : ReadMode := .certificate) :
    ResultOf (UnitFile × List SizeSite) := do
  let f ← readInfoAs 8 1 b
  let md ← metadata idx b mode f
  let rows ← readParts idx b mode f md
  let rows := if mode == .picRuntime then withUnwind idx b f rows else rows
  let pairs := rows.filterMap id
  return (⟨md.object,pairs.map Prod.fst,constants idx f⟩, pairs.flatMap Prod.snd)

/-- The ordinary certificate has no size oracle. Keep rejecting these
inputs unless the caller uses both results of readUnit. -/
def unitFile (idx : Nat) (b : ByteArray) (mode : ReadMode := .certificate) : ResultOf UnitFile := do
  let (u,sizes) ← readUnit idx b mode
  need sizes.isEmpty "unsupported x86-64 relocation"
  return u

/-- Archive indices describe declarations. Keep the physical file slot
and absolute symbols, but decode payloads only on extraction. -/
def indexUnit (idx : Nat) (b : ByteArray) (mode : ReadMode) : ResultOf UnitFile := do
  let f ← readInfoAs 8 1 b
  let md ← catalogue idx b mode f
  return ⟨md.object,[],constants idx f⟩

/-- Command-line names have the same domain as named ELF symbols. -/
structure SymbolName where
  bytes : List Nat
  named : bytes ≠ []
  clean : 0 ∉ bytes
  small : ∀ x ∈ bytes, x < 256

def defaultEntry : SymbolName :=
  ⟨"_start".toList.map Char.toNat,by decide,by decide,by decide⟩

/-- A section-relative assignment has a zero-based output index in the
reference image. Other producers can use different section numbers. -/
structure AssignmentOwner where
  index : Nat
  name : List Nat
  addr : Nat
  /-- Some linkers retain the original zero-size section header. -/
  empty : Option (List Nat × Nat) := none
  /-- LLD treats ORIGIN expressions as absolute. -/
  region : Bool := false
  deriving DecidableEq

structure Assignment where
  name : SymbolName
  value : Nat
  owner : Option AssignmentOwner := none

def Assignment.index (a : Assignment) :=
  match a.owner with
  | some o => o.index + 1
  | none => inputAbs

theorem Assignment.nonzero (a : Assignment) : a.index ≠ 0 := by
  unfold index
  split
  · exact Nat.succ_ne_zero _
  · decide

def Assignment.defn (a : Assignment) : Defn :=
  ⟨key a.name.bytes,0,a.value,1,0,0,none⟩

/-- The selected input sections associated with a linker-provided
section boundary. The addresses are hints for external audits. -/
structure SectionMarker where
  name : SymbolName
  bases : List (Nat × Nat)

/-- The external linker whose static symbol version rules apply. Without
a choice, reject references that GNU ld and LLD bind differently. -/
inductive Flavor where
  | gnu | lld
  deriving Repr, DecidableEq

structure LinkOptions where
  /-- Merged only after physical input selection. Kept outside PT_LOAD. -/
  riscvAttributes : List Nat := []
  start : SymbolName := defaultEntry
  forced : List SymbolName := []
  definitions : List Assignment := []
  archiveMode : ArchiveMode := .lazy
  flavor : Option Flavor := none
  script : Option String := none
  /-- Explicit NOTE declarations provide the mapped views of script notes. -/
  noteHeaders : Bool := false
  /-- Only later members of a parsed ROM overlay may revisit its VMA. -/
  overlayMembers : List String := []
  declaredFileHdr : Bool := false
  markers : List SectionMarker := []
  hidden : List (List Nat) := []
  origins : Relr.Dynamic.Script.Origins := #[]
  inserts : List Relr.Dynamic.Script.Insert.Move := []
  orphanPolicy : Option Relr.Dynamic.Script.OrphanPolicy := none
  /-- An audited file computes the TLS module base by subtracting this
  distance from the thread pointer. Never set for a new link. -/
  moduleGap : Option Nat := none
  /-- `-z noseparate-code` in GNU ld and `--no-rosegment` in LLD: read-only data can lie in the load of the code, so that it is executable too.
  An audit allows this. The Lean linker itself keeps the two apart, as either linker may. -/
  sharedCode : Bool := false

def LinkOptions.assignmentIndex (opt : LinkOptions) (k : Nat) :=
  ((opt.definitions.find? fun a => a.defn.key == k).map Assignment.index).getD inputAbs

def LinkOptions.marked (opt : LinkOptions) (name : List Nat) :=
  opt.markers.any fun m => m.name.bytes == name

def LinkOptions.privateMarker (opt : LinkOptions) (name : List Nat) :=
  opt.marked name && (LinkArrays.boundary name || LinkReserved.iplt name)

def LinkOptions.concealed (opt : LinkOptions) (name : List Nat) :=
  opt.privateMarker name || opt.hidden.contains name

def LinkOptions.hints (opt : LinkOptions) := (opt.markers.flatMap SectionMarker.bases).eraseDups

def LinkOptions.legacy (setting : Option Nat) : LinkOptions :=
  let name : SymbolName := ⟨"setting".toList.map Char.toNat,by decide,by decide,by decide⟩
  { definitions := setting.toList.map fun v => ⟨name,v,none⟩ }

/-- Model assignments and required names before archive extraction.
The history checker has its own fixed input profile and file numbering. -/
def LinkOptions.command (opt : LinkOptions) : Object :=
  let defs := opt.definitions.map Assignment.defn
  let refs := (opt.start :: opt.forced).map fun n => Ref.mk (key n.bytes) false
  ⟨[],defs,refs,none,[],[],[],[],{}⟩

def LinkOptions.extra (opt : LinkOptions) (mode : ReadMode) : List Object :=
  let defs := opt.definitions.map Assignment.defn
  match mode with
  | .reference | .runtime | .pic | .picRuntime => [opt.command]
  | .certificate => if defs.isEmpty then [] else [⟨[],defs,[],none,[],[],[],[],{}⟩]

/-- The synthetic file containing the command roots owns separate BSS
storage for each winning tentative definition. The reserved section
index keeps these IDs distinct from input sections and absolute bases. -/
def commonPart (opt : LinkOptions) (c : Common) : Part :=
  let label : Symbol := ⟨c.name,inputCommon,17,0,0,c.size⟩
  ⟨⟨opt.command,c.defn.sectionId,[],false,false,[],none⟩,c.size,
    if c.large then 0x10000003 else 3,true,
    (if c.large then ".lbss" else ".bss").toList.map Char.toNat,c.alignment,[label],0,[],false,none⟩

structure Job where
  source : Source
  parts : List Part
  start : Defn
  options : LinkOptions
  absolute : List Absolute
  /-- Known once the TLS template has been placed. -/
  threadPointer : Option Nat := none

@[inline] def Job.propertyRows (j : Job) := LinkProperty.merged j.source.input
@[inline] def Job.propertyBytes (j : Job) := LinkProperty.encode j.propertyRows
@[inline] def Job.propertyCount (j : Job) := if j.propertyBytes.isEmpty then 0 else 2

@[inline] def Job.extraHeaders (j : Job) :=
  j.propertyCount + (if j.options.riscvAttributes.isEmpty then 0 else 1)

/-- Merge declarations by spelling, independently of the winning definition.
An explicit script or private array or IPLT boundary is hidden. Otherwise
INTERNAL precedes HIDDEN, then PROTECTED, then DEFAULT. -/
def Job.visibility (j : Job) (name : List Nat) : Nat :=
  let requests := (select j.source.input).flatMap Object.visibility
  if j.options.concealed name then 2
  else if requests.contains (name,1) then 1
  else if requests.contains (name,2) then 2
  else if requests.contains (name,3) || j.options.marked name then 3 else 0

def Job.other (j : Job) (name : List Nat) (info : Nat) :=
  if info / 16 = 0 then 0 else j.visibility name

def Allocated (j : Job) (p : Part) : Prop :=
  ∃ c ∈ allocations (unmasked j.source.input), p = commonPart j.options c

/-- Assignment operands use base zero. A stand-in for a missing weak
boundary still lives in the command object after it is omitted from the
published directory. Keep its base available for relocation coverage. -/
def Job.assignmentIds (j : Job) :=
  if !j.options.definitions.isEmpty ||
      j.source.input.regular.head?.any (fun o => o.defs.any (·.sectionId == 0))
  then [0] else []

def Job.absoluteIds (j : Job) :=
  (j.assignmentIds ++ j.absolute.map (fun a : Absolute => a.defn.sectionId)).eraseDups

def Job.absoluteBases (j : Job) : Layout :=
  j.absoluteIds.map (fun id => ⟨id,0,0⟩)

def unitInput (regular : Nat) (opt : LinkOptions) (mode : ReadMode) (units : List UnitFile) : Input :=
  let objs := units.map UnitFile.object
  ⟨opt.extra mode ++ objs.take regular, objs.drop regular,opt.archiveMode⟩

def inputUnit (live : Nat → Bool) (mode : ReadMode) (row : Nat × ByteArray) :=
  if live row.1 then unitFile row.1 row.2 mode else indexUnit row.1 row.2 mode

/-- The first pass selects physical files from declarations alone. The
second keeps every slot in place, including unextracted members. Only
selected files need relocation, unwind and section-content decoding. -/
def loadUnits (reg arc : List ByteArray) (opt : LinkOptions) (mode : ReadMode) : ResultOf (List UnitFile) := do
  let files := (reg ++ arc).indexed
  if arc.isEmpty || mode == .certificate then
    return ← files.mapM (inputUnit (fun _ => true) mode)
  let rows ← files.mapM fun (i,b) => indexUnit i b mode
  let slots := (select (unitInput reg.length opt mode rows)).filterMap Object.fileSlot
  files.mapM (inputUnit slots.contains mode)

def Part.scriptInput (p : Part) : Relr.Dynamic.Merge.Input :=
  let index := p.block.id % LinkIndex.stride
  let name := if index == inputCommon then
      (if p.flags &&& 0x10000000 != 0 then "LARGE_COMMON" else "COMMON").toList.map Char.toNat
    else p.name
  {file := p.block.id / LinkIndex.stride, index, name,
   flags := p.flags, kind := if p.zeroFill then 8 else 1, align := max 1 (p.inputAlignment.getD p.alignment), size := p.size}

def LinkOptions.fileRules (opt : LinkOptions) (i : Input) (cs : List Relr.Dynamic.Script.Command) :=
  if opt.origins.isEmpty then cs
  else Relr.Dynamic.Script.withOrigins opt.origins cs (LinkScriptCommon.owners i)

open Relr.Dynamic in
def LinkOptions.subRules (opt : LinkOptions) (i : Input) :=
  match opt.script.bind Script.script with
  | none => []
  | some cs => if cs.any (·.subalign.isSome) then opt.fileRules i cs else []

open Relr.Dynamic in
/-- Keep the alignments required by array entries and generated data.
A command that conflicts with such a requirement fails at placement. -/
def Part.subAlignment (cs : List Script.Command) (p : Part) : Option Nat :=
  if cs.isEmpty || (LinkArrays.family p.name).isSome ||
      (Script.spelling p.scriptInput).startsWith Script.privateTag then none
  else (Script.first cs p.scriptInput).bind fun c => c.override

def Part.realign (cs : List Relr.Dynamic.Script.Command) (p : Part) : Part :=
  let a := p.subAlignment cs
  { p with alignment := a.getD p.alignment
           inputAlignment := if a.isSome then some (p.inputAlignment.getD p.alignment) else p.inputAlignment }

/-- File and section matching and all sort keys, including alignment,
are independent of the eventual SUBALIGN placement. -/
theorem Part.realign_input (cs) (p : Part) :
    (Part.realign cs p).scriptInput = p.scriptInput := by
  unfold Part.realign
  dsimp only
  cases p.subAlignment cs <;> rfl

theorem Part.realign_empty (p : Part) : Part.realign [] p = p := rfl

def assemble (regular : Nat) (opt : LinkOptions) (mode : ReadMode) (units : List UnitFile) :
    ResultOf (Input × List Part × List Absolute) := do
  let i := unitInput regular opt mode units
  -- The history profile requires an indexed provider from each member.
  -- File slots identify unindexed members in the reference profile.
  need (mode != .certificate || i.archive.all fun o => !o.defs.isEmpty) "empty archive index member"
  let absolute := (units.flatMap UnitFile.absolute).filter fun a =>
    decide (lookup i a.defn.key = some a.defn)
  let storage := (allocations (unmasked i)).map (commonPart opt)
  let rules := opt.subRules i
  return (i, (units.flatMap UnitFile.parts).map (Part.realign rules) ++ storage, absolute)

def decodeWith (reg arc : List ByteArray) (opt : LinkOptions) (mode : ReadMode) :
    ResultOf (Input × List Part × List Absolute) := do
  let units ← loadUnits reg arc opt mode
  assemble reg.length opt mode units

def decode (reg arc : List ByteArray) (setting : Option Nat) (mode : ReadMode := .certificate) :=
  decodeWith reg arc (.legacy setting) mode

def LinkOptions.roots (opt : LinkOptions) (i : Input) (d : Defn) :=
  let required := opt.forced.filterMap fun n => (lookup i (key n.bytes)).map Defn.sectionId
  d.sectionId :: (required ++ opt.hints.map Prod.fst)

open Relr.Dynamic in
def LinkOptions.excluded (opt : LinkOptions) (i : Input) (ps : List Part) : List Nat :=
  match opt.script.bind Script.script with
  | none => []
  | some cs =>
    let xs := ps.map Part.scriptInput
    let lost := Script.omissions opt.orphanPolicy (opt.fileRules i cs) xs
    (lost.filter fun x => !(Script.spelling x).startsWith Script.privateTag).map
      fun x => x.index + LinkIndex.stride * x.file

open Relr.Dynamic in
def LinkOptions.orphans (opt : LinkOptions) (i : Input) (ps : List Part) :=
  match opt.script.bind Script.script with
  | none => []
  | some cs =>
    let extra := Script.unclaimed (opt.fileRules i cs) (ps.map Part.scriptInput)
    extra.filter fun x => !(Script.spelling x).startsWith Script.privateTag

/-- KEEP roots winning sections and the selected targets of references
from matched, discarded COMDAT groups. It never searches an archive. -/
def LinkOptions.scriptRoots (opt : LinkOptions) (s : Source) (ps : List Part) : List Nat :=
  match opt.script.bind Relr.Dynamic.Script.script with
  | none => []
  | some cs =>
    let keep := Relr.Dynamic.Script.Index.roots (opt.fileRules s.input cs)
    let matches' := ps.filter fun p => Relr.Dynamic.Script.Index.matchesInput keep p.scriptInput
    (selectBy s Part.block matches').map (fun p => p.block.id) ++
      ScriptKeep.targets s (matches'.map Part.block)

def retainedRoots (s : Source) :=
  ((selected s).filter Block.retain).map Block.id

/-- LLD keeps the first of the weak and the GNU unique definitions of a name, where GNU ld prefers the unique one. In LLD mode
the reference refuses a name that has both. Any other unique definition counts as a strong one in both linkers. -/
def LinkOptions.ranked (opt : LinkOptions) (i : Input) : Bool :=
  opt.flavor != some .lld ||
    let ds := unmasked i
    let unique := Std.HashSet.ofList ((ds.filter fun d => d.binding == 10).map Defn.key)
    ds.all fun d => !(d.weak && unique.contains d.key)

theorem LinkOptions.ranked_exact {opt : LinkOptions} {i : Input} : opt.ranked i = true ↔
    (opt.flavor = some .lld → ∀ d ∈ unmasked i, ∀ e ∈ unmasked i, d.key = e.key → d.binding = 10 → e.weak = false) := by
  have shared (e : Defn) : (Std.HashSet.ofList (((unmasked i).filter fun d => d.binding == 10).map Defn.key)).contains e.key = true ↔
      ∃ d ∈ unmasked i, d.binding = 10 ∧ d.key = e.key := by
    simp [Std.HashSet.contains_ofList,and_assoc]
  simp only [ranked,Bool.or_eq_true,bne_iff_ne,ne_eq,List.all_eq_true]
  constructor
  · rintro (other | all) lld d md e me same ten
    · exact absurd lld other
    · have := all e me
      rw [(shared e).mpr ⟨d,md,ten,same⟩] at this
      simpa using this
  · intro all
    by_cases lld : opt.flavor = some .lld
    · refine .inr fun e me => ?_
      cases weak : e.weak with
      | false => rfl
      | true =>
        have : ¬ _ = true := fun h => by
          obtain ⟨d,md,ten,same⟩ := (shared e).mp h
          rw [all lld d md e me same ten] at weak; cases weak
        simpa using this
    · exact .inl lld

def selectParts (gc : Bool) (opt : LinkOptions) (mode : ReadMode) (i : Input)
    (parts : List Part) (absolute : List Absolute) : ResultOf Job := do
  let index := winners i
  let some d := index.find (key opt.start.bytes) | throw "entry missing"
  need (valid i && opt.ranked i) (if valid i then "weak and GNU unique definitions of one name in LLD mode"
    else "unresolved symbol or duplicate definition")
  let base : Source := ⟨i, parts.map Part.block, opt.roots i d, gc,opt.excluded i parts⟩
  let s := { base with roots := base.roots ++ (retainedRoots base ++ opt.scriptRoots base parts) }
  let ids := (kept s index.find).map Block.id
  let placed := fun id => id == 0 || ids.contains id || absolute.any (fun sym => sym.defn.sectionId == id)
  let active := keptBy s index.find Part.block parts
  let targets (available owner : Nat → Bool) :=
    let targetPlaced := fun k weak =>
      match index.find k with
      | some t => available t.sectionId
      | none => mode != .certificate && weak && weakOnly i k
    active.all fun p =>
      p.block.linkOrder.all owner && p.block.markers.all (fun m => targetPlaced m.key m.weak) &&
      -- Runtime links compact a mixed frame section after code GC.
      (((mode == .runtime || mode == .picRuntime) && p.block.unwind) ||
        p.block.sites.all (fun a => a.key.all (fun k => targetPlaced k a.weakUndef)))
  let ready := ids.contains d.sectionId && !active.isEmpty && s.roots.all placed && targets placed ids.contains
  -- Only on failure, distinguish a live unbound reference from an
  -- existing definition whose storage was discarded. History replay
  -- accepts the former as a resolution failure.
  need ready (if ready || targets (fun _ => true) (fun _ => true) then
    "missing live target for discarded section" else "unresolved symbol or duplicate definition")
  let extra := if opt.orphanPolicy == some .error then opt.orphans i active else []
  need extra.isEmpty ("orphan section " ++ (extra.head?.map Relr.Dynamic.Script.spelling).getD "")
  return {source := s, parts := active, start := d, options := opt, absolute}

def parseWith (reg arc : List ByteArray) (gc : Bool) (opt : LinkOptions)
    (mode : ReadMode) : ResultOf Job := do
  let (i, parts, absolute) ← decodeWith reg arc opt mode
  selectParts gc opt mode i parts absolute

def parseInputs (reg arc : List ByteArray) (gc : Bool) (setting : Option Nat)
    (mode : ReadMode := .certificate) := parseWith reg arc gc (.legacy setting) mode

end LinkObjects
