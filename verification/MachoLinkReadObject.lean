import MachoLinkImageBytes
import MachoLinkReadCommands

/-! Mach-O relocatable objects. Relocation codes, section types and symbol
flags are kept as found, so that each has one place that gives it meaning. -/
namespace MachoLink
open CoreLink Read

namespace Read

/-- One relocation record. -/
structure Raw where
  address : Nat
  /-- A row of the symbol table if `external`, otherwise a section counted
  from one. ARM64_RELOC_ADDEND stores its addend here. -/
  number : Nat
  pcrel : Bool
  width : Nat
  external : Bool
  code : Nat
  deriving DecidableEq, Repr

def readRaw (b : ByteArray) (p : Nat) : Result Raw := do
  let address ← field b p 4
  require (address < 2^31) "scattered relocations are unsupported"
  let info ← field b (p+4) 4
  return ⟨address,info%2^24,info.testBit 24,2^(info/2^25%4),info.testBit 27,info/2^28⟩

/-- Follow the symbol table's new numbering. -/
def Raw.target (r : Raw) (sections : Nat) (numbers : Array (Option Nat)) : Result Target := do
  if r.external then
    let some row := numbers[r.number]? | throw s!"relocation at {r.address} refers to missing symbol {r.number}"
    let some index := row | throw s!"relocation at {r.address} refers to a debugging symbol"
    return .symbol index
  require (0 < r.number && r.number ≤ sections)
    s!"relocation at {r.address} refers to missing section {r.number}"
  return .section_ (r.number-1)

/-- ADDEND and SUBTRACTOR records describe the record after them. -/
structure Pending where
  record : Raw
  addend : Option Int := none
  minus : Option Target := none

def addendCode (arch : Arch) : Option Nat := if arch == .x64 then none else some 10
def subtractorCode (arch : Arch) : Nat := if arch == .x64 then 5 else 1

/-- One more record, after the first half of a pair or none: the first half of a pair, or a fixup. -/
def joinRecord (arch : Arch) (resolve : Raw → Result Target) (pending : Option Pending) (r : Raw) : Result (Pending ⊕ Fixup) := do
  require (pending.all (·.record.address == r.address)) s!"paired relocations end at {r.address}"
  if some r.code == addendCode arch then
    require pending.isNone s!"repeated pair at {r.address}"
    return .inl { record := r, addend := some (signed 3 r.number) }
  else if r.code == subtractorCode arch then
    require pending.isNone s!"repeated pair at {r.address}"
    require (!r.pcrel) s!"PC-relative difference at {r.address}"
    return .inl { record := r, minus := some (← resolve r) }
  else
    let minus := pending.bind (·.minus)
    require (minus.isNone || r.code == 0 && !r.pcrel && pending.any (·.record.width == r.width))
      s!"invalid difference at {r.address}"
    return .inr ⟨r.address,⟨r.code,r.width,r.pcrel,minus⟩,← resolve r,(pending.bind (·.addend)).getD 0⟩

/-- The same with the fixups so far. -/
def foldRecord (arch : Arch) (resolve : Raw → Result Target) (state : Option Pending × Array Fixup) (r : Raw) :
    Result (Option Pending × Array Fixup) := do
  match ← joinRecord arch resolve state.1 r with
  | .inl half => return (some half,state.2)
  | .inr fixup => return (none,state.2.push fixup)

def foldFixups (arch : Arch) (raws : Array Raw) (resolve : Raw → Result Target) : Result (Array Fixup) := do
  let (pending,out) ← raws.foldlM (foldRecord arch resolve) (none,#[])
  require pending.isNone "the last relocation is half of a pair"
  return out

/-- What slot `i` of a section of pointers refers to by the indirect symbol table. `covered` if it has a relocation. -/
def slotTarget (s : Section) (sections : Array (Nat × Nat)) (table : ByteArray) (numbers : Array (Option Nat)) (covered : Bool) (i : Nat) :
    Result (Option Target) := do
  if covered && s.flags % 256 != 7 then return none
  let entry ← field table (4*(s.reserved1+i)) 4
  if entry.testBit 30 then return none
  if entry.testBit 31 then
    if covered then return none
    -- The contents are the address of something in this file.
    let value ← field s.data (8*i) 8
    let some k := sections.findIdx? fun (a,n) => a ≤ value ∧ value < a+n
      | throw s!"pointer {value} of {s.name} is outside every section"
    return some (.section_ k)
  let some (some k) := numbers[entry]? | throw s!"invalid indirect symbol {entry}"
  return some (.symbol k)

def clearSlot (d : ByteArray) (p : Nat) : ByteArray := (List.range 8).foldl (fun d j => d.set! (p+j) 0) d

/-- Pointers that an assembler fills in through `.indirect_symbol` have no
relocation. The indirect symbol table names one symbol for each, starting
at `reserved1`. A lazy pointer may also have contents or a relocation,
which only say where it leads before it is bound. -/
def addSlots (s : Section) (sections : Array (Nat × Nat)) (table : ByteArray)
    (numbers : Array (Option Nat)) : Result Section := do
  let type := s.flags % 256
  if ![6,7,0x14].contains type then return s
  require (s.size % 8 == 0) s!"pointer section {s.name} has size {s.size}"
  let covered := Std.HashSet.ofList (s.fixups.toList.map (·.offset))
  let found ← (Array.range (s.size/8)).mapM fun i => do return (8*i,← slotTarget s sections table numbers (covered.contains (8*i)) i)
  let replaced := found.filterMap fun (p,t) => match t with
    | some (.symbol _) => if type == 7 then some p else none
    | _ => none
  let dropped := Std.HashSet.ofList replaced.toList
  return { s with
    data := replaced.foldl clearSlot s.data
    fixups := s.fixups.filter (fun f => !dropped.contains f.offset) ++ found.filterMap fun (p,t) => t.map fun t => ⟨p,⟨0,8,false,none⟩,t,0⟩ }

/-- Where a row of the symbol table says that its symbol is. -/
def symbolLocation (r : Row) (sections : Array Section) : Result Location :=
  match r.kind with
  | 0x0 =>
    if r.value == 0 then return .undefined
    else
      let power := r.desc/256%16
      return .common r.value (if power == 0 then 0 else 2^power)
  | 0x2 => return .absolute
  | 0xa => return .alias (r.other.getD "")
  | 0xe => do
    let some s := sections[r.sect-1]? | throw s!"{r.name} is in missing section {r.sect}"
    require (r.sect != 0) s!"{r.name} is in no section"
    require (s.address ≤ r.value && r.value ≤ s.address+s.size) s!"{r.name} is outside section {s.name}"
    return .inside (r.sect-1)
  | kind => throw s!"{r.name} has unsupported symbol type {kind}"

def readSymbol (r : Row) (sections : Array Section) : Result Symbol := do
  let location ← symbolLocation r sections
  let defined := match location with
    | .undefined | .common .. => false
    | _ => true
  require (defined || r.external) s!"undefined symbol {r.name} is local"
  require (!r.external || !r.name.isEmpty) "unnamed external symbol"
  return ⟨r.name,location,r.value,r.external,r.type &&& 0x10 != 0,r.desc⟩

/-- LC_LINKER_OPTION, the arguments that a file adds to the command. -/
def readOption (c : Command) : Result (List String) := do
  let mut p := 12
  let mut words := []
  for _ in [:← field c.data 8 4] do
    let last := findZero c.data p c.data.size
    words := (← name c.data p c.data.size) :: words
    p := last+1
  return words.reverse

def readDataInCode (b : ByteArray) (c : Command) : Result (Array DataInCode) := do
  let table ← slice b (← field c.data 8 4) (← field c.data 12 4)
  require (table.size % 8 == 0) "invalid data-in-code table"
  (Array.range (table.size/8)).mapM fun i => do
    return ⟨← field table (8*i) 4,← field table (8*i+4) 2,← field table (8*i+6) 2⟩

/-- LC_LINKER_OPTIMIZATION_HINT, which a zero ends. -/
def readHints (b : ByteArray) (c : Command) : Result (Array (Nat × List Nat)) := do
  let table ← slice b (← field c.data 8 4) (← field c.data 12 4)
  let mut p := 0
  let mut out := #[]
  for _ in [:table.size] do
    if p == table.size then break
    let (kind,q) ← Image.uleb table table.size p
    if kind == 0 then break
    let (count,q) ← Image.uleb table table.size q
    require (count ≤ table.size) "invalid optimization hint"
    let mut places := []
    p := q
    for _ in [:count] do
      let (a,q) ← Image.uleb table table.size p
      places := a :: places
      p := q
    out := out.push (kind,places.reverse)
  return out

end Read

/-- What later stages may assume of a file without looking again. -/
def Target.Inside (f : ObjectFile) : Target → Prop
  | .symbol i => i < f.symbols.size
  | .section_ i => i < f.sections.size

instance : Decidable (Target.Inside f t) := by
  cases t <;> exact inferInstanceAs (Decidable (_ < _))

/-- Every field that a relocation fills is stored in the file, and what it
refers to exists. -/
def Section.WellFormed (f : ObjectFile) (s : Section) : Prop :=
  0 < s.align ∧ s.data.size = (if zeroFilled s.flags then 0 else s.size) ∧
  ∀ x ∈ s.fixups, x.offset+x.kind.width ≤ s.data.size ∧ x.target.Inside f ∧
    ∀ m ∈ x.kind.minus, m.Inside f

/-- A name leads to a byte of its section, or to the section's end. -/
def Symbol.WellFormed (f : ObjectFile) (y : Symbol) : Prop :=
  match y.location with
  | .inside i => ∃ h : i < f.sections.size,
      f.sections[i].address ≤ y.value ∧ y.value ≤ f.sections[i].address+f.sections[i].size
  | _ => True

instance : Decidable (Section.WellFormed f s) := by unfold Section.WellFormed; infer_instance
instance : Decidable (Symbol.WellFormed f y) := by
  unfold Symbol.WellFormed; split <;> infer_instance

structure ObjectFile.WellFormed (f : ObjectFile) : Prop where
  sections : ∀ s ∈ f.sections, s.WellFormed f
  symbols : ∀ y ∈ f.symbols, y.WellFormed f

instance (f : ObjectFile) : Decidable f.WellFormed :=
  decidable_of_iff ((∀ s ∈ f.sections, s.WellFormed f) ∧ ∀ y ∈ f.symbols, y.WellFormed f)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

/-- Load commands that an object may have. The version of the source only affects records. -/
def objectCommands := [0x2,0xb,0x19,0x1b,0x24,0x25,0x26,0x29,0x2a,0x2d,0x2e,0x2f,0x30,0x31,0x32]

/-- The number that each row of the symbol table gets, and the rows that have one. -/
def numberRows (rows : Array Row) : Array (Option Nat) × Array Row :=
  rows.foldl (init := (#[],#[])) fun (numbers,kept) r =>
    if r.stab then (numbers.push none,kept) else (numbers.push (some kept.size),kept.push r)

/-- The symbols that LC_DYSYMTAB lists for the pointers and stubs of sections. -/
def Read.Header.indirect (h : Header) (b : ByteArray) : Result ByteArray := do
  match ← h.only dynamicSymbolTable with
  | some c => slice b (← field c.data 56 4) (4*(← field c.data 60 4))
  | none => pure .empty

def Read.Header.dataInCode (h : Header) (b : ByteArray) : Result (Array DataInCode) := do
  match ← h.only 0x29 with
  | some c => readDataInCode b c
  | none => return #[]

def Read.Header.hints (h : Header) (b : ByteArray) : Result (Array (Nat × List Nat)) := do
  match ← h.only 0x2e with
  | some c => readHints b c
  | none => return #[]

/-- A section with its fixups. Its `count` records are at `start`. -/
def readFixups (arch : Arch) (b : ByteArray) (sections : Array Section) (numbers : Array (Option Nat)) (indirect : ByteArray)
    (s : Section) (start count : Nat) : Result Section := do
  let table ← slice b start (8*count)
  let raws ← (Array.range count).mapM fun i => readRaw table (8*i)
  let fixups ← foldFixups arch raws (·.target sections.size numbers)
  require (count == 0 || !zeroFilled s.flags) "relocation in zero-filled section"
  addSlots { s with fixups } (sections.map fun s => (s.address,s.size)) indirect numbers

/-- Everything but the check that `ObjectFile.read` adds. -/
def ObjectFile.parse (path : String) (b : ByteArray) : Result ObjectFile := do
  let h ← readHeader b
  require (h.kind == 1) s!"expected an object, not a file of type {h.kind}"
  for c in h.commands do
    require (objectCommands.contains c.code) s!"unsupported load command {c.code}"
  let raw ← h.sections b
  require (raw.all fun (s,_) => s.segment != "__LLVM" || s.name != "__bundle") "bitcode bundles are unsupported"
  let bare := raw.map (·.1)
  let (numbers,kept) := numberRows (← h.rows b)
  let symbols ← kept.mapM (readSymbol · bare)
  let indirect ← h.indirect b
  let sections ← raw.mapM fun (s,start,count) => label s!"{s.segment},{s.name}" (readFixups h.arch b bare numbers indirect s start count)
  let options ← (h.commands.filter (·.code == 0x2d)).mapM readOption
  let dataInCode ← h.dataInCode b
  let hints ← h.hints b
  return {
    path, arch := h.arch, platforms := ← h.platforms, sections, symbols
    atoms := h.flags &&& 0x2000 != 0, options := options.toList, dataInCode, hints }

def ObjectFile.read (path : String) (b : ByteArray) : Result ObjectFile := label path do
  let f ← ObjectFile.parse path b
  if f.WellFormed then return f else throw "inconsistent object"

theorem ObjectFile.read_wellFormed {path : String} {b : ByteArray} {f : ObjectFile}
    (h : ObjectFile.read path b = .ok f) : f.WellFormed := by
  unfold ObjectFile.read label at h
  cases hp : ObjectFile.parse path b with
  | error e => simp [hp,bind,Except.bind,Except.mapError] at h
  | ok g =>
    by_cases w : g.WellFormed
    · simp [hp,bind,Except.bind,Except.mapError,w,pure,Except.pure] at h
      exact h ▸ w
    · simp [hp,bind,Except.bind,Except.mapError,w,throw,throwThe,MonadExceptOf.throw] at h

end MachoLink
