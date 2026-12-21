import LinkReferenceScriptSymbols

/-! Give linker-generated data the same relocation, packing and audit
path as an ordinary input. A single in-memory ET_REL has one section
per directive, a null symbol and a combined name table. -/
namespace LinkReference.ScriptData
open LinkObjects Relr.Elf Relr.Dynamic Packing

structure Field where
  name : Name
  width : Nat
  flags : Nat
  value : Nat := 0
  nobits : Bool := false
  deriving DecidableEq

def Field.cell (x : Nat × Field) : Cell :=
  if x.2.nobits then ⟨64+8*x.1,1,0⟩
  else ⟨64+8*x.1,x.2.width,x.2.value % (256^x.2.width)⟩

def Field.header (strings : NameIndex.Resolver) (off : Nat) (x : Nat × Field) :=
  sectionCells (off+64*(x.1+1)) (strings.find x.2.name) (if x.2.nobits then 8 else 1)
    (x.2.flags ||| 0x200000) 0 (64+8*x.1) x.2.width 0 0 1 0

structure Encoding where
  size : Nat
  cells : List Cell

/-- Keep each slot eight bytes apart in the intermediate object.
The output uses its exact width and alignment one. SHF_GNU_RETAIN
preserves directives even when no label points at their bytes.
Give the synthetic object the selected files' merged properties so
that it cannot clear a feature or add an ISA requirement. -/
def encoding (machine flags : Nat) (props : LinkProperty.Rows) (fs : List Field) : Encoding :=
  let data := LinkProperty.encode props
  let pos := 64 + 8*fs.length
  let n := fs.length + (!props.isEmpty).toNat
  let syms := pos + data.length
  let names := syms + 24
  let tab := LinkReserved.ascii ".symtab"
  let strings := LinkReserved.ascii ".strtab"
  let entries := fs.map Field.name ++ (if props.isEmpty then [] else [LinkProperty.name]) ++ [tab,strings]
  let table := pool entries
  let indices := NameIndex.lookup entries
  let off := roundTo 8 (names + table.length)
  let hdr := (elfHeader 0 0 0 off (n+3) 1 machine flags).filter fun c => c.pos != 32 && c.pos != 54
  let note := if props.isEmpty then [] else
    sectionCells (off+64*n) (indices.find LinkProperty.name) 7 2 0 pos data.length 0 0 8 0
  let tail := fs.indexed.flatMap (Field.header indices off) ++ note ++
    sectionCells (off+64*(n+1)) (indices.find tab) 2 0 0 syms 24 (n+2) 1 8 24 ++
    sectionCells (off+64*(n+2)) (indices.find strings) 3 0 0 names table.length 0 0 1 0
  ⟨off+64*(n+3),hdr ++ fs.indexed.map Field.cell ++ (literalCells pos data ++ literalCells names table) ++ tail⟩

def encode (machine flags : Nat) (props : LinkProperty.Rows) (fs : List Field) : ResultOf ByteArray := do
  need (fs.length + (!props.isEmpty).toNat + 3 < 0xff00) "too many script data commands"
  let enc := encoding machine flags props fs
  let some b := Cell.pack enc.size enc.cells | throw "cannot encode script data"
  return b

/-- Classify from actual first claims after GC, before inserting the
private inputs. GNU ld defaults an output with only data commands to
writable PROGBITS. An initialized field cannot occupy NOBITS. -/
def fields (xs : List Merge.Input) : List (Nat × Script.Command) → ResultOf (List Field)
  | [] => pure []
  | (i,c)::cs => do
    let (members,left) := xs.partition (Script.claims c)
    let words := c.body.indexed.filterMap (ScriptWords.word i)
    if !words.isEmpty then
      need (members.all fun m => m.kind == 1 && !isTls m.flags)
        "unsupported script data in zero-fill or TLS output"
    let flags := (members.head?.map (fun x => x.flags &&& 7)).getD 3
    let here := if members.isEmpty && ScriptWords.reserve c then
        [Field.mk ((ScriptWords.blank i).toList.map Char.toNat) 1 3 0 true]
      else words.map fun w => Field.mk (w.name.toList.map Char.toNat) w.width flags 0 false
    return here ++ (← fields left cs)

/-- The object reader skips empty inputs, so use a one-byte NOBITS
marker and remove that byte for the initial measurement only. -/
def sizing (j : Job) :=
  {j with parts := j.parts.map fun p => if ScriptLayout.reserved p then {p with size := 0} else p}

def fill (p : Plan ps) (f : Field) : ResultOf Field := do
  if f.nobits then
    let some g := p.groups.find? (·.first.name == f.name) | return {f with width := 0}
    let some a := g.requested | throw "missing script reservation address"
    need g.rest.isEmpty "mixed script reservation"
    return {f with width := finish a g.parts g.padding - a}
  let some (v,_) := p.symbols.lookup (String.ofList (f.name.map Char.ofNat))
    | throw "missing script data value"
  return {f with value := v}

def contents (j : Job) (external : Option Nat) (fs : List Field) : ResultOf (List Field) := do
  let some p := ScriptSymbols.evaluate j external | throw "unsupported script data placement"
  return (← fs.mapM (fill p)).filter (·.width != 0)

def byte (id : Nat) (x : Nat × Nat) : LinkPlan.Site :=
  ⟨id,x.1,.literal,none,x.2,false⟩

/-- Relate the decoded, pre-relocation input to the evaluated directive.
No candidate output bytes are supplied to this check. -/
def Represents (j : Job) (f : Field) :=
  ∃ p ∈ j.parts, p.name = f.name ∧ p.size = f.width ∧ p.zeroFill = f.nobits ∧
    p.flags &&& 7 = f.flags ∧ p.block.sites =
      if f.nobits then [] else (Relr.octets f.width f.value).indexed.map (byte p.block.id)

instance (j : Job) (f : Field) : Decidable (Represents j f) := by
  unfold Represents
  infer_instance

/-- A zero-length reservation disappears. Remeasure the remaining
commands in that case, since dropping a load can change SIZEOF_HEADERS. -/
def measure (machine flags : Nat) (props : LinkProperty.Rows) (external : Option Nat) (append : ByteArray → ResultOf α)
    (survey : α → ResultOf Job) (slots : List Field) : ResultOf (List Field) := do
  let trial ← append (← encode machine flags props slots)
  let full ← contents (← survey trial) external slots
  if full.length == slots.length then return full
  let reduced ← append (← encode machine flags props full)
  contents (← survey reduced) external slots

/-- The first placement reserves the widths. The final one uses the
same script on actual contents, including the candidate header count
during an alternate-layout audit. -/
def materialize (machine flags : Nat) (opt : LinkOptions) (external : Option Nat)
    (base : α) (append : ByteArray → ResultOf α) (observe : α → ResultOf Job)
    (survey : α → ResultOf Job := fun x => sizing <$> observe x) : ResultOf α := do
  let some src := opt.script | return base
  let some cs := Script.script src | throw "unsupported script"
  if (ScriptWords.words cs).isEmpty && !cs.any ScriptWords.reserve then return base
  let j ← observe base
  let xs := j.parts.map Part.scriptInput
  need (!xs.any fun x => (Script.spelling x).startsWith ScriptWords.tag) "reserved script data name"
  let slots ← fields xs (ScriptOrphans.extend (opt.fileRules j.source.input cs) xs).indexed
  if (ScriptWords.words cs).isEmpty && slots.isEmpty then return base
  let full ← measure machine flags j.propertyRows external append survey slots
  let final ← append (← encode machine flags j.propertyRows full)
  let placed ← observe final
  need (placed.propertyRows == j.propertyRows) "script data changed GNU properties"
  let actual ← contents placed external slots
  need (decide (actual = full)) "unstable script data values"
  need (decide (∀ f ∈ full, Represents placed f)) "invalid script data input"
  return final

def input (r : Request) : ResultOf Job := do
  parseWith r.regular (← r.members) r.gc r.options .reference

/-- A generated object goes before an open lazy group. Shift the
origins of those members by the same one slot as their section IDs. -/
def append (r : Request) (b : ByteArray) : ResultOf Request := do
  let slots := r.options.origins
  let i := r.regular.length
  let origins := if i < slots.size then slots.extract 0 i ++ #[none] ++ slots.extract i else slots
  return {r with regular := r.regular ++ [b], options := {r.options with origins}}

def prepare (r : Request) (external : Option Nat) : ResultOf Request :=
  materialize 62 0 r.options external r (append r) input

end LinkReference.ScriptData
