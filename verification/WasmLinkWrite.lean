import WasmLinkPlan
import WasmLinkMeaningCheck
import WasmLinkReloc
import WasmLinkTables

/-! Write the module that a plan describes, except its custom sections. Each
relocated field gets the number that its claim asks for, in the
encoding of its relocation type. -/
namespace WasmLink.Meaning
open CoreLink Tables

/-- A number in the fewest bytes, or in all that the relocation reserves. -/
def encodeField (short : Bool) (f : Field) (v : Int) : ByteArray :=
  if short ∧ f.leb then
    if f.signed then putSigned (f.number v) else putUnsigned (f.number v).toNat
  else ⟨(f.encode v).toArray⟩

/-- `b` with a new number in each field. -/
def fillFields (short : Bool) (b : ByteArray) (fixups : Array Fixup) (value : Fixup → Result Int) : Result ByteArray := do
  let mut out := ByteArray.emptyWithCapacity b.size
  let mut done := 0
  for fx in fixups do
    let r ← must (rule fx.kind) s!"unsupported relocation type {fx.kind}"
    let v ← value fx
    require (r.fits false v) s!"relocation type {fx.kind} at {fx.offset} is out of range: {v}"
    out := out ++ b.extract done fx.offset ++ encodeField short r.field v
    done := fx.offset+r.field.width
  return out ++ b.extract done b.size

structure Writer extends Plan where
  types : Array FuncType
  typeAt : Std.HashMap FuncType Nat

/-- The number that a claim asks for. -/
def Writer.value (w : Writer) (c : Claim) : Result Int := do
  let number (t : Thing) := must (w.image.at t) s!"{repr t} has no number"
  let constant (a : Address) := must w.constantAt[a]? s!"no global holds {repr a}"
  match c with
  | .thing t offset => return (← number t)+offset
  | .number n | .storable _ n => return n
  | .type t => return ← must w.typeAt[t]? s!"no type {repr t}"
  | .loaded .. | .pointer .. | .fixedPointer _ => return ← constant (← w.image.pointed w.link.options c)
  -- The relocator changes it.
  | .stored .. => return 0
  | .trap t => return w.firstTrap+(← must (w.traps.idxOf? t) "no trapping function")
  -- As in wasm-ld, a weak reference with the wrong type finds null.
  | .trapAddress _ base true => return -base
  | .trapAddress t base false => return (w.firstTrapSlot+(← must (w.trapSlots.idxOf? t) "no table entry") : Int)-base

def Writer.contents (w : Writer) (short : Bool) (f : Nat) (here : Option Nat) (b : ByteArray) (fixups : Array Fixup) :
    Result ByteArray :=
  fillFields short b fixups fun fx => do w.value (← w.link.claim w.image f here fx)

def leb (n : Nat) : ByteArray := Codec.u32.put n

def Op.bytes : Op → ByteArray
  | .call i => single 0x10 ++ leb i
  | .localGet i => single 0x20 ++ leb i
  | .drop => single 0x1a
  | .unreachable => single 0x00
  | .globalGet i => single 0x23 ++ leb i
  | .globalSet i => single 0x24 ++ leb i
  | .const wide v => single (if wide then 0x42 else 0x41) ++ putSigned v
  | .add wide => single (if wide then 0x7c else 0x6a)
  | .fill => ⟨#[0xfc, 0x0b, 0x00]⟩
  -- Addresses in data need not be aligned.
  | .store wide offset => single (if wide then 0x37 else 0x36) ++ leb 0 ++ leb offset

/-- A function without locals. -/
def codeOf (ops : List Op) : ByteArray := single 0 ++ join (ops.map Op.bytes) ++ single 0x0b

/-- Work out an address from globals. -/
def Writer.addressCode (w : Writer) (a : Address) : Result (List Op) := do
  let wide := w.link.options.wide
  let base (name : String) := must (w.image.at (.outside "env" name (.global (w.link.options.pointer false)))) s!"no {name}"
  let from_ (global : Nat) := .globalGet global :: if a.offset = 0 then [] else
    [.const wide (wrap true (if wide then 2^64 else 2^32) a.offset), .add wide]
  match a.base with
  | .fixed => return [.const wide (wrap true (if wide then 2^64 else 2^32) a.offset)]
  | .memory => return from_ (← base "__memory_base")
  | .table => return from_ (← base "__table_base")
  | .given g => return from_ g

/-- What the relocator does for the data that is placed. -/
def Writer.relocatorCode (w : Writer) : Result (List Op) := do
  let l := w.link
  let mut code := #[]
  for g in w.groups do for (f, s, a) in g.parts do
    let (_, _, fixups) ← must (l.segment? f s) "discarded segment"
    for fx in fixups do
      if let .stored here t offset ← l.claim w.image f (some a) fx then
        let n ← must (w.image.at t) s!"{repr t} has no number"
        code := code ++ (← w.addressCode (l.options.addressOf (.made "") here 0)) ++ (← w.addressCode (l.options.addressOf t n offset))
          |>.push (.store l.options.wide 0)
  return code.toList

def Writer.startCode (w : Writer) : Result (List Op) := do
  let mut code := #[]
  for a in w.constants do
    if a.base ≠ .fixed then
      code := code ++ (← w.addressCode a) |>.push (.globalSet (← must w.constantAt[a]? "no global"))
  return code.toList

/-- The code of a function, whose type is known. -/
def Writer.function (w : Writer) (s : Source) : Result (FuncType × ByteArray) := do
  let l := w.link
  match s with
  | .trap t => return (t, codeOf [.unreachable])
  | .start => return (⟨[], []⟩, codeOf (← w.startCode))
  | .relocator => return (⟨[], []⟩, codeOf (← w.relocatorCode))
  | .thing (.func f i) =>
    let o ← must l.files[f]? "no such file"
    let g ← must (defined? o.module isFunc o.module.functions i) s!"{o.path}: no function {i}"
    let fixups ← must (defined? o.module isFunc o.code i) s!"{o.path}: no function {i}"
    let type ← must (Meaning.typeAt o.module g.type) s!"{o.path}: function {i} has an unsupported type"
    return (type, ← label s!"{o.path}, function {i}" (w.contents w.settings.compress f none g.body fixups))
  | .thing (.made _) =>
    return (⟨[], []⟩, codeOf (← must (l.construction w.image) "a constructor takes arguments"))
  | .thing (.command t) =>
    let type ← must (l.typeOf t) "an exported function has no type"
    let constructs := !(l.running w.image.live).isEmpty
    return (type, codeOf (← must (l.commandCode w.image t type constructs) "cannot wrap an exported function"))
  | .thing t => throw s!"{repr t} is not a function"

/-- A number as wide as an address or a table index. -/
def constant (wide : Bool) (v : Nat) : Expr :=
  expression [if wide then .i64 (wrap true (2^64) v) else .i32 (wrap true (2^32) v)]

/-- A global that holds an address. -/
def pointerGlobal (wide mutable : Bool) (v : Nat) : Global :=
  ⟨⟨if wide then .i64 else .i32, mutable⟩, constant wide v⟩

def Writer.global (w : Writer) (t : Thing) : Result Global := do
  let number := pointerGlobal w.link.options.wide
  match t with
  | .global f i =>
    let o ← must w.link.files[f]? "no such file"
    must (defined? o.module isGlobal o.module.globals i) s!"{o.path}: no global {i}"
  | .made "__stack_pointer" => return number true (← must w.image.stackTop "no stack")
  | .made "__memory_base" => return number false 0
  | .made "__table_base" => return number false w.image.tableBase
  | .made "__tls_base" => return number false w.image.threadBase
  | _ => throw s!"{repr t} is not a global"

/-- The contents of a group of segments, with zeros between them. -/
def Writer.group (w : Writer) (g : Group) : Result ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (g.stop-g.start)
  for (f, s, a) in g.parts do
    let o ← must w.link.files[f]? "no such file"
    let (info, b, fixups) ← must (w.link.segment? f s) "discarded segment"
    for _ in [g.start+out.size:a] do out := out.push 0
    out := out ++ (← label s!"{o.path}, {info.name}" (w.contents false f (some a) b fixups.toArray))
  return out

def Writer.shape (w : Writer) : Shape → Result External
  | .func t => return .func (← must w.typeAt[t]? "no such type")
  | .table t => return .table t
  | .memory l => return .memory l
  | .global g => return .global g
  | .tag t => return .tag (← must w.typeAt[t]? "no such type")

def Writer.tableType (w : Writer) : TableType :=
  let n := w.settings.tableBase+w.slots.size
  ⟨nullableFunctionType, ⟨n, if w.settings.growableTable ∨ w.settings.importTable then none else some n, false, w.wideTable, none⟩⟩

/-- Every function type that the module mentions, and the number of each. -/
def Plan.functionTypes (p : Plan) (functions : Array FuncType) : Result Interned := do
  let l := p.link
  let mut types : Interned := {}
  for t in p.imports do match t with
    | .outside _ _ (.func t) | .outside _ _ (.tag t) => types := (intern types t).1
    | _ => pure ()
  for t in functions do types := (intern types t).1
  let mut files : Std.HashMap Nat (Array Nat) := {}
  for t in p.tags do if let .tag f i := t then
    let o ← must l.files[f]? "no such file"
    files := files.insert f ((files.getD f #[]).push (← must (defined? o.module isTag o.module.tags i) "no such tag"))
  for s in p.functions do if let .thing (.func f i) := s then
    let o ← must l.files[f]? "no such file"
    for fx in (defined? o.module isFunc o.code i).getD #[] do
      if let .type n := fx.target then files := files.insert f ((files.getD f #[]).push n)
  for f in l.listed do
    for n in files.getD f #[] do
      let o ← must l.files[f]? "no such file"
      types := (intern types (← must (Meaning.typeAt o.module n) s!"{o.path}: unsupported type {n}")).1
  return types

/-- The type of each function, which has to be known before any code. -/
def Plan.sourceType (p : Plan) : Source → Result FuncType
  | .trap t => .ok t
  | .start | .relocator => .ok ⟨[], []⟩
  | .thing (.command t) | .thing t => must (p.link.typeOf t) s!"{repr t} has an unsupported type"

/-- An export with the number of what it stands for. -/
def Writer.export_ (w : Writer) (wraps : Bool) (o : Offered) : Result Export := do
  let c ← must (exportClaim w.link.options wraps o.space o.what) s!"cannot export {o.name}"
  return ⟨o.name, o.space, (← w.value c).toNat⟩

def outsideFunctions (imports : Array Thing) : Nat :=
  imports.countP fun | .outside _ _ (.func _) => true | _ => false

/-- The writer, the module without custom sections, and the name of each data segment. -/
def Plan.write (p : Plan) : Result (Writer × Module × Array String) := do
  let s := p.settings
  let interned ← p.functionTypes (← p.functions.mapM p.sourceType)
  let w : Writer := {toPlan := p, types := interned.types, typeAt := interned.index}
  let type (t : FuncType) := must w.typeAt[t]? "no such type"
  let functions ← p.functions.mapM fun f => do
    let (t, body) ← w.function f
    return (⟨← type t, body⟩ : Function)
  let mut data := #[]
  let mut names := #[]
  let base (name : String) (fixed : Nat) (wide : Bool) : Result Expr := do
    if !s.options.movable then return constant wide fixed
    return expression [.global (← must (p.image.at (.outside "env" name (.global (s.options.pointer false)))) s!"no {name}")]
  -- Only one segment can start at a base without adding to it, which older engines do not do.
  let groups ← if s.options.movable ∧ !p.groups.isEmpty then do
      let mut all := ByteArray.empty
      for g in p.groups do
        for _ in [all.size:g.start] do all := all.push 0
        all := all ++ (← w.group g)
      pure #[(".data", 0, all)]
    else p.groups.mapM fun g => return (g.name, g.start, ← w.group g)
  for (name, start, b) in groups do
    -- Imported memory may hold something, so its zeros have to be written.
    if b.isEmpty ∨ (isBss name ∧ s.importMemory.isNone ∧ b.data.all (· == 0)) then continue
    data := data.push {placement := .active 0 (← base "__memory_base" start s.options.wide), bytes := b}
    names := names.push name
  let mut imports := #[]
  if let some (module, name) := s.importMemory then imports := imports.push ⟨module, name, .memory p.memory⟩
  if s.importTable then imports := imports.push ⟨"env", tableName, .table w.tableType⟩
  for t in p.imports do if let .outside module name shape := t then
    imports := imports.push ⟨module, name, ← w.shape shape⟩
  let tables ← p.tables.mapM fun
    | .table f i => do
      let o ← must p.link.files[f]? "no such file"
      must (defined? o.module isTable o.module.tables i) s!"{o.path}: no table {i}"
    | _ => throw "not a table"
  let tags ← p.tags.mapM fun
    | .tag f i => do
      let o ← must p.link.files[f]? "no such file"
      type (← must ((defined? o.module isTag o.module.tags i).bind (Meaning.typeAt o.module)) s!"{o.path}: no tag {i}")
    | _ => throw "not a tag"
  let globals ← p.globals.mapM w.global
  let exports ← p.offers.toArray.mapM (w.export_ (w.link.wrapsCommands w.image.live))
  let first := (outsideFunctions p.imports)
  let own (f : Source → Bool) := (p.functions.findIdx? f).map (first+·)
  let relocators := (own fun | .relocator => true | _ => false).toArray.map fun n => (⟨relocator, .func, n⟩ : Export)
  let slotBase ← base "__table_base" s.tableBase p.wideTable
  let module : Module := {
    types := w.types, imports, functions, tags, data
    tables := (if p.hasTable ∧ !s.importTable then #[w.tableType] else #[]) ++ tables
    memories := if s.importMemory.isSome then #[] else #[p.memory]
    globals := globals ++ p.constants.map fun a =>
      if a.base = .fixed then pointerGlobal s.options.wide false a.offset else pointerGlobal s.options.wide true 0
    start := own fun | .start => true | _ => false
    exports := (s.options.memoryNames.toArray.map (⟨·, .memory, 0⟩)) ++ exports ++ relocators
    elements := if p.slots.isEmpty then #[] else
      #[⟨.active p.image.table slotBase, functionType, p.slots.map functionRef⟩] }
  return (w, module, names)

end WasmLink.Meaning
