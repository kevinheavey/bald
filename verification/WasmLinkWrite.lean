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

/-- The contents of a group of segments, and the number of the output's segment that holds
them. Zeros need none. -/
structure Piece where
  group : Group
  bytes : ByteArray
  segment : Option Nat
  deriving Inhabited

structure Writer extends Plan where
  types : Array FuncType
  typeAt : Std.HashMap FuncType Nat
  pieces : Array Piece := #[]

/-- The global that holds each thread's own address of what the first thread has at `a`. -/
def Writer.pointerAt (w : Writer) (a : Nat) : Option Nat :=
  (w.pointers.idxOf? a).map (w.constants.size+w.globals.size+(w.imports.countP fun
    | .outside _ _ (.global _) => true
    | _ => false)+·)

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
  | .threadOffset .. => return ← constant (← w.image.pointed w.link.options c)
  | .threadPointer .. => return ← must (w.pointerAt (← w.image.pointed w.link.options c).offset) "no global holds the address of a thread-local"
  | .trap t => return w.firstTrap+(← must (w.traps.idxOf? t) "no trapping function")
  -- As in wasm-ld, a weak reference with the wrong type finds null.
  | .trapAddress _ base true => return -base
  | .trapAddress t base false => return (w.firstTrapSlot+(← must (w.trapSlots.idxOf? t) "no table entry") : Int)-base

def Writer.contents (w : Writer) (short : Bool) (f : Nat) (here : Option Nat) (b : ByteArray) (fixups : Array Fixup) :
    Result ByteArray :=
  fillFields short b fixups fun fx => do w.value (← w.link.claim w.image f here fx)

def leb (n : Nat) : ByteArray := Codec.u32.put n

def signed (bits v : Nat) : ByteArray := putSigned (wrap true (2^bits) v)

def Op.bytes : Op → ByteArray
  | .unreachable => single 0x00
  | .block => ⟨#[0x02, 0x40]⟩
  | .«end» => single 0x0b
  | .br n => single 0x0c ++ leb n
  | .brTable depths last => single 0x0e ++ leb depths.length ++ join (depths.map leb) ++ leb last
  | .call i => single 0x10 ++ leb i
  | .drop => single 0x1a
  | .localGet i => single 0x20 ++ leb i
  | .localSet i => single 0x21 ++ leb i
  | .localTee i => single 0x22 ++ leb i
  | .globalGet i => single 0x23 ++ leb i
  | .globalSet i => single 0x24 ++ leb i
  -- Addresses in data need not be aligned.
  | .store wide offset => single (if wide then 0x37 else 0x36) ++ leb 0 ++ leb offset
  | .const wide v => if wide then single 0x42 ++ signed 64 v else single 0x41 ++ signed 32 v
  | .add wide => single (if wide then 0x7c else 0x6a)
  | .copy s => ⟨#[0xfc, 8]⟩ ++ leb s ++ single 0
  | .dropData s => ⟨#[0xfc, 9]⟩ ++ leb s
  | .fill => ⟨#[0xfc, 11, 0]⟩
  | .notify => ⟨#[0xfe, 0x00, 2, 0]⟩
  | .wait => ⟨#[0xfe, 0x01, 2, 0]⟩
  | .mark => ⟨#[0xfe, 0x17, 2, 0]⟩
  | .exchange => ⟨#[0xfe, 0x48, 2, 0]⟩

/-- A function with at most one local besides its arguments. -/
def codeOf (ops : List Op) (var : Option ValType := none) : ByteArray :=
  let vars := match var with
    | some t => ⟨#[1, 1, if t == .i64 then 0x7e else 0x7f]⟩
    | none => single 0
  vars ++ join (ops.map Op.bytes) ++ single 0x0b

/-- Work out an address from globals. -/
def Writer.addressCode (w : Writer) (a : Address) : Result (List Op) := do
  let wide := w.link.options.wide
  let base (name : String) := must (w.image.at (.outside "env" name (.global (w.link.options.pointer false)))) s!"no {name}"
  let from_ (global : Nat) := .globalGet global :: if a.offset = 0 then [] else
    [.const wide a.offset, .add wide]
  match a.base with
  | .fixed => return [.const wide a.offset]
  | .memory => return from_ (← base "__memory_base")
  | .table => return from_ (← base "__table_base")
  | .given g => return from_ g
  | .argument => return .localGet 0 :: if a.offset = 0 then [] else [.const wide a.offset, .add wide]

/-- Store the addresses that data should hold. In shared memory, each thread does that for its thread-locals. -/
def Writer.relocatorCode (w : Writer) (threads : Bool) : Result (List Op) := do
  let l := w.link
  let mut code := #[]
  for g in w.groups do if (l.options.shared && g.name == ".tdata") == threads then for (f, s, a) in g.parts do
    let (_, _, fixups) ← must (l.segment? f s) "discarded segment"
    for fx in fixups do
      if let .stored here t offset ← l.claim w.image f (some a) fx then
        let n ← must (w.image.at t) s!"{repr t} has no number"
        let here := if threads then ⟨.argument, here-w.image.threadBase⟩ else l.options.addressOf (.made "") here 0
        code := code ++ (← w.addressCode here) ++ (← w.addressCode (l.options.addressOf t n offset))
          |>.push (.store l.options.wide 0)
  return code.toList

/-- Set the globals that hold addresses in a module without a fixed one. -/
def Writer.startCode (w : Writer) : Result (List Op) := do
  let mut code := #[]
  for a in w.constants do
    if a.base ≠ .fixed then
      code := code ++ (← w.addressCode a) |>.push (.globalSet (← must w.constantAt[a]? "no global"))
  -- With shared memory, each thread has its own.
  if w.link.options.movable ∧ !w.link.options.shared then if let some base := w.image.at (.made "__tls_base") then
    code := code ++ (← w.addressCode ⟨.memory, w.image.threadBase⟩) |>.push (.globalSet base)
  return code.toList

/-- The segment with the first contents of the thread-locals, if there are any. -/
def Writer.template (w : Writer) : Option Piece := w.pieces.find? (·.group.name == ".tdata")

/-- `__wasm_init_tls`, which gets the address of a new thread's block. -/
def Writer.threadCode (w : Writer) : Result (List Op) := do
  let some p := w.template | return []
  let base ← must (w.image.at (.made "__tls_base")) "no __tls_base"
  let wide := w.settings.options.wide
  let sets ← w.pointers.toList.mapM fun a => do
    return [.globalGet base, .const wide (a-w.image.threadBase), .add wide,
      .globalSet (← must (w.pointerAt a) "no such pointer")]
  return [.localGet 0, .globalSet base] ++ sets.flatten ++
    [.localGet 0, .const false 0, .const false p.bytes.size, .copy (← must p.segment "no thread-local segment")] ++
    (← w.relocatorCode true)

/-- `__wasm_init_memory`, the start function, which works in one thread only. -/
def Writer.initCode (w : Writer) (flag : Nat) : Result ByteArray := do
  let o := w.settings.options
  let address (a : Nat) := w.addressCode ⟨if o.movable then .memory else .fixed, a⟩
  let stores ← w.pieces.toList.mapM fun p => do
    let start ← address p.group.start
    let own ← if p.group.name != ".tdata" then pure [] else
      pure (start ++ [.globalSet (← must (w.image.at (.made "__tls_base")) "no __tls_base")])
    return start ++ own ++ [.const false 0] ++ match p.segment with
      | some s => [.const false p.bytes.size, .copy s]
      -- The size of a fill is as wide as an address, unlike that of a copy.
      | none => [.const o.wide p.bytes.size, .fill]
  let sets ← w.pointers.toList.mapM fun a => do
    return (← address a) ++ [.globalSet (← must (w.pointerAt a) "no such pointer")]
  -- New threads still need the thread-locals.
  let drops := w.pieces.toList.filterMap fun p => if p.group.name == ".tdata" then none else p.segment.map .dropData
  let work := stores.flatten ++ sets.flatten
  if !o.movable then return codeOf (once (.const o.wide flag) work drops)
  return codeOf ((← w.startCode) ++ (← address flag) ++ [.localSet 0] ++ once (.localGet 0) work drops) (some (if o.wide then .i64 else .i32))

/-- The code of a function, whose type is known. -/
def Writer.function (w : Writer) (s : Source) : Result (FuncType × ByteArray) := do
  let l := w.link
  match s with
  | .trap t => return (t, codeOf [.unreachable])
  | .start => return (⟨[], []⟩, codeOf (← w.startCode))
  | .relocator => return (⟨[], []⟩, codeOf (← w.relocatorCode false))
  | .thing (.func f i) =>
    let o ← must l.files[f]? "no such file"
    let g ← must (defined? o.module isFunc o.module.functions i) s!"{o.path}: no function {i}"
    let fixups ← must (defined? o.module isFunc o.code i) s!"{o.path}: no function {i}"
    let type ← must (Meaning.typeAt o.module g.type) s!"{o.path}: function {i} has an unsupported type"
    return (type, ← label s!"{o.path}, function {i}" (w.contents w.settings.compress f none g.body fixups))
  | .thing (.made "__wasm_init_tls") => return (← must (l.typeOf (.made threadName)) "no type", codeOf (← w.threadCode))
  | .thing (.made "__wasm_init_memory") =>
    return (⟨[], []⟩, ← w.initCode (← must w.flag "nothing to initialize"))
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
  -- Start-up code sets this if it can differ.
  | .made "__tls_base" => return if w.settings.options.shared ∨ w.settings.options.movable then number true 0 else number false w.image.threadBase
  | .made "__tls_size" => return number false w.image.threadSize
  | .made "__tls_align" => return number false w.image.threadAlign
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
  let c ← must (w.link.exportClaim wraps o.space o.what) s!"cannot export {o.name}"
  return ⟨o.name, o.space, (← w.value c).toNat⟩

def outsideFunctions (imports : Array Thing) : Nat :=
  imports.countP fun | .outside _ _ (.func _) => true | _ => false

/-- The writer, the module without custom sections, and the name of each data segment. -/
def Plan.write (p : Plan) : Result (Writer × Module × Array String) := do
  let s := p.settings
  let interned ← p.functionTypes (← p.functions.mapM p.sourceType)
  let w : Writer := {toPlan := p, types := interned.types, typeAt := interned.index}
  let type (t : FuncType) := must w.typeAt[t]? "no such type"
  let mut data := #[]
  let mut names := #[]
  let mut pieces := #[]
  let base (name : String) (fixed : Nat) (wide : Bool) : Result Expr := do
    if !s.options.movable then return constant wide fixed
    return expression [.global (← must (p.image.at (.outside "env" name (.global (s.options.pointer false)))) s!"no {name}")]
  -- Only one segment can start at a base without adding to it, which older engines do not do.
  let groups ← if s.options.movable ∧ !s.options.shared ∧ !p.groups.isEmpty then do
      let mut all := ByteArray.empty
      for g in p.groups do
        for _ in [all.size:g.start] do all := all.push 0
        all := all ++ (← w.group g)
      pure #[((⟨".data", 0, all.size, #[], 1⟩ : Group), all)]
    else p.groups.mapM fun g => return (g, ← w.group g)
  for (g, b) in groups do
    if b.isEmpty then continue
    let zero := isBss g.name ∧ b.data.all (· == 0)
    -- Imported memory may hold something, so its zeros have to be written, here or by code.
    if zero ∧ !s.options.shared ∧ s.importMemory.isNone then continue
    if zero ∧ s.options.shared then
      pieces := pieces.push ⟨g, b, none⟩
      continue
    pieces := pieces.push ⟨g, b, some data.size⟩
    let placement ← if s.options.shared then pure .passive else pure (.active 0 (← base "__memory_base" g.start s.options.wide))
    data := data.push {placement, bytes := b}
    names := names.push g.name
  let w := {w with pieces}
  let functions ← p.functions.mapM fun f => do
    let (t, body) ← w.function f
    return (⟨← type t, body⟩ : Function)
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
    globals := globals ++ (p.constants.map fun a =>
      if a.base = .fixed then pointerGlobal s.options.wide false a.offset else pointerGlobal s.options.wide true 0) ++
      p.pointers.map fun _ => pointerGlobal s.options.wide true 0
    start := own fun | .start | .thing (.made "__wasm_init_memory") => true | _ => false
    exports := (s.options.memoryNames.toArray.map (⟨·, .memory, 0⟩)) ++ exports ++ relocators
    elements := if p.slots.isEmpty then #[] else
      #[⟨.active p.image.table slotBase, functionType, p.slots.map functionRef⟩] }
  return (w, module, names)

end WasmLink.Meaning
