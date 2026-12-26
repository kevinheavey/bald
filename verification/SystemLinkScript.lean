import SystemLinkLayout

/-! Run a placement script on the sections of a link. A script can read
symbols, sizes and addresses that it only defines later. So run it again
with the results of the last run, until they no longer change. -/
namespace SystemLink.Scripted
open Std Relr.Dynamic
open Relr.Dynamic.Script (Tree Env Later)

inductive Piece where
  | atom (index : Nat)
  | made (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- A section to place, from an input or from the linker. -/
structure Member where
  piece : Piece
  /-- The file and section names that selectors compare. -/
  file : Nat
  name : String
  kind : Nat
  flags : Nat
  align : Nat
  size : Nat
  stride : Nat := 0
  /-- Code that must not come at the end of a page. -/
  fragile : List Nat := []
  deriving Inhabited, DecidableEq

def Member.writes (m : Member) := m.flags &&& 1 != 0
def Member.code (m : Member) := m.flags &&& 4 != 0
def Member.tls (m : Member) := m.flags &&& 0x400 != 0
def Member.zero (m : Member) := m.kind == 8

private def Member.sortable (m : Member) : Merge.Input :=
  ⟨m.file,0,letters m.name,m.flags,m.kind,m.align,m.size,0,0⟩

inductive Part where
  | item (i : Item)
  | members (ms : List Member)
  deriving Inhabited

/-- A statement with the sections that it takes. -/
inductive Step where
  | assign (a : Assign)
  | check (test : Tree) (message : String)
  | output (o : Output) (parts : List Part)
  deriving Inhabited

/-- Follow -Ttext and --section-start, which win over the script. A section that the script does not
mention goes behind all others then, because the ones after it would follow it to its address. -/
def settled (starts : List (String × Nat)) (s : Source) (steps : List Step) : List Step :=
  let known := s.statements.filterMap fun | .output o => some o.name | _ => none
  let (last,rest) := steps.partition fun | .output o _ => starts.any (·.1 == o.name) && !known.contains o.name | _ => false
  (rest ++ last).map fun
    | .output o ps => match starts.lookup o.name with
      | some a => .output {o with address := some (.atom (toString a))} ps
      | none => .output o ps
    | s => s

def Step.members : Step → List Member
  | .output _ ps => ps.flatMap fun | .members ms => ms | _ => []
  | _ => []

/-- The name of a contribution for selectors. Tentative definitions are
called COMMON, and belong to a file that asks for them. -/
def nameOf (files : Array ObjectFile) (file : Nat) (c : Contribution) : Nat × String :=
  if files[file]!.path == "<common>" then (c.link,"COMMON") else (file,c.name)

def tableOf (s : Source) (files : Array ObjectFile) (extra : List String) : Table :=
  Table.make s (files.toList.map (·.path)) (extra ++ "COMMON" :: files.toList.flatMap fun f => f.sections.toList.map (·.name))

/-- GNU ld's names for sections that the linker makes. -/
def aliases (m : Machine) (static : Bool) (name : String) : List String := List.map m.spell <|
  match name with
  -- GNU ld names these tables after the sections that they relocate.
  | ".rela.dyn" => [name,".rela.got",".rela.data"]
  | ".rela.plt" => if static then [".rela.iplt",".rela.plt"] else [name]
  | ".dynrelro" => [name,".data.rel.ro"]
  | _ => [name]

/-- Everything to place, inputs first. Unwind records stay together up to
the zero word that ends them. -/
def membersOf (p : Plan) (made : Array OutputSection) : Array Member := Id.run do
  let mut out := #[]
  let mut frames := false
  for i in [:p.atoms.size] do
    let a := p.atoms[i]!
    let c := a.data
    let (file,name) := nameOf p.link.source.files a.file c
    let first := Frames.named c && !frames
    if first then frames := true
    out := out.push ⟨.atom i,file,name,c.kind,c.flags &&& 0x407,if first then p.machine.word else c.align,c.size,0,
      if p.options.erratum && c.code then AArch64.fragiles c.data else []⟩
  let linker := p.link.source.files.size
  if frames then out := out.push ⟨.made ".eh_frame.end",linker,".eh_frame",1,2,1,4,0,[]⟩
  for s in made do
    out := out.push ⟨.made s.name,linker,s.name,s.kind,s.flags,s.align,s.size,s.stride,[]⟩
  return out

def mergesInto (o : Output) (name : String) : Bool :=
  o.name == name && !o.discards && o.only.isNone && o.storage != .unloaded

private def insertAt (steps : List Step) (i : Nat) (s : Step) := steps.take i ++ s :: steps.drop i

/-- Where a section that no rule mentions goes: after the last output
like it and the labels that follow, or else near something similar. -/
private def berth (steps : List Step) (m : Member) : Nat :=
  let has := fun (p : Member → Bool) (s : Step) => !s.members.isEmpty && s.members.any p
  let labels := fun (ss : List Step) => (ss.takeWhile fun | .assign a => a.name != "." | _ => false).length
  let last := fun (p : Member → Bool) =>
    ((steps.zipIdx.reverse.find? fun (s,_) => has p s).map fun (_,i) => i+1+labels (steps.drop (i+1)))
  let first := fun (p : Member → Bool) => (steps.zipIdx.find? fun (s,_) => has p s).map (·.2)
  let any := fun (_ : Member) => true
  let ordinary := fun (m : Member) => m.writes && !m.tls
  let tries :=
    if m.tls then
      if m.zero then [last (·.tls),first ordinary]
      else [last (fun x => x.tls && !x.zero),first (·.tls),first ordinary]
    else if m.writes then
      if m.zero then [last (fun x => ordinary x && x.zero),last ordinary]
      else [last (fun x => ordinary x && !x.zero),first ordinary,last (·.tls)]
    else if m.code then [last (·.code),last (!·.writes),first any]
    else [last (fun x => !x.writes && !x.code),last (!·.writes),first any]
  ((tries.findSome? id).getD steps.length)

private def Step.add (ms : List Member) : Step → Step
  | .output o ps => .output o (ps ++ [.members ms])
  | s => s

/-- Give every member to the first description that takes it. The members that none takes come second. -/
def shares (t : Table) (machine : Machine) (static : Bool) (all : Array Member) : List Step × List Member := Id.run do
  let find := fun (m : Member) => (match m.piece with
    | .atom _ => t.slots m.file m.name
    | .made _ => (((aliases machine static m.name).map (t.slots m.file)).find? fun s => !s.isEmpty).getD [] : List Slot)
  let mut waiting : List (Member × List Slot) := (all.map fun m => (m,find m)).toList
  let mut steps : Array Step := #[]
  -- The statements outside of the INSERT block that is open.
  let mut outer : Array Step := #[]
  let mut moves : List (String × Bool × List Step) := []
  for (s,i) in t.source.statements.zipIdx do
    match s with
    | .assign a => steps := steps.push (.assign a)
    | .check c m => steps := steps.push (.check c m)
    | .insert anchor before =>
      moves := (anchor,before,[]) :: moves
      outer := steps
      steps := #[]
    | .moved =>
      if let (anchor,before,_)::rest := moves then moves := (anchor,before,steps.toList) :: rest
      steps := outer
    | .output o =>
      let (mine,rest) := waiting.partition fun (_,slots) => slots.head?.any fun s => s.1 == i
      if o.discards || o.only.any fun w => mine.any fun (m,_) => m.writes != w then
        -- A constrained output leaves its inputs to later rules.
        waiting := waiting.map fun (m,slots) => (m,slots.dropWhile fun s => s.1 == i)
      else
        waiting := rest
        steps := steps.push <| .output o <| o.items.zipIdx.map fun
          | (.select sel,j) =>
            let ms := (mine.filter fun (_,slots) => slots.head?.any fun s => s.2 == j).map (·.1)
            .members (if sel.keys.isEmpty then ms else
              ms.mergeSort fun a b => Script.earlier a.sortable b.sortable sel.keys)
          | (item,_) => .item item
  let left := waiting.map (·.1)
  let mut out := steps.toList
  for (anchor,before,moved) in moves.reverse do
    let i := (out.findIdx fun | .output o _ => o.name == anchor | _ => false) + if before then 0 else 1
    out := out.take i ++ moved ++ out.drop i
  return (out,left)

/-- The statements of the script with all members. The result includes the members that no description takes, which go near something similar. -/
def distribute (t : Table) (machine : Machine) (static : Bool) (all : Array Member) : List Step × List Member := Id.run do
  let (steps,left) := shares t machine static all
  let mut out := steps
  for name in (left.map (·.name)).eraseDups do
    let ms := left.filter (·.name == name)
    let name := if name == "COMMON" then ".bss" else name
    match out.findIdx? fun | .output o _ => mergesInto o name | _ => false with
    | some i => out := out.modify i (·.add ms)
    | none => out := insertAt out (berth out ms.head!) (.output {name} [.members ms])
  return (out,left)

/-- What a run of the script depends on, besides the results of the last. -/
structure Context where
  steps : List Step
  banks : List Region.Memory
  page : Nat
  relro : Bool
  /-- Input symbols that expressions read: a constant, or a place in an atom. -/
  inputs : List (String × (Nat ⊕ (Nat × Nat)))
  tlsAlign : Nat
  machine : Machine := .x86
  deriving Inhabited

structure State where
  env : Env
  sections : Array OutputSection := #[]
  /-- The segment names of each section, and those that the next one
  inherits. An empty output passes its own on. -/
  segments : Array (List String) := #[]
  tags : List String := []
  /-- Where the data segment starts, and the end of its RELRO part. -/
  data : Nat := 0
  guarded : Nat := 0
  /-- The end of the last zero-filled TLS section. -/
  thread : Nat := 0
  /-- The first statement that fails with the values so far. -/
  problem : Option String := none

def State.fail (s : State) (message : String) : State :=
  {s with problem := s.problem <|> some message}

def mentions (names : List String) : Tree → Bool
  | .atom _ => false
  | .unary _ a => mentions names a
  | .infixOp _ a b => mentions names a || mentions names b
  | .branch a b c => mentions names a || mentions names b || mentions names c
  | .call fn a => names.contains fn || mentions names a
  | .pair fn a b => names.contains fn || mentions names a || mentions names b

/-- Express the segment functions of GNU ld by ordinary ones. RELRO ends at
a page boundary, so that the loader can protect all of it. The offset
argument, which would seal the first words of .got.plt, is not used. -/
private def simplify (c : Context) (e : Env) (next : Nat) : Tree → Tree
  | .atom s => .atom s
  | .unary op a => .unary op (simplify c e next a)
  | .infixOp op a b => .infixOp op (simplify c e next a) (simplify c e next b)
  | .branch x a b => .branch (simplify c e next x) (simplify c e next a) (simplify c e next b)
  | .pair fn a b =>
    match fn with
    | "SEGMENT_START" => simplify c e next b
    | "DATA_SEGMENT_ALIGN" =>
      let page := simplify c e next a
      .infixOp "+" (.call "ALIGN" page) (.infixOp "&" (.atom ".") (.infixOp "-" page (.atom "1")))
    | "DATA_SEGMENT_RELRO_END" =>
      let stop := simplify c e next b
      if c.relro then .pair "ALIGN" stop (.atom (toString c.page)) else stop
    | _ => .pair fn (simplify c e next a) (simplify c e next b)
  | .call fn a =>
    match fn, a with
    | "DATA_SEGMENT_END", _ => simplify c e next a
    | "ALIGNOF", .atom "NEXT_SECTION" => .atom (toString next)
    -- A section that is not in the output has no size.
    | "SIZEOF", .atom k | "ALIGNOF", .atom k =>
      if (e.findSection (Script.unquote k)).isSome then .call fn a else .atom "0"
    | _, _ => .call fn (simplify c e next a)

private def render (t : Tree) : String := " ".intercalate t.render

/-- The value of an expression, as an address and its section. -/
def value (c : Context) (e : Env) (next : Nat) (t : Tree) : Option (Nat × Option String) :=
  Script.resolve e (simplify c e next t)

def holds (c : Context) (e : Env) (next : Nat) (t : Tree) : Option Bool :=
  (Script.eval e (simplify c e next t)).map (·.n != 0)

def define (e : Env) (name : String) (v : Nat × Option String) : Env :=
  {e with symbols := (name,v)::Script.without name e.symbols}

/-- The section under construction. -/
structure Work where
  state : State
  start : Nat
  zero : Bool
  pattern : Array Nat := #[]
  pieces : Array (Nat × Nat) := #[]
  made : Array (String × Nat × Nat) := #[]
  data : Array (Nat × ByteArray) := #[]

def Work.dot (w : Work) := w.state.env.dot

def Work.advance (w : Work) (dot : Nat) : Work :=
  let gap := dot-w.dot
  let fill := if w.zero || w.pattern.isEmpty || gap == 0 then #[] else
    #[(w.dot-w.start,⟨(Array.range gap).map fun i => (Script.Fill.byte w.pattern i).toUInt8⟩)]
  {w with state := {w.state with env := {w.state.env with dot}}, data := w.data ++ fill}

def Work.member (subalign : Option Nat) (w : Work) (m : Member) : Work :=
  let align := subalign.getD m.align
  let w := w.advance (AArch64.steer m.fragile align (alignUp w.dot align))
  let at_ := w.dot-w.start
  let w := {w with state := {w.state with env := {w.state.env with dot := w.dot+m.size}}}
  match m.piece with
  | .atom i => {w with pieces := w.pieces.push (i,at_)}
  | .made name => {w with made := w.made.push (name,at_,m.size)}

def Work.item (c : Context) (next : Nat) (w : Work) (i : Item) : Work :=
  let fail := fun (message : String) => {w with state := w.state.fail message}
  let e := w.state.env
  match i with
  | .assign a =>
    if a.provide && (e.symbols.lookup a.name).isSome then w else
    match value c e next a.value with
    | none => fail s!"cannot evaluate {a.name} = {render a.value}"
    | some v =>
      if a.name != "." then {w with state := {w.state with env := define e a.name v}}
      else if v.1 < w.dot then fail s!"section {e.body.getD ""} moves the location counter backwards"
      else w.advance v.1
  | .check t message =>
    match holds c e next t with
    | none => fail s!"cannot evaluate ASSERT {render t}"
    | some ok => if ok then w else fail message
  | .fill t =>
    match Script.Fill.pattern e t with
    | none => fail s!"invalid fill {render t}"
    | some pattern => {w with pattern}
  | .bytes n t =>
    match value c e.forData next t with
    | none => fail s!"cannot evaluate {render t}"
    | some v =>
      let w := {w with data := w.data.push (w.dot-w.start,c.machine.store n v.1)}
      {w with state := {w.state with env := {w.state.env with dot := w.dot+n}}}
  | .select _ => w

def Work.part (c : Context) (next : Nat) (subalign : Option Nat) (w : Work) : Part → Work
  | .item i => w.item c next i
  | .members ms => ms.foldl (Work.member subalign) w

/-- The attributes of an output with these members. One without contents
only reserves memory. -/
private def shape (o : Output) (ps : List Part) (ms : List Member) : Nat × Bool :=
  let bytes := ps.any fun | .item (.bytes ..) => true | _ => false
  (if ms.isEmpty then 3 else ms.foldl (fun f m => f ||| m.flags) 0,o.storage == .reserved || (ms.all (·.zero) && !bytes))

private def kindOf (w : Nat) (table : Option Nat) (o : Output) (zero : Bool) (ms : List Member) : Nat × Nat :=
  if zero then (8,0) else
  match o.name with
  | ".init_array" => (14,w)
  | ".fini_array" => (15,w)
  | ".preinit_array" => (16,w)
  | _ => match ms with
    | [m] => (if m.kind == 0x70000001 && table.isNone then 1 else m.kind,m.stride)
    | _ => (if !ms.isEmpty && ms.all (table == some ·.kind) then 0x70000001 else if !ms.isEmpty && ms.all (·.kind == 7) then 7 else 1,0)

/-- Where an output section goes: its alignment, address and load address. -/
structure Berth where
  align : Nat
  addr : Nat
  target : Script.Load.Target

/-- Add a finished output section and advance the location counter. `before`
is the state of the script in front of the section, and `e` the one that
placed it. -/
def finish (m : Machine) (before e : Env) (cmd : Script.Command) (o : Output) (ms : List Member) (at_ : Berth) (w : Work) : State :=
  let s := w.state
  let size := w.dot-at_.addr
  let sec : Script.Section := ⟨at_.addr,at_.target.lma,size,at_.align⟩
  if size == 0 && ms.isEmpty then
    -- Keep the labels of an empty output, which has no other effect.
    let sections := if (e.sections.lookup o.name).isSome then e.sections else (o.name,sec)::e.sections
    {s with env := {before with symbols := s.env.symbols, sections}}
  else
  let tls := cmd.flags &&& 0x400 != 0
  let (kind,stride) := kindOf m.word m.unwindTable o w.zero ms
  let region := if cmd.flags &&& 1 != 0 then Region.data else if cmd.flags &&& 4 != 0 then .code else .constant
  let row : OutputSection := {
    name := o.name, kind, flags := cmd.flags, align := at_.align, stride, region, pieces := w.pieces, made := w.made
    data := w.data, size, addr := at_.addr, load := at_.target.lma}
  let env := {s.env with body := none, sections := (o.name,sec)::e.sections}
  let s := {s with sections := s.sections.push row, segments := s.segments.push s.tags, env
                   thread := if tls then at_.addr+size else s.thread}
  -- Zero-filled TLS data takes no memory, but its alignment counts, as in GNU ld.
  if tls && w.zero then {s with env := {env with dot := if size == 0 then before.dot else at_.addr, banks := e.banks, loads := e.loads}} else
  let charged := do
    let banks ← Script.Load.charge at_.target size w.zero (← Script.spend e cmd at_.addr (at_.addr+size))
    return (banks,← Script.Load.store e.loads at_.target size w.zero e.later.isNone)
  match charged with
  | none =>
    let bank := ((Script.selection e cmd).join.map fun m => s!" in region {m.name}").getD ""
    s.fail s!"section {o.name} at {at_.addr} with size {size} does not fit{bank}, or overlaps the load address of another"
  | some (banks,loads) => {s with env := {env with banks, loads}}

def place (c : Context) (next : Nat) (s : State) (o : Output) (ps : List Part) : State :=
  let s := {s with tags := if o.segments.isEmpty then s.tags else o.segments.filter (· != "NONE")}
  let ms := ps.flatMap fun | .members ms => ms | _ => []
  let (flags,zero) := shape o ps ms
  let tls := flags &&& 0x400 != 0
  -- Zero-filled TLS data takes no memory, but the next such section follows it.
  let e := if tls && zero then {s.env with dot := max s.env.dot s.thread} else s.env
  let simple := fun (t : Option Tree) => t.map (simplify c e next)
  let cmd : Script.Command := {
    name := o.name, address := simple o.address, flags, nobits := zero, bank := o.bank, load := simple o.load
    loadBank := o.loadBank, minimum := simple o.align, subalign := simple o.subalign, banks := c.banks}
  let sub := cmd.override
  let berth : Option Berth := do
    let k ← Script.exponent e cmd
    let align := ms.foldl (fun n (m : Member) => max n (sub.getD m.align)) (2^k)
    let align := if tls && s.thread == 0 then max align c.tlsAlign else align
    let pos := alignUp (← Script.position e cmd align k) align
    -- A section below the previous one does not continue its load address.
    let target ← (Script.Load.start e cmd pos align e.later.isNone).orElse fun _ =>
      if o.load.isNone && o.loadBank.isNone then some ⟨"",pos,none,none⟩ else none
    return ⟨align,pos,target⟩
  match berth with
  | none => s.fail s!"cannot place section {o.name}"
  | some at_ =>
    let sec : Script.Section := ⟨at_.addr,at_.target.lma,0,at_.align⟩
    let inner := {e with dot := at_.addr, body := some o.name, sections := (o.name,sec)::e.sections}
    finish c.machine s.env e cmd o ms at_ (ps.foldl (Work.part c next sub) {state := {s with env := inner}, start := at_.addr, zero})

/-- Run one statement. `next` is the alignment of the next section. -/
def Step.run (c : Context) (next : Nat) (s : State) : Step → State
  | .assign a =>
    -- Only the first offer of a name counts.
    if a.provide && (s.env.symbols.lookup a.name).isSome then s else
    match value c s.env next a.value with
    | none => s.fail s!"cannot evaluate {a.name} = {render a.value}"
    | some v =>
      if a.name != "." then {s with env := define s.env a.name v} else
      let s := {s with env := {s.env with dot := v.1}}
      let s := if mentions ["DATA_SEGMENT_ALIGN"] a.value then {s with data := v.1} else s
      if mentions ["DATA_SEGMENT_RELRO_END"] a.value then {s with guarded := v.1} else s
  | .check t message =>
    match holds c s.env next t with
    | none => s.fail s!"cannot evaluate ASSERT {render t}"
    | some ok => if ok then s else s.fail message
  | .output o ps => if o.storage == .unloaded && ps.all (fun | .members ms => ms.isEmpty | _ => true) then s else place c next s o ps

def following : List Step → Nat
  | [] => 1
  | s::rest => if s.members.isEmpty then following rest else s.members.foldl (fun n m => max n m.align) 1

def execute (c : Context) : State → List Step → State
  | s, [] => s
  | s, x::rest => execute c (x.run c (following rest) s) rest

/-- One run from the start. -/
def Context.run (c : Context) (later : Option Later) (headers : Nat) : State :=
  execute c {env := {Script.initial false c.banks with
    page := c.page, headers, later, declared := c.inputs.map (·.1)}} c.steps

/-- What the next run can read. -/
def Context.results (c : Context) (s : State) : Later :=
  let atoms : HashMap Nat Nat := s.sections.foldl (init := {}) fun m o =>
    o.pieces.foldl (init := m) fun m (a,off) => m.insert a (o.addr+off)
  {sections := s.env.sections
   symbols := s.env.symbols ++ c.inputs.map fun (name,v) => match v with
    | .inl n => (name,n,none)
    | .inr (a,off) => (name,(atoms.getD a 0+off)%c.machine.space,none)}

/-- The final run, which reads its own results. -/
structure Final where
  context : Context
  later : Later
  headers : Nat

/-- The name, address, size and contents of a section. -/
structure Outline where
  name : String
  addr : Nat
  size : Nat
  pieces : Array (Nat × Nat)
  made : Array (String × Nat × Nat)
  data : Array (Nat × ByteArray)
  deriving DecidableEq

def outline (s : OutputSection) : Outline := ⟨s.name,s.addr,s.size,s.pieces,s.made,s.data⟩

/-- The layout is what the script asks for: every statement succeeds, and
the values that it reads early are the values that it ends up with. -/
def Final.Holds (f : Final) (l : Layout) : Prop :=
  let s := f.context.run (some f.later) f.headers
  s.problem = none ∧ f.context.results s = f.later ∧
    s.sections.toList.map outline = l.sections.toList.map outline ∧
      (∀ x ∈ s.env.symbols, l.defined[x.1]? = some x.2.1) ∧ f.context.machine.headers l.segments.size ≤ f.headers

instance (f : Final) (l : Layout) : Decidable (f.Holds l) := by
  unfold Final.Holds
  dsimp only
  infer_instance

end SystemLink.Scripted
