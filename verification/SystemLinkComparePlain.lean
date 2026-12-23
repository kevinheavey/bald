import SystemLinkAudit

/-! Compare a static program of another linker with the plan, on any machine. Only
programs without thread-local storage, unwind records in `.eh_frame` and tables of
addresses are supported. The placement is then all that the linker chooses, apart from the
unwind table of ARM. So put our own plan at the addresses of the file, and let the audit
of our own output judge it. Symbols and references only suggest where each section is:
the audit checks every byte and field there. -/
namespace SystemLink.Plain
open Std Relr Relr.Elf

/-- A symbol of the other file. -/
structure Row where
  name : String
  value : Nat
  size : Nat
  kind : Nat
  binding : Nat
  deriving DecidableEq, Repr

/-- Names of the input that a linker keeps. Sections, files and the marks between code
and data do not count, nor do labels that assemblers make. -/
def named (name : String) (kind : Nat) : Bool :=
  name != "" && kind != 3 && kind != 4 && !name.startsWith "$" && !name.startsWith ".L"

/-- What the unwinder does for code from an address on. -/
inductive Unwinding where
  | stop
  | inline (word : Nat)
  /-- By a record in `.ARM.extab`. -/
  | table (address : Nat)
  deriving DecidableEq, Repr

/-- An unwinder takes the last entry at or before an address, and stops if there is
none. So an entry that says the same as the one before it changes nothing, nor does one at
or after the end of the code. -/
def essential (stop : Nat) (rows : List (Nat × Unwinding)) : List (Nat × Unwinding) :=
  go .stop ((rows.filter (·.1 < stop)).mergeSort fun a b => decide (a.1 ≤ b.1))
where
  go (last : Unwinding) : List (Nat × Unwinding) → List (Nat × Unwinding)
    | [] => []
    | r::rs => if r.2 == last then go last rs else r :: go r.2 rs

/-- The unwinding for one address. -/
def unwinding (rows : List (Nat × Unwinding)) (a : Nat) : Unwinding :=
  rows.foldl (fun u r => if r.1 ≤ a then r.2 else u) .stop

private def distance31 (m : Machine) (at_ raw : Nat) : Nat :=
  (at_+raw%2^31+if raw%2^31 < 2^30 then 0 else m.space-2^31) % m.space

/-- The table of the file. -/
def theirs (v : View) (b : ByteArray) : List (Nat × Unwinding) :=
  (v.segments.filter fun s => v.machine == .arm && s.kind == 0x70000001).flatMap fun s =>
    (List.range (s.filesz/8)).map fun i =>
      let word := fun off => v.machine.read b (s.offset+8*i+off) 4
      let second := word 4
      (distance31 v.machine (s.vaddr+8*i) (word 0),
        if second == 1 then .stop else if second ≥ 2^31 then .inline second
          else .table (distance31 v.machine (s.vaddr+8*i+4) second))

private def index (x : Image) (a : Atom) : Bool := x.machine.unwindTable == some a.data.kind

/-- The same table by the input sections `atoms`, at the addresses of `x`. -/
def ours (x : Image) (atoms : Array Atom) : List (Nat × Unwinding) :=
  (atoms.toList.filter (index x)).flatMap fun a => (List.range (a.data.size/8)).map fun i =>
    let target := fun off => (a.data.relocs.find? fun r => r.offset == 8*i+off && r.code != 0).map fun r =>
      (((x.symbol (x.plan.link.key a.file r.symbol) : Int)+r.addend) % x.machine.space).toNat
    let second := x.machine.read a.data.data (8*i+4) 4
    ((target 0).getD 0,match target 4 with
      | some t => .table t
      | none => if second == 1 then .stop else .inline second)

/-- Where the code ends. -/
def codeEnd (x : Image) : Nat :=
  x.layout.sections.foldl (fun n s => if s.region == .code then max n (s.addr+s.size) else n) 0

/-- The addresses that the file could give a name of the layout. -/
def bounded (x : Image) (name : String) (a : Nat) : Bool :=
  let after := fun (p : OutputSection → Bool) => x.layout.sections.all fun s => !p s || s.addr+s.size ≤ a
  let before := fun (p : OutputSection → Bool) => x.layout.sections.all fun s => !p s || a ≤ s.addr
  match name with
  | "_etext" | "etext" | "__etext" => after (·.region == .code) && before (·.region == .data)
  | "_edata" | "edata" | "__bss_start" => after (!·.zero) && before (·.zero)
  | "_end" | "end" => after (fun _ => true) && x.layout.sections.any fun s => a ≤ s.addr+s.size+4096
  | _ => false

/-- Every named place of `x` has a symbol, and there are no others. -/
def labelled (x : Image) (rows : List Row) : Bool := Id.run do
  let mut found : HashMap String (List Row) := {}
  for r in rows do found := found.insert r.name (r :: found.getD r.name [])
  let mut expected : HashMap String (List Row) := {}
  let source := x.plan.link.source
  for f in [:source.files.size] do
    for i in [:source.files[f]!.symbols.size] do
      let s := source.files[f]!.symbols[i]!
      if !named s.name s.kind || s.location == .undefined then continue
      let k := x.plan.link.key f i
      -- Only the definition that the link has chosen.
      let place := match x.plan.place k with
        | .inside g n _ => if s.binding != 0 && g != f then none else (x.layout.located[(g,n)]?).map fun _ => x.defined k
        | .absolute v => some v
        | _ => none
      let some value := place | continue
      let name := (splitVersion s.name).1
      let row : Row := ⟨name,value,s.size,s.kind,s.binding⟩
      expected := expected.insert name (row :: expected.getD name [])
      -- A hidden name can become a local one.
      if !(found.getD name []).any fun r => r.value == value && r.size == s.size && r.kind == s.kind &&
          (r.binding == s.binding || s.visibility % 4 != 0 && r.binding == 0) then return false
  return rows.all fun r =>
    (expected.getD r.name []).any (fun e => e.value == r.value && e.size == r.size && e.kind == r.kind) ||
      -- Names that linkers define, if no input does.
      !expected.contains r.name && r.kind == 0 && r.size == 0 &&
        (r.name.startsWith "_" || layoutNames.contains r.name)

/-- The stack is executable if and only if ours is. If an object has no note about it, GNU ld
can also make it executable, or leave out the header. -/
def stack (x : Image) (v : View) : Bool :=
  let files := x.plan.link.source.files.toList.filter (!·.path.startsWith "<")
  let silent := files.any fun f => !f.sections.any (·.name == ".note.GNU-stack")
  x.layout.segments.all fun s => s.kind != 0x6474e551 || match v.access.find? (·.1.kind == s.kind) with
    | some (_,f,_) => f &&& 1 == s.flags &&& 1 || f &&& 1 == 1 && !x.plan.options.lazy && silent
    | none => silent

/-- Loaded memory does not wrap around, and is not both writable and executable. A static
program has no other headers than these, which can be empty. The one of the unwind table
covers its section. -/
def sane (x : Image) (v : View) : Bool :=
  v.access.all fun (s,f,_) => [0,1,4,6,0x6474e551,0x6474e553,0x70000001].contains s.kind && (s.kind != 1 || s.vaddr+s.memsz ≤ v.machine.space && f &&& 3 != 3) &&
    (s.kind != 0x70000001 || x.layout.sections.any fun t => t.kind == s.kind && t.addr == s.vaddr && t.size == s.memsz && t.size == s.filesz)

/-- Contents that the other file has to hold. The unwind table is compared by its
meaning, and an empty section can be left out. -/
def wanted (x : Image) (placed : HashMap Nat Nat) (i : Nat) : Bool :=
  let a := x.plan.atoms[i]!
  !index x a && (a.data.size != 0 || placed.contains i)

structure Agreement (x : Image) (b : ByteArray) where
  /-- The plan at the addresses of the file. -/
  image : Image
  placed : HashMap Nat Nat
  same : image.plan = {x.plan with atoms := ((Array.range x.plan.atoms.size).filter (wanted x placed)).map (x.plan.atoms[·]!)}
  view : View
  seen : View.read b image.machine image.startup = .ok view
  facts : Facts image b view
  unwinds : essential (codeEnd image) (ours image x.plan.atoms) = essential (codeEnd image) (theirs view b)
  rows : List Row
  labels : labelled image rows = true
  stack : stack x view = true
  sane : sane image view = true

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

/-- Where the references in an atom at `base` lead. -/
private def targets (x : Image) (v : View) (b : ByteArray) (at_ : HashMap (Nat × Nat) Nat) (a : Atom) (base : Nat) :
    List (Nat × Nat) :=
  a.data.relocs.toList.filterMap fun r => do
    let rule ← x.machine.rule r.code
    guard (rule.value == .branch || [.address,.relative].contains rule.value && rule.parts == [⟨0,8*x.machine.word,0,0⟩])
    let p ← v.offset b (base+r.offset) rule.width
    let held := x.machine.implicit r.code rule (x.machine.read b p rule.width)
    let .inside f n off := x.plan.place (x.plan.link.key a.file r.symbol) | none
    let i ← at_[(f,n)]?
    let s := held-r.addend+if rule.value == .address then 0 else ((base+r.base.getD r.offset : Nat) : Int)
    let clean := fun (n : Int) => if x.machine == .arm then n/2*2 else n
    return (i,((clean s-clean off) % x.machine.space).toNat)

/-- Where the unwind table of the file leads for a function with a record, as the section of
the record and its address. -/
private def recorded (x : Image) (table : List (Nat × Unwinding)) (at_ : HashMap (Nat × Nat) Nat) (placed : HashMap Nat Nat) :
    Option (Nat × Nat) :=
  let find := fun (a : Atom) (off : Nat) => do
    let r ← a.data.relocs.find? fun r => r.offset == off && r.code != 0
    let .inside f n s := x.plan.place (x.plan.link.key a.file r.symbol) | none
    return (← at_[(f,n)]?,(s : Int)+r.addend)
  (x.plan.atoms.toList.filter (index x)).findSome? fun a => (List.range (a.data.size/8)).findSome? fun i => do
    let (code,s) ← find a (8*i)
    let (record,t) ← find a (8*i+4)
    guard (!placed.contains record)
    let .table to := unwinding table (((← placed[code]?)+s) % x.machine.space).toNat | none
    return (record,((to-t) % x.machine.space).toNat)

/-- Suggest an address for each atom, by its symbols, then by references to it, then by
the unwind table or the section in front of it. -/
private def suggest (x : Image) (v : View) (b : ByteArray) (rows : List Row) : HashMap Nat Nat := Id.run do
  let atoms := x.plan.atoms
  let source := x.plan.link.source
  let at_ : HashMap (Nat × Nat) Nat := atoms.zipIdx.foldl (fun m (a,i) => m.insert (a.file,a.data.index) i) {}
  let mut found : HashMap String (List Row) := {}
  for r in rows do found := found.insert r.name (r :: found.getD r.name [])
  let mut placed : HashMap Nat Nat := {}
  for f in [:source.files.size] do
    for s in source.files[f]!.symbols, i in [:source.files[f]!.symbols.size] do
      if !named s.name s.kind then continue
      let .inside g n off := x.plan.place (x.plan.link.key f i) | continue
      let some a := at_[(g,n)]? | continue
      let [r] := (found.getD (splitVersion s.name).1 []).filter fun r => (r.binding == 0) == (s.binding == 0) | continue
      if !placed.contains a then placed := placed.insert a ((r.value+x.machine.space-off) % x.machine.space)
  for _ in [:atoms.size+1] do
    let mut work := placed.toList
    let mut fuel := atoms.size
    while !work.isEmpty && fuel != 0 do
      fuel := fuel-1
      let mut next := []
      for (i,base) in work do
        for (j,to) in targets x v b at_ atoms[i]! base do
          if !placed.contains j then
            placed := placed.insert j to
            next := (j,to) :: next
      work := next
    if let some (j,a) := recorded x (theirs v b) at_ placed then
      placed := placed.insert j a
      continue
    -- One more section, beside the one that comes before it in our own link.
    let missing := x.layout.sections.toList.findSome? fun s =>
      (s.pieces.toList.zip (s.pieces.toList.drop 1)).findSome? fun ((i,_),(j,_)) =>
        if placed.contains j || index x atoms[j]! then none else
          (placed[i]?).map fun a => (j,alignUp (a+atoms[i]!.data.size) atoms[j]!.data.align)
    match missing with
    | some (j,a) => placed := placed.insert j a
    | none => break
  return placed

private def sectionsOf (x : Image) (b : ByteArray) (atoms : Array Atom) (bases : Array Nat) : Result (Array OutputSection) := do
  let f := x.machine.format
  let u := x.machine.read b
  let start := f.sections b
  let names := (f.readSection b 0 (start+f.section_*f.sectionNames b)).start
  let mut out := #[]
  let mut left := Array.range atoms.size
  for i in [1:f.sectionCount b] do
    let p := start+f.section_*i
    let s := f.readSection b i p
    if s.flags &&& 2 == 0 || s.size == 0 then continue
    let name := String.ofList ((View.text b (names+u p 4)).map Char.ofNat)
    let addr := f.address b (p+8+f.word)
    let inside := fun (j : Nat) => addr ≤ bases[j]! && bases[j]!+atoms[j]!.data.size ≤ addr+s.size && (s.kind != 8 || atoms[j]!.data.zero)
    let mine := left.filter inside
    left := left.filter (!inside ·)
    if mine.isEmpty then
      require (s.kind == 7 || x.machine.unwindTable == some s.kind) s!"section {name} has nothing from the inputs"
    out := out.push {name, kind := s.kind, flags := s.flags, addr, load := addr, offset := s.start, size := s.size
                     region := if s.flags &&& 4 != 0 then .code else if s.flags &&& 1 != 0 then .data else .constant
                     pieces := mine.map fun j => (j,bases[j]!-addr)
                     made := if mine.isEmpty then #[(name,0,s.size)] else #[]}
  if let some j := left[0]? then
    if atoms[j]!.data.size != 0 then throw s!"no section has {x.plan.link.source.files[atoms[j]!.file]!.path}:({atoms[j]!.data.name})"
  return out

def run (x : Image) (b : ByteArray) : Result (Agreement x b) := do
  let p := x.plan
  let m := x.machine
  let whole := fun (test : Bool) what => require test s!"unsupported {what}"
  whole (p.options.static && p.options.kind == .exec && x.script.isNone) "kind of output for this machine"
  whole (p.slots.isEmpty && p.calls.isEmpty && p.resolvers.isEmpty && p.copies.isEmpty && p.actions.isEmpty) "table of addresses"
  for a in p.atoms do
    let where_ := s!"{p.link.source.files[a.file]!.path}:({a.data.name})"
    whole (!a.data.tls) s!"thread-local storage in {where_}"
    whole (!Frames.named a.data) s!"unwind records in {where_}"
  let info ← m.format.readInfo 2 m.code b
  let rows := info.symbols.toList.filterMap fun s =>
    let name := String.ofList (s.name.map Char.ofNat)
    if s.sect == 0 || !named name s.kind then none else some (⟨name,s.value,s.size,s.kind,s.binding⟩ : Row)
  let v ← View.read b m (some (0,0))
  let placed := suggest x v b rows
  let keep := (Array.range p.atoms.size).filter (wanted x placed)
  for i in keep do
    let a := p.atoms[i]!
    require (placed.contains i || outputName a.data.name != ".ARM.extab") "the unwind table does not lead to a record"
    whole (placed.contains i) s!"section without a symbol or reference: {p.link.source.files[a.file]!.path}:({a.data.name})"
  let atoms := keep.map (p.atoms[·]!)
  let sections ← sectionsOf x b atoms (keep.map fun i => placed.getD i 0)
  let first := (v.segments.filter (·.kind == 1)).map fun s => s.vaddr-s.offset
  let plan := {p with atoms}
  let layout := Layout.make plan (first.foldl min (first.headD 0)) 0 sections #[] 1
  let image : Image := {x with plan, layout}
  let mut defined := layout.defined
  for k in [:p.link.source.globals.size] do
    let .layout _ := p.place k | continue
    let name := p.label k
    if let some r := rows.find? fun r => r.name == name && r.binding != 0 then
      require (bounded image name r.value) s!"unsupported address of `{name}'"
      defined := defined.insert name r.value
  let image : Image := {x with plan, layout := {layout with defined}}
  let ⟨sound⟩ ← (image.audit b).mapError fun e =>
    ((e.dropPrefix? "internal error: the output").map fun s => s!"the file{s}").getD ((e.dropPrefix "internal error: ").toString)
  match seen : View.read b image.machine image.startup with
  | .error e => throw e
  | .ok view =>
    let unwinds ← need _ "different unwind information"
    let labels ← need _ "different symbols"
    let stack ← need _ "different access to the stack"
    let sane ← need _ "invalid load segments"
    return {image, placed, same := rfl, view, seen, unwinds := unwinds.down, rows, labels := labels.down
            stack := stack.down, sane := sane.down
            facts := by
              obtain ⟨w,h,facts⟩ := sound
              rw [seen] at h
              cases h
              exact facts}

end SystemLink.Plain
