import LinkStaticObject

/-! GNU indirect functions in a fixed executable. A resolver runs at
startup, so no use of the function can bind to an address at link time.
Give each winning definition a stub that jumps through one slot, and make
the stub the function's address. Calls, stored pointers and GOT entries
then all agree, as in GNU ld's non-PIC canonical PLT.

The C library applies the IRELATIVE records between __rela_iplt_start and
__rela_iplt_end. Each names a slot and a resolver. Lower the selected
files to objects without STT_GNU_IFUNC definitions. The stubs, slots and
records become one more regular input. -/
namespace LinkReference.StaticIfunc
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects
open LinkPlan (Resolve)
open StaticEdit (Edit Row readRow)

def kind := 10
def irelative := 37

def defines (s : Symbol) := s.kind == kind && s.sect != 0

def reserved := LinkReserved.ascii "__ifunc_resolver."
def tag (stem : List Nat) (idx i : Nat) := stem ++ LinkReserved.ascii s!"{idx}.{i}"
def resolver := tag reserved
def privateName := tag (LinkReserved.ascii "__ifunc_local.")

/-- `name` is the function's address, `target` its resolver. -/
structure Stub where
  name : List Nat
  target : List Nat
  other : Nat
  deriving DecidableEq

structure Lowered where
  edit : Edit := {}
  stubs : List Stub := []

def rowsNaming (b : ByteArray) (f : FileInfo) (i : Nat) : List Row :=
  f.sections.toList.flatMap fun t => if t.kind != 4 then [] else
    ((List.range (t.size/24)).map fun k => readRow b (t.start+24*k)).filter fun r => r.symbol == i

/-- A losing or discarded external definition becomes a reference to the
winner. A winner's reference reaches the stub. The resolver keeps its
place under a private name, since another object now needs its address. -/
def lowerFile (find : Resolve) (idx : Nat) (b : ByteArray) (f : FileInfo) : ResultOf Lowered := do
  let mut e : Edit := {}
  let mut stubs := []
  for (s,n) in f.symbols.toList.zipIdx do
    if !defines s then continue
    need (n > 0 && s.binding ≤ 2 && s.other ≤ 3 && f.sections[s.sect]?.any fun sec =>
      sec.kind == 1 && sec.flags &&& 7 == 6 && s.value < sec.size && s.value+s.size ≤ sec.size)
      "invalid GNU IFUNC resolver"
    let d := fromSymbol idx n s
    let live := find d.key == some d
    let hidden : Symbol := ⟨resolver idx n,s.sect,0x12,2,s.value,s.size⟩
    if s.binding != 0 then
      e := {e with symbols := e.symbols ++ [(n,⟨s.name,0,0x10,s.other,0,0⟩)]}
      if live then
        e := {e with added := e.added ++ [hidden]}
        stubs := stubs ++ [⟨s.name,hidden.name,0⟩]
    else
      -- A local row must stay defined. Move its uses to the stub's name.
      e := {e with symbols := e.symbols ++ [(n,{s with info := 2})]}
      if live then
        let use := f.symbols.size + e.added.length + 1
        e := {e with
          added := e.added ++ [hidden,⟨privateName idx n,0,0x10,2,0,0⟩]
          rows := e.rows ++ (rowsNaming b f n).map fun r => {r with symbol := use}}
        stubs := stubs ++ [⟨privateName idx n,hidden.name,2⟩]
  return ⟨e,stubs⟩

/-- endbr64; jmp *slot(%rip); a six-byte nop. -/
def code : List Nat := [0xf3,0x0f,0x1e,0xfa,0xff,0x25,0,0,0,0,0x66,0x0f,0x1f,0x44,0,0]

def record : List Nat := Relr.octets 8 0 ++ Relr.octets 8 irelative ++ Relr.octets 8 0

def plt := ".iplt"
def slots := ".igot.plt"
def table := ".rela.iplt"
def startName := LinkReserved.ascii "__rela_iplt_start"
def endName := LinkReserved.ascii "__rela_iplt_end"

/-- The array bounds are weak, as an input can supply its own. -/
def generated (props : LinkProperty.Rows) (xs : List Stub) : ResultOf ByteArray :=
  let n := xs.length
  let payload : List StaticObject.Payload := [
    { name := plt, flags := 6, alignment := 16, data := xs.flatMap fun _ => code,
      relocs := (List.range n).map fun k => ⟨16*k+6,2,2,(8*k : Int)-4⟩ },
    { name := slots, flags := 3, alignment := 8, data := List.replicate (8*n) 0 },
    { name := table, flags := 2, alignment := 8, data := xs.flatMap fun _ => record,
      relocs := (List.range n).flatMap fun k => [⟨24*k,1,2,8*k⟩,⟨24*k+16,1,6+n+k,0⟩] }]
  StaticObject.encode props payload <|
    [⟨startName,3,0x20,2,0,0⟩,⟨endName,3,0x20,2,24*n,0⟩] ++
    (xs.zipIdx.map fun (x,k) => ⟨x.name,1,0x12,x.other,16*k,16⟩) ++
    (xs.map fun x => ⟨x.target,0,0x10,2,0,0⟩)

def needed (f : FileInfo) := f.symbols.any defines

/-- `i` holds the declarations of the same files, in order. -/
def lower (i : Input) (find : Resolve) (files : List (ByteArray × FileInfo)) : ResultOf (List ByteArray × List Stub) := do
  let rows ← files.zipIdx.mapM fun ((b,f),idx) => do
    if !needed f then return (b,[])
    let x ← lowerFile find idx b f
    return (← StaticEdit.apply b f x.edit,x.stubs)
  let stubs := rows.flatMap Prod.snd
  need (stubs.isEmpty || !files.any fun (_,f) => f.symbols.any fun s =>
    reserved.isPrefixOf s.name || (LinkReserved.ascii "__ifunc_local.").isPrefixOf s.name)
    "input uses a private IFUNC name"
  if !stubs.isEmpty then
    return (rows.map Prod.fst ++ [← generated (LinkProperty.merged i) stubs],stubs)
  return (rows.map Prod.fst,[])

end LinkReference.StaticIfunc
