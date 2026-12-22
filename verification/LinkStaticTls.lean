import LinkStaticRelocations
import LinkStaticEdit

/-! glibc names optional locale data through undefined weak TLS symbols.
Such a name has no block to address, so its field keeps the addend alone,
as LLD does. glibc never uses the value: a separate symbol tells it
whether the locale category was linked. -/
namespace LinkReference.StaticTls
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects
open StaticEdit (Edit Row readRow)

def weakTls (s : Symbol) := s.sect == 0 && s.binding == 2 && s.kind == 6

def rowsOf (b : ByteArray) (t : Section) : List Row :=
  (List.range (t.size/24)).map fun k => readRow b (t.start+24*k)

/-- A local-exec field becomes its addend, and its row becomes NONE.
The rows of other names stay as they are. -/
def lowerRow (lost : Symbol → Bool) (b : ByteArray) (f : FileInfo) (s : Section) (r : Row) :
    ResultOf (List Row × List (Nat × Nat)) := do
  let some sym := f.symbols[r.symbol]? | throw "bad symbol index"
  if !lost sym || r.code == 0 then return ([],[])
  let some n := (if r.code == 23 then some 4 else if r.code == 18 then some 8 else none)
    | throw "unsupported access to an undefined weak TLS symbol"
  need (r.offset+n ≤ s.size && s.start+s.size ≤ b.size) "out-of-section TLS relocation"
  return ([{r with code := 0, symbol := 0, addend := 0}],
    (Relr.octets n (r.addend % 256^n)).zipIdx.map fun (v,k) => (s.start+r.offset+k,v))

def lowerFile (lost : Symbol → Bool) (b : ByteArray) (f : FileInfo) : ResultOf Edit := do
  let mut e : Edit := {}
  for t in f.sections do
    if t.kind != 4 then continue
    let some s := f.sections[t.info]? | throw "missing relocation target"
    if s.flags &&& 2 == 0 then continue
    let out ← (rowsOf b t).mapM (lowerRow lost b f s)
    e := {e with rows := e.rows ++ out.flatMap Prod.fst, bytes := e.bytes ++ out.flatMap Prod.snd}
  -- The name keeps its value of zero without a claim about its storage.
  let weak := f.symbols.toList.zipIdx.filterMap fun (s,n) =>
    if lost s then some (n,{s with info := 0x20}) else none
  return {e with symbols := weak}

/-- Some weak TLS name has no definition among the selected files. -/
def needed (files : List FileInfo) : Bool :=
  let names := files.flatMap fun f => (f.symbols.toList.filter weakTls).map (·.name)
  !names.isEmpty &&
    let known := Std.HashSet.ofList (files.flatMap fun f =>
      (f.symbols.toList.filter fun s => s.sect != 0 && s.binding != 0).map (·.name))
    names.any fun n => !known.contains n

def lower (find : LinkPlan.Resolve) (files : List (ByteArray × FileInfo)) : ResultOf (List ByteArray) :=
  files.mapM fun (b,f) => do
    let lost := fun s : Symbol => weakTls s && (find (key s.name)).isNone
    if !f.symbols.any lost then return b
    StaticEdit.apply b f (← lowerFile lost b f)

end LinkReference.StaticTls
