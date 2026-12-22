import LinkReferenceDynamicCapture
import LinkReferenceDynamicProgram

/-! Trace a dynamic use to a specific live relocation table, byte offset
and symbol in the captured input. Replay the input decoder on that
individual row with the original section and its packed position. -/
namespace LinkReference.Dynamic.Publication.Capture
open Relr.Dynamic Relr.Elf
open LinkReference.Dynamic.Publication.Program (Use)

deriving instance DecidableEq for LocalPointer
deriving instance DecidableEq for FixedAccess
deriving instance DecidableEq for Program.Use

variable {r : Invocation.Request} {prior : Invocation.Files} (p : Plan r prior)

def collected (input : GcOrdinary.Input) (ns : List Pie.Demand) :=
  if p.command.base.job.opts.sweep then GcOrdinary.retained input ns else input.files

def startup (fs : List Batch.ObjectFile) : Batch.Startup :=
  if p.command.base.job.opts.sweep then
    let live := fs.map GcData.names
    {live := some live.flatten.eraseDups, liveByFile := some live}
  else {}

def sections (fs : List Batch.ObjectFile) :=
  let parts := LinkObjects.prioritize (fs.flatMap Batch.ObjectFile.parts)
  (Batch.packAll fs parts 0).bind fun (gs,_) => Batch.Common.install fs gs

def declarations (fs : List Batch.ObjectFile) (gs : List Batch.Group) (commons : List Objects.Symbol) : Except String Batch.Symbols := do
  let files ← (InputFile.place p.files.direct []).mapM Provider.read
  let scope := files.flatMap (fun f => Provider.offersOf f.file)
  Batch.symbols fs gs none scope (startup p fs) p.command.script commons

structure Packed where
  input : GcOrdinary.Input
  read : GcOrdinary.read p.chosen none p.command.script p.command.loader.isSome false = .ok input
  required : List Pie.Demand
  names : GcOrdinary.demands p.command.order p.command.loader.isSome p.files = .ok required
  groups : List Batch.Group
  commons : List Objects.Symbol
  layout : sections (collected p input required) = .ok (groups,commons)
  symbols : Batch.Symbols
  parsed : declarations p (collected p input required) groups commons = .ok symbols
  imports : symbols.imports = p.job.imports

def Packed.files {p : Plan r prior} (w : Packed p) := collected p w.input w.required

def pack : Except String (Packed p) := do
  let ⟨input,read⟩ ← Extended.witness
    (GcOrdinary.read p.chosen none p.command.script p.command.loader.isSome false)
  let ⟨names,required⟩ ← Extended.witness (GcOrdinary.demands p.command.order p.command.loader.isSome p.files)
  let fs := collected p input names
  let ⟨(gs,cs),layout⟩ ← Extended.witness (sections fs)
  let ⟨syms,parsed⟩ ← Extended.witness (declarations p fs gs cs)
  if h : syms.imports = p.job.imports then return ⟨input,read,names,required,gs,cs,layout,syms,parsed,h⟩
  throw "inconsistent symbol selection"

def lower : Batch.Action → Option Use
  | .dynamic a _ => if a.call then some (.plt a) else some (.pointer a)
  | .got a => some (.got a)
  | .bound a => some (.fixed a)
  | .relative a => some (.relative a)
  | _ => none

def position : Use → String × Nat
  | .plt a | .pointer a => (a.source,a.offset)
  | .got a => (".text",a.offset)
  | .fixed a => (".text",a.offset)
  | .relative a => (a.source,a.offset)

variable {p : Plan r prior}

def translate (w : Packed p) (f : Batch.ObjectFile) (x : Packing.Piece)
    (s : Objects.Section) (off : Nat) : Option Use := do
  let excluded := (f.rows s).filter (· != off)
  let [a] ← (Batch.references w.symbols w.groups p.command.loader.isSome .ordinary []
    {f with omitted := excluded ++ f.omitted} x).toOption | none
  lower a

def Record (w : Packed p) (u : Use) (x : Packing.Piece) (f : Batch.ObjectFile)
    (s table : Objects.Section) (i : Nat) :=
  let b := f.data
  let row := table.start+24*i
  table.kind = 4 ∧ table.info = s.index ∧ table.link = f.info.table ∧ table.stride = 24 ∧
  table.size % 24 = 0 ∧ table.start+table.size ≤ b.size ∧
  row ∈ f.rows s ∧ row+24 ≤ table.start+table.size ∧
  number b row 8 + (if (position u).1 = ".text" then 4 else 8) ≤ s.size ∧
  (position u) = (Batch.family x.part,x.addr+number b row 8) ∧
  number b (row+8) 8 / 2^32 = number b (row+12) 4 ∧
  (f.info.symbols[number b (row+12) 4]?).isSome ∧
  translate w f x s row = some u

def Source (w : Packed p) (u : Use) :=
  ∃ g ∈ w.groups, ∃ x ∈ g.slots,
    let k := x.part.block.id/LinkIndex.stride
    ∃ f ∈ w.files[k]?.toList, p.chosen[k]? = some f.data ∧
      x.part.block.id ∈ f.parts.map (·.block.id) ∧
      ∃ s ∈ f.info.sections[x.part.block.id%LinkIndex.stride]?.toList,
        ∃ t ∈ LinkObjects.tablesFor f.info s, ∃ i ∈ List.range (t.size/24), Record w u x f s t i

instance (w : Packed p) (u x f s t i) : Decidable (Record w u x f s t i) := by
  unfold Record
  infer_instance
instance (w : Packed p) (u) : Decidable (Source w u) := by
  unfold Source
  infer_instance

end LinkReference.Dynamic.Publication.Capture
