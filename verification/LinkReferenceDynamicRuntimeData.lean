import LinkReferenceDynamicRuntimeEntry

/-! An ordinary global addressed from PIC code can start as plain
bytes, one or more function pointers, or a pointer to a private table.
Describe it from the input before looking at either linked image. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Store (read)
open TlsCompare (initial)

inductive Initializer where
  | bytes (data : List Nat)
  | functions (targets : List RuntimeLabel)
  | table (targets : List RuntimeLabel)

def overlaps (f : RuntimeLabel) (src : String) (off size : Nat) :=
  f.label == src && off < f.offset+f.size && f.offset < off+size

def localFields (x : Subject) (f : RuntimeLabel) : Option (List LocalPointer) := do
  guard (!x.job.pointers.any (fun r => overlaps f r.source r.offset 8) &&
    !x.job.direct.any (fun r => overlaps f r.source r.offset 4) &&
    !x.job.resolvers.slots.any (fun r => overlaps f r.source r.offset 8))
  return x.job.fixups.locals.filter fun r => overlaps f r.source r.offset 8

def functions (x : Subject) (f : RuntimeLabel) (rows : List LocalPointer) :
    Option (List RuntimeLabel) := do
  guard (0 < rows.length && f.size == 8*rows.length)
  (List.range rows.length).mapM fun i => do
    let [r] := rows.filter (·.offset == f.offset+8*i) | none
    guard (r.label == ".text")
    let [l] := x.labels.filter fun l =>
      l.kind == 2 && l.label == r.label && l.offset == r.addend | none
    return l

def initializerOf (x : Subject) (f : RuntimeLabel) : Option Initializer := do
  guard (0 < f.size && f.kind == 1 && [".bss",".data",".rodata"].contains f.label)
  let p ← x.job.pieces.find? (·.label == f.label)
  guard (f.offset+f.size ≤ p.sec.size)
  let rows ← localFields x f
  if rows.isEmpty then
    if f.label == ".bss" then return .bytes (List.replicate f.size 0)
    guard (f.offset+f.size ≤ p.content.length)
    return .bytes ((p.content.drop f.offset).take f.size)
  guard (f.label == ".data")
  if let [a] := rows then
    if a.label == ".data.rel.ro" then
      guard (a.offset == f.offset && f.size == 8)
      let [t] := x.labels.filter fun l =>
        l.kind == 3 && l.label == a.label && l.offset == a.addend | none
      return .table (← functions x t (← localFields x t))
  return .functions (← functions x f rows)

def FunctionAt (x : Subject) (o : Image) (rs : List Record) (ref : Bool)
    (syms : List Objects.Symbol) (p : Nat) (l : RuntimeLabel) :=
  ∃ q ∈ (position x o syms ref l).toOption, q.label = l ∧
    q.Valid x o rs ref syms ∧ Body x q (initial o) ∧ Record.mk p 8 0 q.address false ∈ rs

instance (x o rs ref syms p l) : Decidable (FunctionAt x o rs ref syms p l) := by
  unfold FunctionAt
  infer_instance

def FunctionTable (x : Subject) (o : Image) (rs : List Record) (ref : Bool)
    (syms : List Objects.Symbol) (p : Nat) (ls : List RuntimeLabel) :=
  permission o p (8*ls.length) 2 = true ∧ permission o p (8*ls.length) 0 = false ∧
  ∀ e ∈ ls.indexed, FunctionAt x o rs ref syms (p+8*e.1) e.2

instance (x o rs ref syms p ls) : Decidable (FunctionTable x o rs ref syms p ls) := by
  unfold FunctionTable
  infer_instance

def Initializer.Installed (x : Subject) (o : Image) (rs : List Record) (ref : Bool)
    (syms : List Objects.Symbol) (p : Nat) : Initializer → Prop
  | .bytes bs => Stable o rs p bs.length ∧ read (initial o) p bs.length = bs
  | .functions ls => FunctionTable x o rs ref syms p ls
  | .table ls => ∃ r ∈ rs, r = Record.mk p 8 0 r.addend false ∧
      FunctionTable x o rs ref syms r.addend ls

instance Initializer.decideInstalled (x o rs ref syms p i) : Decidable (Initializer.Installed x o rs ref syms p i) := by
  cases i <;> unfold Initializer.Installed <;> infer_instance

def DataObject (q : Position) (x : Subject) (o : Image) (rs : List Record) (ref : Bool)
    (syms : List Objects.Symbol) :=
  let f := q.label
  q.address+f.size < 2^64 ∧ permission o q.address f.size 2 = true ∧
  permission o q.address f.size 0 = false ∧ permission o q.address f.size 1 = (f.label != ".rodata") ∧
  (x.labels.filter fun l => l.kind == 1 && l.label == f.label && l.offset == f.offset) = [f] ∧
  ∃ i ∈ initializerOf x f, i.Installed x o rs ref syms q.address

instance (q x o rs ref syms) : Decidable (DataObject q x o rs ref syms) := by
  unfold DataObject
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
