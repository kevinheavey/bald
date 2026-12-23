import LinkReferenceDynamicLsda
import LinkUnwind

/-! An exception table as the inputs give it. Only the four-byte
displacements of actual typed filters depend on placement. Clear
those, preserving zero catch-alls and all action bytes. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects.Unwind

structure TypeEntry where
  index : Nat
  slot : Nat
  name : Name

structure Placed where
  row : Row
  lsda : Nat
  payload : List Nat
  instructions : List Nat
  types : List TypeEntry

def Placed.typeField (r : Placed) (t : TypeEntry) := r.lsda + (r.payload.length - 4*t.index)

end LinkReference.Dynamic.Exceptions

namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (File read)
open Exceptions (Table Language Placed TypeEntry readTable actions)

structure Source where
  language : Language
  cie : Nat
  slot : Nat
  body : Placed

def select (t : Table) (off : Nat) :=
  t.sites.find? fun c => c.pc ≤ off && off < c.pc+c.size

def field (r : Placed) (t : TypeEntry) := r.payload.length - 4*t.index

def Source.mask (a : Source) (data : List Nat) : List Nat :=
  data.indexed.map fun (i,v) =>
    if a.body.types.any (fun t => field a.body t ≤ i && i < field a.body t + 4)
    then 0 else v

def Source.data (a : Source) := a.mask a.body.payload

def array (data : List Nat) := ByteArray.mk (data.map UInt8.ofNat).toArray

def Source.decode (a : Source) (data : List Nat) :=
  readTable a.language (array data) 0 data.length a.body.row.span.size

def Source.table (a : Source) := (a.decode a.data).toOption

def Source.Valid (a : Source) (t : Table) :=
  let ts := a.body.types
  let data := array a.data
  let size := a.body.row.span.size
  a.table = some t ∧ t.endPos = a.body.payload.length ∧ t.start ≤ t.last ∧
  t.sites.Pairwise (fun c d => c.pc+c.size ≤ d.pc) ∧
  (∀ c ∈ t.sites, 0 < c.size ∧ c.pc+c.size ≤ size ∧ c.pad < size ∧
    (c.action ≠ 0 → 0 < c.pad ∧ c.action ∈ t.roots)) ∧
  (ts.map (·.index)).Nodup ∧
  match t.chain with
  | none => t.roots = [] ∧ ts = []
  | some h =>
    (actions data t.start t.last t.roots a.language.rustStd).toOption = some h ∧
    (if a.language.rustStd then ts = [] else
      t.last = t.endPos ∧ (∀ k ∈ ts, 0 < k.index ∧ k.index ≤ h.types) ∧
      ∀ i ∈ List.range' 1 h.types, (∃ k ∈ ts, k.index = i) ∨ h.terminal data t.start i = true)

instance Source.decideValid (a : Source) (t) : Decidable (a.Valid t) := by
  unfold Source.Valid
  split <;> infer_instance

def Source.loaded (a : Source) (p : Nat) (m : File) :=
  a.mask (read m p a.body.payload.length)

end LinkReference.Dynamic.RuntimeCompare.Unwind
