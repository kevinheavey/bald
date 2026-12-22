import LinkReferenceDynamicRuntimeUnwind

/-! Reopen each LSDA using the input parser. Only the four-byte
displacements of actual typed filters depend on placement. Check
those separately, preserving zero catch-alls and all action bytes. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Dynamic.Mixed (Image)
open TlsCompare (initial)
open Exceptions (Table Language Placed TypeEntry readTable actions)

structure Source where
  language : Language
  cie : Nat
  slot : Nat
  body : Placed

def sources (x : Subject) := x.exceptions.flatMap fun e =>
  e.records.map fun r => Source.mk e.language e.cie e.slot r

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

def Source.Installed (a : Source) (o : Image) (rs : List Record) (d : Directory) (stop p : Nat) :=
  let n := a.body.payload.length
  Mapped o rs p n ∧ permission o p n 2 = true ∧ permission o p n 1 = false ∧
  (p+n ≤ d.address ∨ d.address+12+8*d.rows.length ≤ p) ∧
  (p+n ≤ d.frame ∨ stop ≤ p) ∧ a.loaded p (initial o) = a.data

instance Source.decideInstalled (a : Source) (o rs d stop p) :
    Decidable (a.Installed o rs d stop p) := by
  unfold Source.Installed
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
