import LinkReferenceDynamicInput
import LinkArrayOrder

/-! The loader discovers callback arrays through the dynamic directory,
independently of the section table. Keep the ELF64 size in bytes. -/
namespace LinkReference.Dynamic.Callbacks
open LinkArrays

def label : Family → String
  | .preinit => ".preinit_array"
  | .init => ".init_array"
  | .fini => ".fini_array"

def directory : List (Family × Nat × Nat) := [(.preinit,32,33),(.init,25,27),(.fini,26,28)]

def find (j : Job) (k : Family) := j.pieces.find? (·.label == label k)

def routine (j : Job) (m : Map) (tag : Nat) :=
  (j.routines.lookup tag).map (fun r => addr m ".text" + r.entry)

def tags (j : Job) (m : Map) : List (Nat × Nat) :=
  ([12,13].filterMap fun t => (routine j m t).map (t,·)) ++
  directory.flatMap fun (k,a,n) => match find j k with
    | none => []
    | some p => [(a,addr m (label k)),(n,p.sec.size)]

def Slot (j : Job) (k : Family) (i : Nat) :=
  (∃ r ∈ j.fixups.locals, r.source = label k ∧ r.offset = 8*i ∧ r.label = ".text") ∨
  (∃ r ∈ j.pointers, r.source = label k ∧ r.offset = 8*i ∧ r.addend = 0)

instance (j k i) : Decidable (Slot j k i) := by
  unfold Slot
  infer_instance

def PublishedAt (j : Job) (m : Map) (d : Relr.Dynamic.DynDir) (size : Nat) :=
  d.ts.lookup 12 = routine j m 12 ∧ d.ts.lookup 13 = routine j m 13 ∧
  ∀ t ∈ directory,
    let p := find j t.1
    let a := addr m (label t.1)
    d.ts.lookup t.2.1 = p.map (fun _ => a) ∧ d.ts.lookup t.2.2 = p.map (·.sec.size) ∧
    ∀ x ∈ p.toList, x.sec.kind = t.1.kind ∧ x.sec.size % 8 = 0 ∧
      Relr.Mapping.mapRange d.ss size a x.sec.size = some a ∧
      ∀ i ∈ List.range (x.sec.size/8), Slot j t.1 i

instance (j m d size) : Decidable (PublishedAt j m d size) := by
  unfold PublishedAt
  infer_instance

def Published (j : Job) (m : Map) (o : Relr.Dynamic.Dso) :=
  PublishedAt j m o.dir o.src.bytes.size

instance (j m o) : Decidable (Published j m o) := by
  unfold Published
  infer_instance

end LinkReference.Dynamic.Callbacks
