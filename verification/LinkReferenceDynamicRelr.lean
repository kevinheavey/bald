import LinkReferenceDynamicInput

/-! Relative pointers in data, callback arrays and locally bound GOT
entries share a sorted RELR stream. Their addends live in the source
words, so they must be filled only after assigning section addresses. -/
namespace LinkReference.Dynamic.Job
open Relr Relr.Elf

def packedPointers (j : Job) (m : Map) : List LocalPointer :=
  if !j.output.packRelative then [] else
  (j.fixups.pointers.filter fun p => packedAt true (p.site m)).mergeSort
    (fun a b => decide (a.site m ≤ b.site m))

def packedSites (j : Job) (m : Map) := (j.packedPointers m).map (·.site m)

def packedRows (j : Job) (m : Map) : List Relr.Dynamic.Request :=
  (j.packedPointers m).map fun p => ⟨p.site m,.relr (p.value m)⟩

def relrWords (j : Job) (m : Map) := encode 8 (j.packedSites m)

def relrTags (j : Job) (m : Map) : List (Nat × Nat) :=
  let ws := j.relrWords m
  if ws.isEmpty then [] else [(36,addr m ".relr.dyn"),(35,8*ws.length),(37,8)]

def implicitWrites (j : Job) (m : Map) (label : String) :=
  (j.packedPointers m).filterMap fun p =>
    if p.source == label then some (FileHistory.word 8 false p.offset (p.value m)) else none

def PackedMatches (j : Job) (m : Map) (o : Relr.Dynamic.Dso) :=
  let a := addr m ".relr.dyn"
  let ws := j.relrWords m
  let n := 8*ws.length
  let ts := o.dir.ts
  o.rs.take (j.packedRows m).length = j.packedRows m ∧
  (j.packedSites m).Pairwise (· < ·) ∧
  (∀ p ∈ j.packedSites m, p % 2 = 0 ∧ p < 256^8) ∧
  (∀ p ∈ j.packedPointers m, peek 8 o.mem (p.site m) = p.value m) ∧
  readable none ws ∧ Store.read (bytes o.src.bytes) a n = serialize 8 false ws ∧
  if ws.isEmpty then
    ts.lookup 36 = none ∧ ts.lookup 35 = none ∧ ts.lookup 37 = none
  else
    ts.lookup 36 = some a ∧ ts.lookup 35 = some n ∧ ts.lookup 37 = some 8 ∧
    Mapping.mapRange o.dir.ss o.src.bytes.size a n = some a

instance (j m o) : Decidable (PackedMatches j m o) := by
  unfold PackedMatches
  infer_instance

end LinkReference.Dynamic.Job
