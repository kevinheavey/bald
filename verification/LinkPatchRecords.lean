import LinkPatchSlots
import LinkPatchPredict
import LinkPatchBodies

/-! Match the native decoder's view to the raw predecessor cache, then
take the new section fingerprints and unions. The probe has no access
to the output. It does not call inspect, compare_output or restore. -/
namespace LinkPatch.Stored
open Relr.Elf

structure Current where
  hash : Nat
  window : Nat
  executable : Bool
  start : Nat
  len : Nat
  target : Option Nat
  windows : List Window

structure Record where
  previous : Previous
  current : Current

structure Candidate where
  entry : Entry
  object : ByteArray
  blob : Blob
  rows : List Record

abbrev Read := StateT Nat (Except String)

private def take (data : ByteArray) (n : Nat) : Read Nat := do
  let pos ← get
  if pos + 8*n > data.size then throw "truncated fingerprint data"
  set (pos + 8*n)
  return pos

private def record (data : ByteArray) (b : Blob) (f i : Nat) : Read Record := do
  let pos ← take data 16
  let word := fun j => number data (pos+8*j) 8
  let old := row b i f
  unless word 0 == mode old.flag && word 1 == old.size.value &&
      word 2 == old.hash.value && word 3 == old.window.value do
    throw "wrong cached section record"
  unless word 4 == old.hash.offset && word 5 == old.window.offset do
    throw "wrong cached hash offset"
  let (base,len) := old.region.getD (0,0)
  unless word 6 == old.region.isSome.toNat && word 7 == base && word 8 == len do
    throw "wrong cached placement"
  unless word 11 ≤ 1 && word 14 ≤ b.flags.length do throw "invalid new section"
  let target := if word 14 == 0 then none else some (word 14-1)
  let n := word 15
  let first ← take data (2*n)
  let ws := (List.range n).map fun j =>
    let p := first+16*j
    Window.mk (number data p 8) (number data (p+8) 8)
  return ⟨old,word 9,word 10,word 11 == 1,word 12,word 13,target,ws⟩

def candidate (incremental : Bool) (data : ByteArray) (e : Entry) (object : ByteArray) :
    Read Candidate := do
  let pos ← take data 7
  let word := fun j => number data (pos+8*j) 8
  unless word 0 == e.record && word 1 == e.base && word 2 == e.blob.size do
    throw "wrong cached object"
  let b ← decode incremental e.blob
  unless word 3 == number b.data 8 8 && word 4 == number b.data 16 8 &&
      word 5 == number b.data 80 8 && word 6 == b.flags.length do
    throw "changed object shape"
  let rows ← b.flags.zipIdx.mapM fun (f,i) => record data b f i
  return ⟨e,object,b,rows⟩

def read (cache data : ByteArray) (size : Nat) (before now : List ByteArray)
    (names : List String) (incremental : Bool) : Except String (List Entry × List Candidate) := do
  let es ← entries cache size
  need (before.length == now.length && now.length == names.length &&
    names.length == es.length && names.Nodup &&
    (es.map Entry.name).mergeSort == names.mergeSort) "inconsistent cache keys"
  let scan : Read (List Candidate) := (Predict.changes before now).mapM fun ((_,object),i) => do
    let some name := names[i]? | throw "missing object name"
    let some e := es.find? (·.name == name) | throw "missing patch blob"
    candidate incremental data e object
  let (xs,stop) ← scan.run 0
  need (stop == data.size) "extra fingerprint data"
  return (es,xs)

end LinkPatch.Stored
