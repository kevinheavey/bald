import LinkPatchCached

/-! Predict the mutable eight-byte hash fields. The returned array is
a template for comparing patch blobs only. Output identity, timestamps,
entry checksums and other file-cache metadata are separate writes. -/
namespace LinkPatch.Stored
open Relr Relr.Store Relr.Elf

def Note.write (n : Note) : Write := ⟨n.offset,order false (octets 8 n.value)⟩

def contains (e : Entry) (n : Note) : Bool :=
  decide (e.base ≤ n.offset ∧ n.offset + 8 ≤ e.base + e.blob.size)

def separate (a b : Note) :=
  a.offset + 8 ≤ b.offset ∨ b.offset + 8 ≤ a.offset

instance (a b : Note) : Decidable (separate a b) := by unfold separate; infer_instance

def patch (cache : ByteArray) (es : List Entry) (ns : List Note) : Except String ByteArray := do
  need (ns.all fun n => es.any (contains · n)) "hash field outside patch blobs"
  need (decide (ns.Pairwise separate)) "overlapping hash fields"
  let some out := ByteStore.batch cache (ns.map Note.write) | throw "invalid hash update"
  need (ns.all fun n => number out n.offset 8 == n.value) "invalid stored hash"
  return out

def expected (cache data : ByteArray) (size : Nat) (before now : List ByteArray)
    (names : List String) (incremental : Bool) (edits : List Selection.Body) : Except String ByteArray := do
  let (es,ns) ← audit cache data size before now names incremental edits
  patch cache es ns

def options : List String → List String × List String
  | "--cache" :: args => (args.take 3,args.drop 3)
  | args => ([],args)

def check (inputs : List String) (old : ByteArray) (before now : List ByteArray)
    (names : List String) (incremental : Bool) (p : Predict.Prediction) : IO Unit := do
  if inputs.isEmpty then return
  let [prior,record,output] := inputs | throw (IO.userError "expected CACHE FINGERPRINTS BLOB_TEMPLATE")
  let cache ← IO.FS.readBinFile prior
  let report ← IO.FS.readBinFile record
  let out ← IO.ofExcept (expected cache report old.size before now names incremental p.edits)
  IO.FS.writeBinFile output out

end LinkPatch.Stored
