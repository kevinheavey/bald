import LinkPatchIndexed
import LinkReferenceRuntimeImage
import LinkReferenceSpec

/-! Predict same-size x86-64 patches from ordered ET_REL inputs and the
previous executable. No access to either native cache or to the result
of running the linker. Coordinates come from the old image, not from an
observed repair or from the fresh reference layout. -/
namespace LinkPatch.Predict
open LinkObjects LinkPlan LinkLayout LinkReference Relr.Elf Relr.Elf.Objects
open Selection

def ranges (p : Part) :=
  (p.block.sites.filter (·.kind != .literal)).map fun site =>
    Window.mk site.offset (site.offset + site.kind.form.width)

def inputPart (b : ByteArray) (p : Part) : ResultOf (List Nat) := do
  let f ← readInfoAs 8 1 b
  let some s := f.sections.toList.find? (·.index == p.block.id % LinkIndex.stride)
    | throw "missing section body"
  need (s.kind == 1 && s.size == p.size && s.flags == p.flags &&
    s.start + s.size ≤ b.size && s.size < 2^32) "unsupported change of section geometry"
  return Relr.Store.read (bytes b) s.start s.size

def body (old new : ByteArray) (p : Part) (hashed : Bool) (l : Layout) : ResultOf Body := do
  let before ← inputPart old p
  let now ← inputPart new p
  let base := (atId l p.block.id).file
  let ws := (ranges p).mergeSort (fun x y => x.start ≤ y.start)
  need (ws.all fun w => (before.drop w.start).take (w.stop-w.start) ==
    (now.drop w.start).take (w.stop-w.start)) "changed relocation window"
  let policy := if hashed then Policy.hashed (before == now) else Policy.output
  return ⟨⟨⟨base,now,ws⟩,p.flags &&& 4 != 0⟩,policy⟩

def members (j : Job) (index : Nat) :=
  (j.parts.filter fun p => p.block.id / LinkIndex.stride == index &&
    !p.zeroFill && !p.block.unwind && p.size != 0).mergeSort fun x y => x.block.id ≤ y.block.id

def changes (before now : List ByteArray) :=
  (before.zip now).zipIdx.filter fun ((a,b),_) => a.data != b.data

def bodies (before now : List ByteArray) (j : Job) (l : Layout) (hashed : Bool) :
    ResultOf (List Body) := do
  need (before.length == now.length) "changed input count"
  let groups ← (changes before now).mapM fun ((a,b),index) =>
    (members j index).mapM fun p => body a b p hashed l
  return groups.flatten

structure Prediction where
  job : Job
  native : Layout
  edits : List Body
  out : ByteArray

def request (now : List ByteArray) : Request :=
  { regular := now, options := .legacy none }

def predecessor (objects : List ByteArray) (file : ByteArray) : ResultOf Unit := do
  let j ← parseInputs objects [] false none
  let l ← auditImage j file
  Unwind.audit objects j l file

def predict (previous : ByteArray) (before now : List ByteArray) (hashed : Bool) :
    ResultOf Prediction := do
  -- The two images can fold CIEs differently. Check the active FDEs
  -- against the input functions separately from the ordinary fields.
  let j ← parseInputs now [] false none
  let l ← placements j previous
  let bs ← bodies before now j l hashed
  need (indexedCheck previous bs j l) "incompatible retained relocation or literal"
  predecessor before previous
  let some out := Relr.ByteStore.batch previous (requests (bytes previous) bs) |
    throw "invalid predicted write"
  let after ← placements j out
  need (decide (after = l)) "patch changed placement metadata"
  need (decide (Mapping j l out)) "invalid predicted mapping"
  Unwind.audit now j l out
  return ⟨j,l,bs,out⟩

end LinkPatch.Predict
