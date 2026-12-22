import LinkBatchNames
import LinkBatchShards

/-! Recover the physical files contributing initialized sections. A
dormant archive member and an input with only zero-fill contributions
need no writer IDs. The same file may supply any number of sections. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

abbrev Router := List Nat → Keys.Label

def inputNames (r : Request) (idx : Nat) : List Spelling :=
  match r.members with
  | .error _ => []
  | .ok ms =>
    match (r.regular ++ ms)[idx]? with
    | none => []
    | some b =>
      match readInfoAs 8 1 b with
      | .error _ => []
      | .ok f => names f

def inputs (r : Request) (j : Job) :=
  (j.parts.filter fun p => !p.zeroFill).flatMap fun p => inputNames r (p.block.id / LinkIndex.stride)

def labelsFor (route : Router) (r : Request) : Labels :=
  fun idx => (inputNames r idx).map fun s => route s.bytes

def scanLabels (route : Router) (b : ByteArray) (f : FileInfo) : Result (List Keys.Label) := do
  let xs ← scanNames b f
  ok (xs.map fun x => route x.bytes)

variable {r : Request} {j : Job} {ms : List ByteArray}
    {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo} {sec : Section}

theorem input_names (archive : r.members = .ok ms)
    (src : Origin (r.regular ++ ms) p idx b f sec) : inputNames r idx = names f := by
  simp [inputNames,archive,src.1,src.2.1]

theorem scan_labels (host : InCore r) (archive : r.members = .ok ms)
    (src : Origin (r.regular ++ ms) p idx b f sec) (route : Router) :
    scanLabels route b f = ok (labelsFor route r idx) := by
  obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have := host.size ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  simp [scanLabels,scan_names src.2.1 parsed (by omega),labelsFor,input_names archive src]

theorem origin_index (src : Origin ms p idx b f sec) : p.block.id / LinkIndex.stride = idx := by
  have origin := src.2.2.2.1
  have info := tables src.2.1
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp src.2.2.1
  rw [Array.getElem?_toList] at hit
  have bound := (Array.getElem?_eq_some_iff.mp hit).1
  have small := info.2.1
  have index := (info.2.2.1 i sec hit).2.1
  rw [origin,(LinkIndex.split (by unfold LinkIndex.stride; omega)).1]

theorem participates (archive : r.members = .ok ms) (mem : p ∈ j.parts) (data : p.zeroFill = false)
    (src : Origin (r.regular ++ ms) p idx b f sec) {x : Spelling} (row : x ∈ names f) :
    x ∈ inputs r j := by
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨mem,by simp [data]⟩,
    by simpa only [origin_index src,input_names archive src] using row⟩

end LinkReference.Batch
