import DynGcElf
import LinkReferenceDynamicSelection

/-! Rebuild a collected data link from the selected ET_REL snapshots.
Preserve input indices for relocation decoding. Only live references
contribute dynamic imports, in first-use order. -/
namespace LinkReference.Dynamic.GcData
open Relr.Elf Relr.Dynamic

def live (marked : List Nat) (part : LinkObjects.Part) :=
  marked.contains (Gc.node (part.block.id/LinkIndex.stride) (part.block.id%LinkIndex.stride))

def collect (marked : List Nat) (f : Batch.ObjectFile) : Except String Batch.ObjectFile := do
  let (parts,drop) := f.parts.partition (live marked)
  need (f.frames.isEmpty && parts.all (fun p => Batch.family p == ".data"))
    "expected a collected data-only shared object"
  return {f with parts, discarded := f.discarded ++ drop.map (fun p => p.block.id%LinkIndex.stride)}

/-- Collection preserves the ET_REL snapshot and retains exactly the
contributions reachable through this link's roots and edges. -/
theorem collected {g : Gc.Graph} {f kept : Batch.ObjectFile}
    (ok : collect (Gc.mark g) f = .ok kept) :
    kept.data = f.data ∧ kept.info = f.info ∧
    ∀ p, p ∈ kept.parts ↔ p ∈ f.parts ∧
      Gc.Reach g (Gc.node (p.block.id/LinkIndex.stride) (p.block.id%LinkIndex.stride)) := by
  unfold collect at ok
  simp only [List.partition_eq_filter_filter] at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨rfl,rfl,fun p => by simp [live,(Gc.fixed g).2]⟩

def names (f : Batch.ObjectFile) : List Name := f.parts.flatMap fun part =>
  match f.info.sections[part.block.id%LinkIndex.stride]? with
  | none => []
  | some sec => (f.rows sec).filterMap fun p =>
    do
      let s ← f.info.symbols[number f.data (p+12) 4]?
      guard (s.binding != 0 && s.sect == 0)
      return s.name

def policy (flavor : Selection.Order) : Gc.Policy :=
  ⟨match flavor with | .lld => true | .gnu => false,true,[],false⟩

def prepare (flavor : Selection.Order) (inputs : List (Bool × InputFile))
    (runtime : List InputFile) (soname : Name) (now : Bool := false)
    (runpath : Option Name := none) (output : OutputOptions := {})
    (allowHost : Bool := false) : Except String Job := do
  checkPath runpath
  let objects := (inputs.filter fun (_,b) => number b.bytes 16 2 == 1).map (·.2.bytes)
  let units ← objects.indexed.mapM fun (i,b) => Gc.readUnit b i true
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b
  let marked := Gc.mark (Gc.derive units (policy flavor))
  let kept ← (Batch.selectGroups files).mapM (collect marked)
  let order := (kept.flatMap names).eraseDups
  let keys ← order.mapM fun raw => do
    let (name,v) ← spelling raw
    pure (name,v.map (·.name))
  let x ← Selection.prepare flavor inputs runtime none [] (live := some keys)
  let y ← Batch.assemble soname none none kept x.direct x.runtime {live := some order,allowHost}
  Selection.check x y.job.needed
  return {y.job with now,runpath,output}

end LinkReference.Dynamic.GcData
