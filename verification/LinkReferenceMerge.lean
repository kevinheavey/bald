import LinkReferenceSharing
import LinkReferenceRuntimeImage

/-! Coalesce complete contributions at aligned offsets in larger inputs.
Use ordinary packing for the physical contributions and preserve
every original symbol and relocation base at its shared address. -/
namespace LinkReference.Merge
open LinkObjects LinkPlan LinkResolve Relr.Elf Sharing

@[inline] def placement (j : Job) (xs : List Alias) : Layout :=
  let l := layout (physical j xs)
  l ++ xs.map (fun a => a.base l)

@[inline] def loadMap (j : Job) := programs (physical j (aliases j))

@[inline] def rows (j : Job) (xs : List Alias) : List Symbol :=
  let c := physical j xs
  let l := placement j xs
  let view := j.forLabels
  let index := winners view.source.input
  let located := (slots c).flatMap fun s =>
    let here := partLabelsWith view index.find s.part s.index s.base.address
    let others := xs.filter fun a => a.host.block.id == s.part.block.id
    here ++ others.flatMap fun a =>
      partLabelsWith view index.find a.part s.index (atId l a.part.block.id).address
  located ++ absolutes j ++ j.options.definitions.map (assignedLabel j)

@[inline] def tables (j : Job) (xs : List Alias) : OutputTables :=
  let c := physical j xs
  let labels := rows j xs
  let locals := labels.filter (·.info < 16)
  let globals := uniqueGlobals (labels.filter (·.info ≥ 16))
  ⟨allocatedRows c,
    ⟨[],0,0,0,0,0⟩ :: (locals ++ globals),locals.length+1,fileEnd c,c.options.riscvAttributes⟩

@[inline] def image (j : Job) (xs : List Alias) : Runtime.Image :=
  let c := physical j xs
  let l := placement j xs
  let t := tables j xs
  let count := t.count
  let hdr := elfHeader t.osabi (target l j.start) (programs c).length t.shoff count
  let ph := (programs c).indexed.flatMap fun (i,d) => programCells (64+i*56) d
  ⟨c.source,l,⟨beginAt c,t.start,t.shoff,count,hdr ++ ph ++ literalCells (noteStart c) c.propertyBytes,t.cells,
    if c.options.script.isNone then Startup.padding (slots c) else []⟩,[]⟩

abbrev Occupies (a : Alias) (s : Slot) :=
  s.part.block.id = a.host.block.id ∧ compatible a.part s.part = true ∧
  a.shift + a.part.size ≤ s.part.size ∧ a.shift % a.part.stride = 0

/-- These are placement constraints, independent of output bytes.
In particular every input field has to match a physical write before
the ELF directory is packed. -/
def Ready (j : Job) (xs : List Alias) : Prop :=
  let c := physical j xs
  let l := placement j xs
  let ps := programs c
  let size := (image j xs).dir.size
  Preserves j xs l ∧ Housed j l ps ∧ Positioned c l (64 + 56*ps.length) ∧
  (∀ h ∈ ps, Static size h c l (64 + 56*ps.length)) ∧ ps.Pairwise NextLoad ∧
  64 + 56*ps.length ≤ size ∧ 0 < ps.length ∧ 56*ps.length ≤ 65536 ∧
  size ≤ Relr.Mapping.limit ∧ Packing.PhysicalAt c ps (64 + 56*ps.length) ∧
  (tables j xs).encodable = true ∧
  (∀ s ∈ (tables j xs).symbols, 0 ∉ s.name) ∧
  (∀ a ∈ xs, ∃ s ∈ slots c, Occupies a s)

instance (j : Job) (xs : List Alias) : Decidable (Ready j xs) := by
  unfold Ready
  infer_instance

def write (j : Job) : ResultOf ByteArray := do
  let xs := aliases j
  need (decide (Ready j xs)) "invalid static layout"
  let some out := (image j xs).encode | throw "unrepresentable layout or relocation"
  return out

def validateJob (j : Job) (b : ByteArray) : Bool :=
  let xs := aliases j
  decide (Ready j xs) && (image j xs).check b

end LinkReference.Merge
