import DriverScanJoinFile
import BindDefinition

/-! The direct shard walk already rules out an extended zero index,
including for local symbols. Recover that fact for Held by file position. -/
open Aeneas Aeneas.Std bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanJoinBound
open DriverScanJoinFile
attribute [local instance high] DriverScanText.shared

variable {σ ω : Type} [Foreign σ] [bald_resolve_walk.Foreign ω]
    {inputs : bald_resolve_walk.Inputs (σ := ω)} {on : bald_resolve_walk.Contents}
    {infos : Nat → Relr.Elf.Objects.FileInfo} {raw : List ByteArray}
    {program : BaldStage.Program σ} {m : BaldStage.Match} {n : Nat}

theorem bounds (walk : bald_resolve_walk.Together inputs on program.files m raw [] infos infos)
    (slots : m.slots = List.range program.files.length)
    (few : ∀ v, program.files[n]? = some v →
      ∀ j < (infos n).sections.size, (v.rows j).length < 2^32) : Bounds program n (infos n) := by
  intro v atV
  refine ⟨?_,few v atV⟩
  have valid := (List.getElem?_eq_some_iff.mp atV).1
  have slot : m.slots[n]? = some n := by rw [slots,List.getElem?_range valid]
  have inside : n < inputs.files.val.length := by rw [← walk.length,slots,List.length_range]; exact valid
  obtain ⟨u,_,_,file,_,_,_,one⟩ := walk.file _ _ _ slot (List.getElem?_eq_getElem inside)
  cases Option.some.inj (atV.symm.trans file)
  intro j y s atY atS wide
  obtain ⟨x,here,same⟩ := bald_resolve_walk.reading one.reads one.carried atS
  rw [one.carried.symbols,List.getElem?_map,here,Option.map_some] at atY
  cases Option.some.inj atY
  change x.st_shndx.val = 0xffff at wide
  rcases bald_resolve_walk.placed one.carried here same with ⟨_,k,ext,eq⟩ | ⟨_,no,_⟩ | ⟨low,_⟩
  · rw [eq]
    exact one.long _ _ _ here wide ext
  · exact absurd wide no
  · omega

#print axioms bounds
end LinkReference.Equivalence.DriverScanJoinBound
