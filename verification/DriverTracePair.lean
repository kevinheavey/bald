import DriverTraceFlagsRetained
import DriverGnuDomainPositive

/-! Section headers of the fixed-address GNU PC32 example. The comparison
uses ELF64 sh_flags, independently of the program header table. -/
namespace LinkReference.Equivalence.DriverTracePair
open DriverPositiveExample DriverTraceFlags DriverGnuDomain
open SystemLink SystemLink.Stages

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- A missing header cannot witness a zero flag word. Keep the name and
type so equally flagged .data and .bss are distinguishable. -/
def header (b : ByteArray) (n : Nat) : Option (List Nat × Nat × Nat) :=
  (Short.readSections b)[n]?.map fun s => (s.name,s.kind,s.flags)

private theorem outputByte (i : Nat) :
    Short.byte PC.file i = PC.whole >>> (8*i) % 256 :=
  (Short.byte_eq _ _).symm.trans (PC.file_bytes i)

attribute [local cbv_eval] outputByte

/-- The executable has one shared section for each pair of like inputs. -/
theorem directory :
    Relr.Elf.number PC.own 40 8 = 8224 ∧
    header PC.own 1 = some (CoreLink.letters ".text",1,6) ∧
    header PC.own 2 = some (CoreLink.letters ".data",1,3) ∧
    header PC.own 3 = some (CoreLink.letters ".bss",8,3) := by
  rw [← PC.file_is]
  -- Project the requested fields before evaluating the section table.
  simp only [header,Short.readSections,Array.getElem?_map,Array.getElem?_range,
    Option.map_map,Function.comp_def,Short.readSection]
  decide_cbv

/-- The layout numbers start at zero. The ELF table starts with SHT_NULL. -/
def row (i : Nat) := i % 3

noncomputable def input (a : Atom) :=
  PC.program.link.source.files[a.file]!.bytes

/-- Check the actual piece indices, including the two zero-sized inputs.
The input word is read from the selected file at its original section index. -/
private theorem pieces (i : Nat) (hi : i < PC.program.atoms.size) :
    let a := PC.program.atoms[i]!
    let s := PC.image.layout.sections[row i]!
    a.file < 2 ∧ row i < PC.image.layout.sections.size ∧
    i ∈ s.pieces.toList.map Prod.fst ∧ s.name = a.data.name ∧
    s.kind = a.data.kind ∧ s.flags = word (input a) a.data.index ∧
    header PC.own (row i + 1) = some (CoreLink.letters s.name,s.kind,s.flags) := by
  have size : PC.program.atoms.size = 6 := by kernel_rfl
  rw [size] at hi
  have each : i ∈ [0,1,2,3,4,5] := List.mem_range.mpr hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at each
  rcases each with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [row,Nat.reduceMod,Nat.reduceAdd,directory.2.1,directory.2.2.1,directory.2.2.2] <;>
    refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by kernel_rfl,
      by kernel_rfl,?_,by kernel_rfl⟩
  · change 6 = word PC.one 1
    decide_cbv
  · change 3 = word PC.one 3
    decide_cbv
  · change 3 = word PC.one 4
    decide_cbv
  · change 6 = word LinkShared.Run.two 1
    decide_cbv
  · change 3 = word LinkShared.Run.two 2
    decide_cbv
  · change 3 = word LinkShared.Run.two 3
    decide_cbv

/-- For every retained atom, the original bytes, edited atom, layout
source and decoded output agree on all eight bytes of sh_flags. -/
theorem agrees (i : Nat) (hi : i < PC.program.atoms.size) :
    let a := PC.program.atoms[i]!
    let s := PC.image.layout.sections[row i]!
    row i < PC.image.layout.sections.size ∧ i ∈ s.pieces.toList.map Prod.fst ∧
    a.data.flags = word (input a) a.data.index ∧
    (Slots.source PC.program a).flags = a.data.flags ∧ s.flags = a.data.flags ∧
    header PC.own (row i + 1) = some (CoreLink.letters a.data.name,a.data.kind,a.data.flags) := by
  obtain ⟨bound,valid,mem,name,kind,raw,out⟩ := pieces i hi
  have reg : regular (input PC.program.atoms[i]!) = true := by
    unfold input
    have choices : PC.program.atoms[i]!.file ∈ [0,1] := List.mem_range.mpr bound
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with h | h
    · rw [h,show PC.program.link.source.files[0]!.bytes = PC.one by kernel_rfl,PC.one_is]
      exact caller
    · rw [h,show PC.program.link.source.files[1]!.bytes = LinkShared.Run.two by kernel_rfl,
        LinkShared.Run.two_is]
      exact callee
  have atom : PC.program.atoms[i]! ∈ PC.program.atoms := by
    rw [getElem!_pos PC.program.atoms i hi]
    exact Array.getElem_mem hi
  obtain ⟨flags,source,_⟩ := retained PC.asked PC.unexcused atom reg
  have same := raw.trans flags.symm
  exact ⟨valid,mem,flags,source,same,by rw [out,name,kind,same]⟩

open DriverRouteEvidence.Witness (args) in
/-- Specialize at the literal ld.bfd invocation, including the actual
return value of the reference link. -/
theorem returned :
    Domain PC.files args ∧
    ∃ out, referenceFor inv PC.files args = some out ∧
      ∀ i < PC.program.atoms.size,
        let a := PC.program.atoms[i]!
        header out (row i + 1) = some (CoreLink.letters a.data.name,a.data.kind,
          (Slots.source PC.program a).flags) := by
  refine ⟨pc,PC.own,PC.bfd.2.1,?_⟩
  intro i hi
  obtain ⟨_,_,_,source,_,out⟩ := agrees i hi
  dsimp only
  rw [source,out]

#print axioms returned
#print axioms directory
#print axioms agrees
end LinkReference.Equivalence.DriverTracePair
