import DriverTracePair

/-! The section directory of the fixed-address GNU PC32 link. Two input
sections can share a row. It is the output index that is unique by name. -/
namespace LinkReference.Equivalence.DriverPairDirectory
open DriverPositiveExample DriverTracePair SystemLink.Stages
open DriverRouteEvidence.Witness (args)
open CoreLink (letters)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

abbrev Entry := List Nat × Nat × Nat

def rows (b : ByteArray) : List Entry :=
  (Short.readSections b).toList.map fun s => (s.name,s.kind,s.flags)

theorem lookup (b : ByteArray) (j : Nat) : (rows b)[j]? = header b j := by
  rw [rows,List.getElem?_map,Array.getElem?_toList]
  rfl

private theorem outputByte (i : Nat) :
    Short.byte PC.file i = PC.whole >>> (8*i) % 256 :=
  (Short.byte_eq _ _).symm.trans (PC.file_bytes i)

attribute [local cbv_eval] outputByte

/-- Include SHT_NULL and the string table. Equality of lists checks the
end of the reader's range as well as every row inside it. -/
theorem decoded : rows PC.own =
    [([],0,0),(letters ".text",1,6),(letters ".data",1,3),
     (letters ".bss",8,3),(letters ".shstrtab",3,0)] := by
  rw [← PC.file_is]
  decide_cbv

noncomputable def retained (i : Nat) : Entry :=
  let a := PC.program.atoms[i]!
  (letters a.data.name,a.data.kind,(Slots.source PC.program a).flags)

theorem count : PC.program.atoms.size = 6 := by kernel_rfl

/-- Original ELF indices, before joining. In particular .rela.text in
a.o shifts the last two indices relative to b.o. -/
theorem origins :
    (PC.program.atoms.toList.map fun a => (a.file,a.data.index)) =
      [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl

private theorem firstByte (i : Nat) :
    Short.byte PC.one i = PC.oneNumber >>> (8*i) % 256 :=
  (Short.byte_eq _ _).symm.trans (PC.one_bytes i)

open LinkShared.Run (two twoNumber two_bytes) in
private theorem secondByte (i : Nat) :
    Short.byte two i = twoNumber >>> (8*i) % 256 :=
  (Short.byte_eq _ _).symm.trans (two_bytes i)

attribute [local cbv_eval] firstByte secondByte

theorem original (i : Nat) (hi : i < PC.program.atoms.size) :
    let a := PC.program.atoms[i]!
    header (input a) a.data.index = some (retained i) := by
  rw [count] at hi
  have cases_ : i ∈ [0,1,2,3,4,5] := List.mem_range.mpr hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases_
  rcases cases_ with rfl | rfl | rfl | rfl | rfl | rfl
  · change header PC.one 1 = some (letters ".text",1,6)
    decide_cbv
  · change header PC.one 3 = some (letters ".data",1,3)
    decide_cbv
  · change header PC.one 4 = some (letters ".bss",8,3)
    decide_cbv
  · change header LinkShared.Run.two 1 = some (letters ".text",1,6)
    decide_cbv
  · change header LinkShared.Run.two 2 = some (letters ".data",1,3)
    decide_cbv
  · change header LinkShared.Run.two 3 = some (letters ".bss",8,3)
    decide_cbv

/-- Test SHF_ALLOC directly, even for an excluded section. -/
def Allocated (b : ByteArray) (j : Nat) : Prop :=
  ∃ t, header b j = some t ∧ t.2.2 &&& 2 ≠ 0

theorem allocated : ∀ j, Allocated PC.own j ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
  intro j
  unfold Allocated
  rw [← lookup,decoded]
  match j with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp

theorem unique {j k : Nat} {s t : Entry} (hj : header PC.own j = some s)
    (hk : header PC.own k = some t) (same : s.1 = t.1) : j = k := by
  have distinct : ((rows PC.own).map Prod.fst).Nodup := by
    rw [decoded]
    decide
  rw [← lookup] at hj hk
  have bound := (List.getElem?_eq_some_iff.mp hj).choose
  apply (List.Nodup.getElem?_inj (by simpa using bound) distinct).mp
  rw [List.getElem?_map,List.getElem?_map,hj,hk,Option.map_some,Option.map_some,same]

/-- Every retained input has exactly one output index with its name.
Conversely every allocated header is accounted for, with its full type
and flags, by a retained atom at that very index. -/
structure Exact (out : ByteArray) : Prop where
  forward : ∀ i < PC.program.atoms.size,
    let a := PC.program.atoms[i]!
    header (input a) a.data.index = some (retained i) ∧
    header out (row i + 1) = some (retained i) ∧ Allocated out (row i + 1) ∧
    ∀ j t, header out j = some t → t.1 = letters a.data.name → j = row i + 1
  reverse : ∀ j t, header out j = some t → t.2.2 &&& 2 ≠ 0 →
    ∃ i < PC.program.atoms.size, j = row i + 1 ∧ t = retained i

theorem returned :
    DriverGnuDomain.Domain PC.files args ∧
    referenceFor (.driver "ld.bfd") PC.files args = some PC.own ∧ Exact PC.own := by
  obtain ⟨domain,out,run,trace⟩ := DriverTracePair.returned
  have eq : out = PC.own := Option.some.inj (run.symm.trans PC.bfd.2.1)
  subst out
  refine ⟨domain,run,?_,?_⟩
  · intro i hi
    have hit : header PC.own (row i + 1) = some (retained i) := trace i hi
    refine ⟨original i hi,hit,(allocated _).mpr ?_,fun _ _ h name => unique h hit name⟩
    unfold row
    omega
  · intro j t hit alloc
    have range := (allocated j).mp ⟨t,hit,alloc⟩
    have small : j - 1 < PC.program.atoms.size := by rw [count]; omega
    have index : j = row (j - 1) + 1 := by unfold row; omega
    refine ⟨j-1,small,index,Option.some.inj (hit.symm.trans ?_)⟩
    have step := trace (j-1) small
    rw [← index] at step
    exact step

/-- The shift by one skips SHT_NULL. Each output row has exactly the
two listed pieces, even when their contributions have size zero. -/
theorem layout (j : Nat) :
    Allocated PC.own j ↔
      ∃ k < PC.image.layout.sections.size,
        let s := PC.image.layout.sections[k]!
        j = k + 1 ∧ header PC.own j = some (letters s.name,s.kind,s.flags) ∧
        s.pieces.toList.map Prod.fst = [k,k+3] := by
  have size : PC.image.layout.sections.size = 3 := by kernel_rfl
  rw [allocated]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,by omega,rfl,DriverTracePair.directory.2.1,by kernel_rfl⟩
    · exact ⟨1,by omega,rfl,DriverTracePair.directory.2.2.1,by kernel_rfl⟩
    · exact ⟨2,by omega,rfl,DriverTracePair.directory.2.2.2,by kernel_rfl⟩
  · rintro ⟨k,hk,eq,_,_⟩
    omega

/-- The two writable headers have equal flags but distinct indices.
Even the zero-sized BSS contributions need their own shared row. -/
theorem shared :
    row 2 + 1 = 3 ∧ row 5 + 1 = 3 ∧
    header PC.own 3 = some (retained 2) ∧ header PC.own 3 = some (retained 5) ∧
    header PC.own 2 ≠ some (retained 5) ∧ ¬ Allocated PC.own 4 := by
  have bss := returned.2.2.forward 5 (by rw [count]; decide)
  refine ⟨rfl,rfl,(returned.2.2.forward 2 (by rw [count]; decide)).2.1,bss.2.1,?_,?_⟩
  · intro h
    exact absurd (bss.2.2.2 2 _ h rfl) (by decide)
  · rw [allocated]
    decide

#print axioms returned
#print axioms shared
end LinkReference.Equivalence.DriverPairDirectory
