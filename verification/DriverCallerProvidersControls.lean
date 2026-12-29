import DriverCallerProviders

/-! Controls on the actual two decoded files, including the case where
the report has no live relocation. -/
namespace LinkReference.Equivalence.DriverCallerProviders
open DriverBindOrdinary.Pair (chosen)
open DriverPositiveExample.PC (first program)
open Relr.Elf.Objects (FileInfo)
set_option maxRecDepth 100000

theorem positive :
    ∃ infos, Decoded buffers infos ∧ Provider infos "_start" 0 ∧ Provider infos "f" 1 ∧
      (infos 0).symbols[DriverHomePair.pc32.symbol]? = some demand ∧
      (infos 1).symbols[1]? = some target := by
  obtain ⟨infos,h⟩ := available
  refine ⟨infos,h,h.entry,h.pc32,?_,?_⟩
  · rw [← Array.getElem?_toList,(h.rows (a := 0) (by rw [size]; decide)).2.2]; rfl
  · rw [← Array.getElem?_toList,(h.rows (a := 1) (by rw [size]; decide)).2.2]; rfl

variable {infos : Nat → FileInfo}

theorem wrongSource (h : Decoded buffers infos) :
    ¬ Provider infos "f" 0 ∧ ¬ Provider infos "_start" 1 ∧
    ¬ DriverStrongHome.Strong chosen.files "f" 0 DriverHomePair.pc32.symbol := by
  exact ⟨fun p => (by cases (h.pc32.unique _ _ p.strong).1),
    fun p => (by cases (h.entry.unique _ _ p.strong).1),
    fun p => (by cases (h.pc32.unique _ _ p).1)⟩

theorem wrongFiles (h : Decoded buffers infos) :
    ¬ Decoded [LinkShared.second,first] infos ∧
    ¬ Decoded [LinkShared.second,LinkShared.second] infos ∧ ¬ Decoded [first] infos := by
  have l : 0 < chosen.files.size := by rw [size]; decide
  have r : 1 < chosen.files.size := by rw [size]; decide
  have mismatch (b : ByteArray) (bad : Decoded [LinkShared.second,b] infos) : False := by
    obtain ⟨_,pos,read⟩ := bad 0 l
    obtain ⟨_,pos',original⟩ := h 1 r
    cases pos
    cases pos'
    have eq := congrArg (fun f : FileInfo => f.symbols.size) (Except.ok.inj (read.symm.trans original))
    change (infos 0).symbols.size = (infos 1).symbols.size at eq
    rw [← Array.length_toList,← Array.length_toList,(h.rows l).2.2,(h.rows r).2.2] at eq
    cases eq
  refine ⟨mismatch _,mismatch _,fun bad => ?_⟩
  obtain ⟨_,pos,_⟩ := bad 1 r
  cases pos

theorem deadUse (h : Decoded buffers infos) (other : SystemLink.Stages.Chosen)
    (dead : other.keeps program (0,1) = false) :
    (∀ k ∈ other.used program, program.link.name k ≠ CoreLink.ofLetters demand.name) ∧
      Provider infos (CoreLink.ofLetters demand.name) 1 := by
  refine ⟨?_,h.pc32⟩
  rw [DriverHomePair.used,dead,ite_eq_right Bool.false_ne_true]
  intro k mem
  obtain rfl := List.mem_singleton.mp mem
  rw [show program.link.name DriverHomePair.entry = "_start" by kernel_rfl]
  decide +kernel

#print axioms positive
#print axioms wrongSource
#print axioms wrongFiles
#print axioms deadUse
end LinkReference.Equivalence.DriverCallerProviders
