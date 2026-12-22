import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamicLibc

namespace LinkReference.Dynamic.Libc
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

variable {b : ByteArray}

/-- Starting at the physical ELF entry point at any load bias, the
RIP-relative LEA names the published main, and the call reaches the
first PLT entry. Row one is the versioned undefined function. -/
theorem startupAt {j : Job} {m : Map} {main : Nat} {needed : List Name}
    {raw : List DynSym} {v : Relr.Dynamic.Versions}
    (entry : EntryAt j m main b needed raw v) (calls : Calls j m b) (bias : Nat) :
    let pc := number b 24 8
    rip (bias+(pc+mainPC)) (number b (pc+prologue.length) 4) = bias+main ∧
    raw[j.imports.length+1]? = some ⟨ascii "main",0x12,0,index m ".text",main⟩ ∧
    rip (bias+(pc+call.offset+4)) (number b (pc+call.offset) 4) =
      bias+entryPC (bases m) 0 j.ibt ∧
    j.jumps[0]? = some 1 ∧
    raw[1]? = some ⟨start.name,0x12,0,0,0⟩ ∧
    v.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some soname⟩) := by
  obtain ⟨pc,_,fit,lea,_,_,member,first,_,sym,ver,symbol⟩ := entry
  obtain ⟨reach,branch⟩ := calls.2.2 call member
  have idx : j.jumps.idxOf call.sym = 0 := by
    change j.jumps.idxOf 1 = 0
    cases h : j.jumps with
    | nil => simp [h] at first
    | cons n ns =>
      simp [h] at first
      simp [first]
  simp only [pc,lea,branch]
  refine ⟨displacement fit bias,symbol,?_,first,sym,ver⟩
  have landing := displacement reach bias
  simp only [dest,idx,nextPC] at landing ⊢
  exact landing

end LinkReference.Dynamic.Libc
