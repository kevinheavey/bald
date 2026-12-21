import LinkReferenceDynamicLibc

namespace LinkReference.Dynamic.Libc
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

variable {x : Image} {b : ByteArray}

theorem linked (ok : link x = .ok b) :
    (plan x.job).Present b ∧ ∃ c, audit x b = .ok c ∧ Entry x b c.obj := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨built made,c,read,c.entry⟩
  · contradiction

/-- Starting at the physical ELF entry point at any load bias, the
RIP-relative LEA names the published main, and the call reaches the
first PLT entry. Row one is the versioned undefined function. -/
theorem startup (c : Certificate x b) (bias : Nat) :
    let pc := number b 24 8
    let m := (plan x.job).spots
    rip (bias+(pc+mainPC)) (number b (pc+prologue.length) 4) = bias+x.main ∧
    c.obj.raw[x.job.imports.length+1]? = some ⟨ascii "main",0x12,0,index m ".text",x.main⟩ ∧
    rip (bias+(pc+call.offset+4)) (number b (pc+call.offset) 4) =
      bias+entryPC (bases m) 0 false ∧
    x.job.jumps[0]? = some 1 ∧
    c.obj.raw[1]? = some ⟨start.name,0x12,0,0,0⟩ ∧
    c.obj.vers.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some soname⟩) := by
  obtain ⟨pc,_,fit,lea,_,_,member,first,_,sym,ver,main⟩ := c.entry
  obtain ⟨reach,branch⟩ := c.calls.2.2 call member
  have idx : x.job.jumps.idxOf call.sym = 0 := by
    change x.job.jumps.idxOf 1 = 0
    cases h : x.job.jumps with
    | nil => simp [h] at first
    | cons n ns =>
      simp [h] at first
      simp [first]
  simp only [pc,lea,branch]
  refine ⟨displacement fit bias,main,?_,first,sym,ver⟩
  have landing := displacement reach bias
  simp only [dest,idx,nextPC] at landing ⊢
  exact landing

/-- The call's relocation names symbol one. In the cold state PLT0
passes the image cookie and ordinal zero to the resolver. In the hot
state this same entry jumps to the address cached by the loader. -/
theorem firstSlot (c : Certificate x b) (bias : Nat) (mem : Nat → Nat) (stack : List Nat) :
    let v := bases (plan x.job).spots
    let target := mem (bias+slot v 0)
    Relr.Store.read (bytes b) v.rel 24 = Relr.serialize 8 false [slot v 0,2^32+7,0] ∧
    dispatch (atFile v (bytes b) 0 false) bias (bias+entryPC v 0 false) false mem stack =
      if target == bias+landing v 0 false then
        some (mem (bias+v.got+16),mem (bias+v.got+8)::0::stack)
      else some (target,stack) := by
  have row := (startup c bias).2.2.2.1
  have h := c.calls.1 (by intro h; simp [h] at row)
  exact dispatch_exact ⟨h.1,by simp,h.2.1,h.2.2⟩ c.calls.2.1 row bias mem stack

/-- Read the rebased instruction field from the final executable,
including fields adjacent to PLT patches. -/
theorem internal (c : Certificate x b) {f : LinkLayout.Field} (mem : f ∈ x.fields) :
    LinkLayout.loaded (x.physical b) f = (↑f.target + f.addend) % LinkLayout.modulus :=
  LinkLayout.loaded_ok c.valid mem

end LinkReference.Dynamic.Libc
