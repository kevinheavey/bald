import LinkReferenceDynamicLibcProofs

/-! For every converted LEA, read the resulting MOV instruction from
the executable and follow the load to a resolved pointer. -/
namespace LinkReference.Dynamic.Libc
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

theorem importedAddress {x : Image} {b src : ByteArray} (c : Certificate x b)
    {s : Objects.Section} {row base sym : Nat} {a : Access}
    (input : Lea.read src s row base sym = .ok a) (mem : a ∈ x.fixups.indirect)
    (bias : Nat) {scope} (ok : applies scope c.obj.mem c.obj.rs)
    {schedule} (pm : List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower)) :
    let off := number src row 8
    let q := s.start+off
    let p := addr x.layout.spots ".text"+base+off
    let slot := x.fixups.target x.layout.spots a
    bytes src (q-2) = 0x8d ∧
    Relr.Store.read (bytes b) (p-3) 3 = [bytes src (q-3),0x8b,bytes src (q-1)] ∧
    rip (bias+(p+4)) (number b p 4) = bias+slot ∧
    ∃ r v, c.obj.symbols[sym]? = some r ∧ ResolvedWith false scope r v ∧
      peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) slot = v % 2^64 := by
  unfold Lea.read at input
  dsimp only at input
  split at input
  · rename_i check
    have h := Except.ok.inj input
    subst a
    obtain ⟨code,field,r,rowEq,_,read⟩ := indirectAccess c mem bias
    obtain ⟨v,found,value⟩ := read _ ok _ pm
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    dsimp only
    rw [Nat.add_assoc _ base _]
    exact ⟨check.1.2,code.1,field,r,v,rowEq,found,value⟩
  · contradiction

end LinkReference.Dynamic.Libc
