import IpltTable
import FileRows
import Straight

/-! The words of `.igot` and the relocations with which the loader fills them (`Igot`). The writer of the stubs and those of the relocations all ask here. With such a relocation in the
file, a stub that jumps through its word runs the function that the resolver of the word chooses. -/
open Aeneas Aeneas.Std Result bald_iplt_table
namespace IpltRecords

theorem slot_exact (g : Igot) (i : Std.Usize) (room : g.address.val+i.val*g.word.val < 2^64) : ∃ a, g.slot i = ok a ∧ a.val = g.address.val+i.val*g.word.val := by
  have small : i.val < 2^64 := by
    have := i.hBounds
    rcases System.Platform.numBits_eq with bits | bits <;> simp only [UScalarTy.numBits,bits] at this <;> omega
  have cast_ : (UScalar.cast .U64 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  obtain ⟨n,run,wrap,is⟩ := Straight.times64 (UScalar.cast .U64 i) g.word (by rw [cast_]; scalar_tac)
  rw [cast_] at is
  obtain ⟨a,add,wrap',sum⟩ := Straight.plus64 g.address n (by rw [is]; scalar_tac)
  refine ⟨a,?_,by rw [sum,is]⟩
  have both := And.intro run wrap
  have both' := And.intro add wrap'
  simp only [Igot.slot,lift,bind_ok,both,both']

/-- **The relocation is for the same word**, has the type alone in its other field, and gives the address of the resolver. -/
theorem record_exact (g : Igot) (i : Std.Usize) (kind : Std.U32) (resolver : Std.U64) (room : g.address.val+i.val*g.word.val < 2^64) :
    ∃ r a, g.record i kind resolver = ok r ∧ g.slot i = ok a ∧ r.r_offset = a ∧ r.r_info.val = kind.val ∧ (r.r_addend.val % 2^64).toNat = resolver.val := by
  obtain ⟨a,run,_⟩ := slot_exact g i room
  refine ⟨⟨a,core.convert.num.FromU64U32.from kind,UScalar.hcast .I64 resolver⟩,a,?_,run,rfl,by simp,?_⟩
  · simp only [Igot.record,run,lift,bind_ok]
  · have small : resolver.val < 2^64 := resolver.hBounds
    have same : (UScalar.hcast .I64 resolver : Std.I64).val = Int.bmod resolver.val (2^64) := by simp [UScalar.hcast_val_eq]
    have wrapped : Int.bmod resolver.val (2^64) % ((2^64 : Nat) : Int) = resolver.val % ((2^64 : Nat) : Int) := Int.bmod_emod
    show ((UScalar.hcast .I64 resolver : Std.I64).val % 2^64).toNat = _
    rw [same]
    omega

open SystemLink SystemLink.Meaning in
/-- **A call to a stub runs the indirect function** whose resolver Bald gives to `record`, if the stub jumps through the same word (`IpltJump.entered`), the file has the relocation and no library
can fill the word. -/
theorem runs {c : Case} {g : Igot} {i : Std.Usize} {resolver a : Std.U64} {r : bald_elf_abi.Rela} (run : g.record i 37#u32 resolver = ok r) (slot : g.slot i = ok a)
    (room : g.address.val+i.val*g.word.val < 2^64) (machine : c.view.machine = .x86) {at_ : Nat} {seen : Bool} (entry : c.entry at_ seen = some a.val)
    (listed : c.view.sites[r.r_offset.val]? = some ⟨r.r_offset.val,r.r_info.val % 2^32,r.r_info.val / 2^32,(r.r_addend.val % 2^64).toNat⟩) {k : Key} {f n off : Nat}
    (indirect : c.indirect k = true) (place : c.place k = .inside f n off) (home : c.home (f,n) off = some resolver.val) (own : c.foreign a.val = true) : c.calls at_ k seen = true := by
  obtain ⟨r',a',run',slot',same,info,addend⟩ := record_exact g i 37#u32 resolver room
  obtain rfl : r = r' := by simpa using run.symm.trans run'
  obtain rfl : a = a' := by simpa using slot.symm.trans slot'
  subst same
  rw [info,addend] at listed
  exact FileRows.calls_resolver machine entry listed (by rfl) indirect place home own

#print axioms slot_exact
#print axioms record_exact
#print axioms runs
end IpltRecords
