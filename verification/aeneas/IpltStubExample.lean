import PltCalls
import ThreadFile
open Aeneas Aeneas.Std Result bald_x86_retpoline
/-! The stub that Bald writes at 512 for the word at 0x12d8 is the one of the library in `ThreadFile`. -/
namespace IpltStubExample

/-- The bytes of the stub. -/
def stub_ : List Nat := [0xff,0x25,0xd2,0x10,0,0] ++ List.replicate 10 0x90

theorem made : ∃ b, x86_64_iplt_jump false 512#u64 0x12d8#u64 = ok b ∧ b.val.map (·.val) = stub_ := by
  obtain ⟨b,d,run,dist,all⟩ := IpltJump.jump_exact false 512#u64 0x12d8#u64 (by decide)
  obtain rfl : d = 4306#u32 := UScalar.eq_of_val_eq (dist.trans (by decide))
  exact ⟨b,run,by rw [all]; decide +kernel⟩

section
open ThreadFile SystemLink SystemLink.Meaning

/-- **The file has this stub, and a call to it runs `g`.** -/
theorem stub_calls : ∃ f, File.open bytes none = .ok f ∧ (case f).calls 512 3 false = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  have r := reads own all
  obtain ⟨b,run,is⟩ := made
  obtain ⟨i1,i2,i3⟩ := ThreadFile.indirect (f := f)
  refine ⟨f,opened,PltCalls.stub (seen := false) run (by decide) (show _ ∧ _ ∧ _ by decide) ?_ nofun r.machine (listed r (e := ⟨0x12d8,37,0,534⟩) (by decide)) i1 i2 i3 foreign⟩
  have whole : (case f).constant 512 16 5 = true := by
    unfold Case.constant File.still
    rw [r.allows,r.closed,show (case f).file.view.writes (case f).file.bytes = _ from r.writes]
    decide
  rw [is]
  refine ⟨⟨512,fun k n some_ fits => FileRows.near_part r.stub some_ fits,fun k lt => ?_⟩,fun k n some_ fits => FileRows.constant_part whole some_ fits⟩
  rw [show (case f).bytes = bytes from own]
  exact (by decide +kernel : ∀ k (h : k < stub_.length), Relr.Elf.bytes bytes (512+k) = stub_[k]) k lt
end

/-! ## The same stub in memory, 0x5000 above its address in the file -/

open Short

def inputs : Inputs := #[{ (default : Object) with sections := #[default,⟨[],1,3,0,16,0,0,8,0⟩] }]

/-- The program has 16 bytes of data behind the word. -/
def layout : Layout := ⟨[(0,1)],fun _ _ i => 0x62e0+i,fun _ _ _ => false,[],fun _ => 0,fun _ => none,fun _ => [],fun _ => 0,[],fun _ => none,fun _ _ => 0,fun _ _ _ => none⟩

/-- The word holds what the resolver at 0x5216 has returned. -/
def memory : Memory := fun a => if 0x5200 ≤ a ∧ a < 0x5210 then (stub_[a-0x5200]?).map .byte else if 0x62d8 ≤ a ∧ a < 0x62e0 then some (.chosen 0x5216 (a-0x62d8)) else none

theorem stub_jumps : layout.Jumps inputs memory 0x5200 (.chosen 0x5216) := by
  obtain ⟨b,run,is⟩ := made
  refine IpltJump.jumps (bias := 0x5000) run (by decide) (by decide) (by decide) (fun i lt => ?_) (by decide +kernel) (by unfold Layout.Quiet; decide +kernel)
  have at_ : stub_[i]? = some b.val[i].val := by rw [← is,List.getElem?_map,List.getElem?_eq_getElem lt]; rfl
  have small : i < 16 := by simpa using lt
  show (if 0x5200 ≤ 0x5200+i ∧ 0x5200+i < 0x5210 then (stub_[0x5200+i-0x5200]?).map Cell.byte else _) = _
  rw [ite_eq_left (by omega),show 0x5200+i-0x5200 = i by omega,at_]; rfl

#print axioms stub_calls
#print axioms stub_jumps
end IpltStubExample
