import MachoSelectorStub

/-! Stubs in a buffer of 40 zeros, for code at 0x1000 and cells at 0x8000. -/
open Aeneas Aeneas.Std Result bald_macho_stubs
open MachoBytes (raw splice)
namespace MachoStubExample

def out : Slice Std.U8 := .from (List.replicate 40 0#u8) (by simp; scalar_tac)
theorem long : out.val.length = 40 := by simp [out,Slice.from_val]

/-- `adrp x16, 0x8000; ldr x16, [x16]; br x16` goes to offset 4. -/
theorem stub : ∃ after, encode_stub out .Arm64 4#usize 0x1000#u64 0x8000#u64 = ok (some (),after) ∧ raw after.val =
    splice (raw out.val) 4 ([0xf0000030,0xf9400210,0xd61f0200].flatMap (MachoLink.Tables.le 4)) := by
  obtain ⟨r,after,run,held⟩ := MachoStubTable.import_arm64 out 4#usize 0x1000#u64 0x8000#u64 (by rw [long]; decide) (by decide) (by decide) (by decide)
  rw [show MachoLink.Tables.stub .arm64 _ _ = .ok ([0xf0000030,0xf9400210,0xd61f0200].flatMap (MachoLink.Tables.le 4)) from rfl] at held
  exact ⟨after,by rw [run,held.1],held.2⟩

/-- The two stubs of a selector: the one with the dispatcher's cell, and the one that branches to the dispatcher. -/
theorem selectors :
    (∃ after, write_objc_stub out 8#usize 0x1000#u64 0x8000#u64 0x8008#u64 = ok after ∧ raw after.val =
      splice (raw out.val) 8 ([0xf0000021,0xf9400021,0xf0000030,0xf9400610,0xd61f0200,0xd4200020,0xd4200020,0xd4200020].flatMap (MachoLink.Tables.le 4))) ∧
    ∃ after, encode_objc_stub_small out 4#usize 0x1000#u64 0x8000#u64 0x2000#u64 = ok (.Ok (),after) ∧ raw after.val =
      splice (raw out.val) 4 ([0xf0000021,0xf9400021,0x140003fe].flatMap (MachoLink.Tables.le 4)) := by
  obtain ⟨after,a,b,c,d,run,is,a_,b_,c_,d_⟩ := MachoSelectorStub.selector_arm64 out 8#usize 0x1000#u64 0x8000#u64 0x8008#u64 (by rw [long]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r,after',run',held⟩ := MachoSelectorStub.selector_small out 4#usize 0x1000#u64 0x8000#u64 0x2000#u64 (by rw [long]; decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [show MachoSelectorStub.compact _ _ _ = .ok [0xf0000021,0xf9400021,0x140003fe] from rfl] at held
  refine ⟨⟨after,run,?_⟩,after',by rw [run',held.1],held.2⟩
  obtain rfl := a_ 0xf0000021 rfl
  obtain rfl := c_ 0xf0000030 rfl
  obtain rfl : 0xf9400021 = b := Except.ok.inj ((show _ = _ from rfl : _ = Except.ok 0xf9400021).symm.trans b_)
  obtain rfl : 0xf9400610 = d := Except.ok.inj ((show _ = _ from rfl : _ = Except.ok 0xf9400610).symm.trans d_)
  exact is

#print axioms stub
#print axioms selectors

end MachoStubExample
