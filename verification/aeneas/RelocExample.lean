import PeRelocDebug
import PeRelocDiscarded
import PeRelocThunk
import PeFieldMeant

/-! Fields of an x64 program, for which the assumptions about the full writers hold. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field
open PeLink PeLink.Meaning PeLink.Reloc PeField PeRelocApply PeRelocWhole
open LinkBytes (bytes)
namespace RelocExample

/-- An address of 64 bits at byte 8 of a section at 0x2000, for a variable at 0x3010 in a section at 0x3000 with the number 2. -/
def pointer : RelocInput := ⟨false,0x8664#u16,8#usize,1#u16,0x3010#u64,some 0x10#u64,some 2#u16,0x2008#u64,0x400000#u64⟩
def file : Slice Std.U8 := .from (List.replicate 16 0#u8) (by simp; scalar_tac)

theorem laid : Laid pointer := ⟨by decide,by decide,fun _ => by decide,fun n h => by cases h; decide⟩

theorem edits {a b : Slice Std.U8} {p n v : Nat} {r} {f : Nat → Option Nat} (h : Edited a b p n r f) (is : (if p+n ≤ a.val.length then f (word a.val p n) else none) = some v) :
    r = .Ok () ∧ word b.val p n = v := by
  unfold Edited at h
  rw [is] at h
  exact ⟨h.1,h.2.value⟩

theorem empty : (alloc.vec.Vec.new (Std.U64 × Std.U16)).val.length < Std.Usize.max := by simp; scalar_tac

/-- The field gets the address, and the list its place. -/
theorem written : ∃ after moved, bald_pe_reloc_field.apply file pointer (alloc.vec.Vec.new _) = ok (.Ok (),after,moved) ∧
    word after.val 8 8 = 0x403010 ∧ moved.val = [(0x2008#u64,10#u16)] := by
  obtain ⟨r,after,moved,run,is⟩ := apply_follows file pointer (alloc.vec.Vec.new _) laid empty
  have rule : entry .microsoft (machine pointer) pointer.rtype.val = .rule ⟨.address,.bytes 8 .wrap⟩ := by with_unfolding_all rfl
  have good : r = .Ok () := by
    unfold Follows at is
    rw [rule] at is
    exact (edits (v := 0x403010) is.1 (by with_unfolding_all rfl)).1
  subst good
  have fills := apply_fills laid empty run
  rw [rule] at fills
  obtain ⟨_,⟨v,value,stored⟩,moves⟩ := fills
  have value : Except.ok v = .ok 0x403010 := value.symm.trans (by with_unfolding_all rfl)
  cases value
  exact ⟨after,moved,run,stored.value,moves.trans (by with_unfolding_all rfl)⟩

/-- A field of 32 bits can't hold the address, so nothing changes. -/
def far : RelocInput := {pointer with rtype := 2#u16, image_base := 0x140000000#u64}
theorem kept : ∃ e, bald_pe_reloc_field.apply file far (alloc.vec.Vec.new _) = ok (.Err e,file,alloc.vec.Vec.new _) := by
  have laid : Laid far := ⟨by decide,by decide,fun _ => by decide,fun n h => by cases h; decide⟩
  obtain ⟨r,after,moved,run,is⟩ := apply_follows file far (alloc.vec.Vec.new _) laid empty
  cases r with
  | Err e =>
    obtain ⟨rfl,rfl⟩ := apply_keeps laid empty run
    exact ⟨e,run⟩
  | Ok u =>
    have fills := apply_fills laid empty run
    rw [show entry .microsoft (machine far) far.rtype.val = .rule ⟨.address,.bytes 4 .either⟩ from by with_unfolding_all rfl] at fills
    obtain ⟨_,⟨v,value,_⟩,_⟩ := fills
    cases value.symm.trans (show _ = Except.error _ from by with_unfolding_all rfl)

/-- A call to a weak name that nothing defines, whose address in GNU ld is zero. -/
def call : RelocInput := ⟨true,0x8664#u16,8#usize,4#u16,0#u64,none,none,0x2008#u64,0x400000#u64⟩
theorem cut : ∃ after, forced.write_null_call file call = ok (.Ok (),after) ∧ word after.val 8 4 = 0xffbfdff4 := by
  obtain ⟨r,after,run,is⟩ := PeRelocForced.write_null_call file call rfl rfl
  obtain ⟨rfl,_⟩ := edits (v := 0xffbfdff4) is (by with_unfolding_all rfl)
  obtain ⟨_,⟨v,value,stored⟩,_⟩ := null_fills rfl rfl (alloc.vec.Vec.new _) run
  cases value.symm.trans (show _ = Except.ok 0xffbfdff4 from by with_unfolding_all rfl)
  exact ⟨after,run,stored.value⟩

/-- A narrow field by GNU as: 8 bits with the distance from behind it. -/
def short : RelocInput := {pointer with rtype := 0x12#u16, target_rva := 0x2030#u64, target_section_offset := some 0x30#u64}
theorem narrow : ∃ after moved, gnu.apply file short (alloc.vec.Vec.new _) false = ok (.Ok true,after,moved) ∧ word after.val 8 1 = 0x24 ∧ moved.val = [] := by
  obtain ⟨o,r,after,moved,form,run,is⟩ := PeRelocGnu.gnu_follows file short (alloc.vec.Vec.new _) false empty (.inl rfl)
  have known : gnu.form short.rtype (decide (short.machine.val = 0x14c)) = ok (some (1#usize,true)) := by with_unfolding_all rfl
  obtain rfl : some (1#usize,true) = o := by simpa using known.symm.trans form
  obtain ⟨r',rfl,list,edit⟩ := is
  obtain ⟨rfl,_⟩ := edits (v := 0x24) edit (by with_unfolding_all rfl)
  have fills := gnu_fills empty (.inl rfl) run
  rw [show entry .gnu (machine short) short.rtype.val = .rule ⟨.relative 4,.bytes 1 .signed⟩ from by with_unfolding_all rfl] at fills
  obtain ⟨_,⟨v,value,stored⟩,moves⟩ := fills
  cases value.symm.trans (show _ = Except.ok 0x24 from by with_unfolding_all rfl)
  exact ⟨after,moved,run,stored.value,moves⟩

/-- What debug information has for the same variable: its offset, its section and its address. -/
theorem debugged (k : debug.Kind) : ∃ after, debug.apply file k pointer = ok (.Ok (),after) ∧
    match k with | .Offset => word after.val 8 4 = 0x10 | .Number => word after.val 8 2 = 2 | .Rva => word after.val 8 4 = 0x3010 := by
  obtain ⟨r,after,run,is⟩ := PeRelocDebug.apply_debug file k pointer laid nofun
  cases k with
  | Offset =>
    obtain ⟨rfl,wrote⟩ := edits (v := 0x10) (by rw [ite_eq_right (by simp [pointer])] at is; exact is) (by with_unfolding_all rfl)
    exact ⟨after,run,wrote⟩
  | Number =>
    obtain ⟨rfl,wrote⟩ := edits (v := 2) is (by with_unfolding_all rfl)
    exact ⟨after,run,wrote⟩
  | Rva =>
    obtain ⟨rfl,wrote⟩ := edits (v := 0x3010) is (by with_unfolding_all rfl)
    exact ⟨after,run,wrote⟩

theorem kinds : ∃ k, debug.kind 0x8664#u16 11#u16 = ok k ∧ ∀ k', k = some k' → .rule ⟨.sectionOffset,.bytes 4 .either⟩ = PeRelocDebug.wanted false k' := by
  obtain ⟨k,run,is⟩ := PeRelocDebug.kind_entry {pointer with rtype := 11#u16} (.inl rfl)
  exact ⟨k,run,is⟩

theorem same : PeRelocRule.new ⟨.offset,.bytes 4 .wrap⟩ (place pointer) (PeRelocApply.target pointer) 0 = some 0x3010 :=
  PeRelocDebug.rva_same pointer rfl 0 0x3010 (by with_unfolding_all rfl)

theorem wide : ∃ w, _root_.bald_pe_reloc_field.bald_pe_output_field.discarded.width 0x8664#u16 1#u16 = ok w ∧ ∀ n, w = some n → n.val = 8 := by
  obtain ⟨w,run,is⟩ := PeRelocDiscarded.width_entry pointer (.inl rfl)
  refine ⟨w,run,fun n h => ?_⟩
  exact (Option.some.inj (show some 8 = some n.val from is n h)).symm

/-- `tbz` reaches 32 KiB, so not this far. -/
theorem reach : arm64.branch_offset_fits 32768#i64 16#u32 = ok false :=
  (PeRelocThunk.branch_offset_fits 32768#i64 16#u32 (l := 5) (n := 14) (.inr (.inr ⟨rfl,rfl,rfl⟩))).trans (by with_unfolding_all rfl)

/-! The same address in the claim. -/

def link : Link := {(default : Link) with options := {job := {(default : PeLink.Link.Job) with style := .microsoft, machine := some .x64}}}
def out : Output where
  bytes := ⟨#[]⟩
  view := {(default : View) with machine := .x64, base := 0x400000}
  relocations := {}
  imports := {}
  rows := {}
  functions := {}
  handlers := []
  resources := []
def fixup : Fixup := ⟨8,1,0,0⟩

/-- **The field holds what the claim asks for**, and the loader hears of it. -/
theorem claimed : ∃ after moved, bald_pe_reloc_field.apply file pointer (alloc.vec.Vec.new _) = ok (.Ok (),after,moved) ∧
    (∃ v, CoreLink.Patch.Put (bytes file.val) (bytes after.val) 8 8 v ∧ Computed link out {} 0 0x2000 fixup (.address 0x3010) 0 v) ∧
    moved.val = [(0x2008#u64,10#u16)] := by
  obtain ⟨after,moved,run,_⟩ := written
  have fills := apply_fills laid empty run
  rw [show entry .microsoft (machine pointer) pointer.rtype.val = .rule ⟨.address,.bytes 8 .wrap⟩ from by with_unfolding_all rfl] at fills
  have for_ : PeFieldMeant.For link out {} 0 0x2000 fixup (.address 0x3010) pointer := {
    base := rfl, site := rfl, field := rfl, kind := rfl, machine := by with_unfolding_all rfl, addend := rfl, goal := rfl, fixed := rfl, small := by decide
    home := fun rule is counts => by cases is; cases counts}
  obtain ⟨v,put,is⟩ := PeFieldMeant.computed for_ (own := ⟨.address,.bytes 8 .wrap⟩) rfl (.inl rfl) fills
  exact ⟨after,moved,run,⟨v,put,is⟩,(PeFieldMeant.moves for_ fills).trans (by with_unfolding_all rfl)⟩

#print axioms claimed
#print axioms written
#print axioms kept
#print axioms cut
#print axioms narrow
#print axioms debugged
#print axioms kinds
#print axioms same
#print axioms wide
#print axioms reach
end RelocExample
