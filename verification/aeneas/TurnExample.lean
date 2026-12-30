import PeOffsetsTurn

/-! Three contributions to two output sections that alternate. The second begins an import table of GNU mode. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_offsets PartialLoop
open bald_pe_write_plan (OutSec)
open OffsetRuns PeOffsets PeLink.Meaning PeOffsetsTurn
namespace TurnExample

def row (out : Std.U32) : Row := (⟨0#u32,out⟩,out,0#u64)
def sec (align size : Std.U64) : OutSec := ⟨none,alloc.vec.Vec.new _,0#u32,align,size,0#u64,0#u64,false,none⟩

def rows : Slice Row := .from [row 1#u32,row 0#u32,row 1#u32] (by simp; scalar_tac)
def needs : Slice Needs := .from [⟨0#u8,0#u8,true,0#u32,3#u64⟩,⟨2#u8,1#u8,true,0#u32,2#u64⟩,⟨4#u8,0#u8,true,0#u32,2#u64⟩] (by simp; scalar_tac)
def sections_ : Slice OutSec := .from [sec 1#u64 1#u64,sec 4#u64 8#u64] (by simp; scalar_tac)

/-- Every contribution may start where its section ends. -/
def atEnd : core.ops.function.FnMut Unit (Std.Usize × bald_pe_write_types.OutputSectionId × Std.U64) Std.U64 := ⟨⟨fun _ x => ok x.2.2⟩,fun _ x => ok (x.2.2,())⟩

theorem given : Gives (offsets_in_turn atEnd rows needs sections_ 8#u64 ()) fun r => Turns 0 rows.val needs.val sections_.val r.1.val r.2.val := by
  refine in_turn atEnd rows needs sections_ 8#u64 () 0 (fun t i o e r h => ?_) ⟨3,by decide,rfl⟩ (by simp [needs]) ?_ ?_
  · obtain rfl : (e,()) = r := by simpa [atEnd] using h
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · simp only [sections_,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨⟨0,by decide,rfl⟩,⟨2,by decide,rfl⟩⟩
  · simp [sections_,needs,sec,cost,piece,Piece.most]

private theorem first_ : out (row 0#u32) = 0 := by simp [out,row]
private theorem second_ : out (row 1#u32) = 1 := by simp [out,row]

/-- The offsets are 8, 8 and 16. -/
theorem turns : Turns 0 rows.val needs.val sections_.val [8#u64,8#u64,16#u64] [sec 8#u64 10#u64,sec 16#u64 18#u64] := by
  have put : ∀ (n : Needs) (a s b t v : Std.U64), s.val ≤ v.val → 2^n.align.val ∣ v.val → t.val = v.val+n.reserved.val → a.val ∣ b.val → 2^n.align.val ∣ b.val → (∃ k < 64, b.val = 2^k) →
      (n.group.val = 0 → v.val = (piece n).at_ s.val) → Put 0 n (sec a s) (sec b t) v := fun n a s b t v h1 h2 h3 h4 h5 h6 h7 => ⟨h1,h2,h3,h4,h5,h6,fun _ => h7⟩
  exact .cons (os := sec 4#u64 8#u64) (os' := sec 4#u64 11#u64) (by rw [second_]; rfl) (put _ _ _ _ _ _ (by decide) (by decide) rfl (by decide) (by decide) ⟨2,by decide,rfl⟩ (by decide))
    (.cons (os := sec 1#u64 1#u64) (os' := sec 8#u64 10#u64) (by rw [first_,second_]; rfl) (put _ _ _ _ _ _ (by decide) (by decide) rfl (by decide) (by decide) ⟨3,by decide,rfl⟩ (by decide))
    (.cons (os := sec 4#u64 11#u64) (os' := sec 16#u64 18#u64) (by rw [first_,second_]; rfl) (put _ _ _ _ _ _ (by decide) (by decide) rfl (by decide) (by decide) ⟨4,by decide,rfl⟩ (by decide)) (by rw [first_,second_]; exact .nil)))

def need : Key → Need
  | .part 0 0 => ⟨3,1,false⟩
  | .part 0 1 => ⟨2,4,false⟩
  | .part 0 2 => ⟨2,16,false⟩
  | _ => ⟨0,1,false⟩

/-- Nothing is there at first but what the sizes say. -/
theorem stepped : ∃ z, Packed.Steps need ⟨sections sections_.val,fun _ => none⟩ z ∧ z.spot (.part 0 0) = some (1,8) ∧ z.spot (.part 0 1) = some (0,8) ∧ z.spot (.part 0 2) = some (1,16) := by
  obtain ⟨z,steps,_,own,_⟩ := turns.steps (need := need) (.part 0) ⟨sections sections_.val,fun _ => none⟩ rfl (fun i j _ _ h => by simpa using h) (by
    intro j n lt hn
    match j with
    | 0 | 1 | 2 => cases hn; decide
    | j+3 => simp [rows] at lt)
  exact ⟨z,steps,second_ ▸ own 0 _ _ rfl rfl,(own 1 _ _ rfl rfl).trans (by rw [first_]; rfl),second_ ▸ own 2 _ _ rfl rfl⟩

#print axioms given
#print axioms stepped
end TurnExample
