import MachoLocalSlots
import MachoSelectorRuns
import MachoSelectorSlots

/-! Slots of two objects and the selector stubs that they use, for which the assumptions about the tables of a patched image hold. -/
open Aeneas Aeneas.Std Result
open bald_macho_incr_slots_state
namespace SlotRunsExample

/-- Object 1 owns the slots at 0 and 8, and object 2 the one at 16. -/
def table : local_slots.LocalSlots := ⟨.from
  [1#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
   2#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)⟩

theorem split : MachoSlotRuns.runs table.val = [⟨1,2,0⟩,⟨2,1,16⟩] := by
  rw [show table.val = table.val.take 16 ++ table.val.drop 16 from rfl,MachoSlotRuns.runs_append 1 rfl,MachoSlotRuns.runs_one rfl,MachoSlotRuns.runs_one rfl]
  rfl

/-- **Another slot of object 2 joins the list.** -/
theorem pushed : ∃ r, local_slots.LocalSlots.push table ⟨2#u32,24#u64⟩ = ok r ∧ MachoSlotRuns.owned r.val = [(1,0),(1,8),(2,16),(2,24)] := by
  obtain ⟨r,run,is⟩ := MachoSlotRuns.push_owned table ⟨2#u32,24#u64⟩ 2 rfl (by change 48 ≤ _; scalar_tac)
  refine ⟨r,run,is.trans ?_⟩
  rw [MachoSlotRuns.owned,split]
  rfl

def second : core.ops.function.FnMut Unit Std.U32 Bool := ⟨⟨fun _ o => ok (decide (o.val = 2))⟩,fun _ o => ok (decide (o.val = 2),())⟩

/-- **Object 1 goes, and the run of object 2 stays.** -/
theorem retained : ∃ r, local_slots.LocalSlots.retain_owners second table () = ok r ∧ MachoSlotRuns.runs r.val = [⟨2,1,16⟩] := by
  obtain ⟨r,run,is⟩ := MachoSlotRuns.retain_exact second () (fun o => decide (o = 2)) (fun _ => rfl) table 2 rfl
  refine ⟨r,run,is.trans ?_⟩
  rw [split]
  rfl

def used : alloc.vec.Vec Std.U64 := ⟨.from [39#u64,13#u64,26#u64,13#u64] (by scalar_tac)⟩

/-- **Addresses in any order make a table that gives them in order.** -/
theorem listed : ∃ r, selector_refs.SelectorRefs.from_values (core.iter.traits.iterator.IteratorVecIntoIter Std.U64) used = ok r ∧
    MachoSelectorRuns.addresses r.val = [13,26,39] := by
  obtain ⟨r,run,is⟩ := MachoSelectorRuns.from_values_exact _ used _ (core.iter.traits.iterator.Iterator.Yields.ofVec used) (by change 64 ≤ _; scalar_tac)
  refine ⟨r,run,?_⟩
  have less : [13,26,39].Pairwise (fun a b : Nat => a < b) := by decide
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h k => absurd h (Nat.lt_asymm k)) is.increasing less ?_
  refine (List.perm_ext_iff_of_nodup (is.increasing.imp Nat.ne_of_lt) (less.imp Nat.ne_of_lt)).mpr fun a => (is.same a).trans ?_
  change (∃ x ∈ [39#u64,13#u64,26#u64,13#u64],_) ↔ _
  simp
  omega

/-- A run of three stubs from 13 on, and one of a single stub. -/
def runs : Slice (Std.Array Std.U8 16#usize) := .from [
  Array.make 16#usize [13#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,13#u8,0#u8,0#u8,0#u8],
  Array.make 16#usize [100#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]] (by scalar_tac)

theorem given : ∃ xs, MachoSelectorRuns.values.Yields ⟨runs,0#usize,0#u32⟩ xs ∧ xs.map (·.val) = [13,26,39,100] :=
  MachoSelectorRuns.values_exact runs (by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by decide,by decide⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide,by decide⟩)

/-- Two stubs of 13 bytes, the second of which is already used. -/
def stubs : alloc.vec.Vec objc_slots.ObjcSlot := ⟨.from [⟨26#u64,8#u64,16#u64,8#u64,⟨0#u32,0#u32⟩⟩,⟨39#u64,16#u64,24#u64,8#u64,⟨1#u32,1#u32⟩⟩] (by scalar_tac)⟩
def stride : core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner := ⟨⟨13#u64,by decide⟩⟩

theorem both : stubs.val = [⟨26#u64,8#u64,16#u64,8#u64,⟨0#u32,0#u32⟩⟩,⟨39#u64,16#u64,24#u64,8#u64,⟨1#u32,1#u32⟩⟩] := rfl

theorem placed : MachoSelectorSlots.Placed 26 13 stubs.val where
  at_ i h := by
    match i, h with
    | 0, _ => rfl
    | 1, _ => rfl

theorem made : objc_slots.Slots.table stride stubs = ok (some ⟨stubs,26#u64,stride⟩) := MachoSelectorSlots.table_exact stride stubs _ _ rfl placed

/-- **The second stub is found at its first byte only.** -/
theorem got : (∃ s, objc_slots.Slots.get (some ⟨stubs,26#u64,stride⟩) 39#u64 = ok (some s) ∧ s.string.val = 24) ∧
    objc_slots.Slots.get (some ⟨stubs,26#u64,stride⟩) 40#u64 = ok none := by
  obtain ⟨r,run,is⟩ := MachoSelectorSlots.get_exact ⟨stubs,26#u64,stride⟩ placed 39#u64
  obtain ⟨r',run',is'⟩ := MachoSelectorSlots.get_exact ⟨stubs,26#u64,stride⟩ placed 40#u64
  have hit := (is ⟨39#u64,16#u64,24#u64,8#u64,⟨1#u32,1#u32⟩⟩).mpr ⟨by change _ ∈ stubs.val; rw [both]; simp,rfl⟩
  subst hit
  refine ⟨⟨_,run,rfl⟩,?_⟩
  cases r' with
  | none => exact run'
  | some s =>
    obtain ⟨m,a⟩ := (is' s).mp rfl
    change s ∈ stubs.val at m
    simp only [both,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> simp at a

/-- **Two references to the second stub are counted.** -/
theorem counted : ∃ u, objc_slots.Slots.count (core.iter.traits.iterator.IteratorVecIntoIter Std.U64) (some ⟨stubs,26#u64,stride⟩)
      ⟨.from [39#u64,26#u64,39#u64] (by scalar_tac)⟩ = ok (some (),some u) ∧ u.slots.val.map (fun s => s.users.live.val) = [1,3] := by
  let refs : alloc.vec.Vec Std.U64 := ⟨.from [39#u64,26#u64,39#u64] (by scalar_tac)⟩
  obtain ⟨r,u,run,fits,is⟩ := MachoSelectorSlots.count_exact (core.iter.traits.iterator.IteratorVecIntoIter Std.U64) refs.val refs ⟨stubs,26#u64,stride⟩
    (core.iter.traits.iterator.Iterator.Yields.ofVec refs) placed
  obtain rfl := fits.mpr (by
    change MachoSelectorSlots.Fits stubs.val [39#u64,26#u64,39#u64]
    rw [both]
    simp [MachoSelectorSlots.Fits])
  obtain ⟨_,_,size,row⟩ := is rfl
  refine ⟨u,run,?_⟩
  have two : u.slots.val.length = 2 := size
  have first := (row 0 (by decide) (by omega)).2.2.2.2.1
  have last := (row 1 (by decide) (by omega)).2.2.2.2.1
  match h : u.slots.val, two with
  | [a,b], _ =>
    simp only [h] at first last
    exact congrArg₂ (fun x y => [x,y]) first last

#print axioms pushed
#print axioms retained
#print axioms listed
#print axioms given
#print axioms made
#print axioms got
#print axioms counted
end SlotRunsExample
