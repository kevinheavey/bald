import LldWatch
import LldWatchCases

/-! The archives define the name 7 several times, and member 3 was loaded for it. Another member that is loaded for the name, or
that defines it, is a conflict. A selection that has found a conflict is replaced. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist bald_resolve_extract_worklist.bald_resolve_extract_chosen
namespace LldWatch
open Relr.Dynamic.Restart LldWatchCases

private def seven : Name (σ := Unit) := ⟨(7#usize,true),()⟩

/-- The selection after member 3 was loaded for the name 7, and then member 5. -/
private def chosen_ : Chosen (σ := Unit) :=
  { chosen with order := .LldWatched, last_lld_load := some 5#usize, lld_picks := ⟨[(7#usize,3#usize)]⟩ }

/-- Loading member 6 for the name 7 is a conflict, though it is in order. -/
theorem picked_again : ∃ next, Chosen.note_lld_pick chosen_ false ⟨seven,none,(),false,false,false,false,false,false,false,false⟩ 6#usize = ok next ∧
    (watch next).conflict = true ∧ (watch next).last = some 6 := by
  obtain ⟨ps,cell,run,is⟩ := pick_exact chosen_ false ⟨seven,none,(),false,false,false,false,false,false,false,false⟩ 6#usize 7#usize
    (several := true) (defined := false) ⟨rfl,⟨false,true,rfl,rfl,rfl⟩,⟨.None,rfl,by simp⟩⟩ rfl
  exact ⟨_,run,by rw [is]; decide,by rw [is]; rfl⟩

private def rows : Slice (Option (Name (σ := Unit))) := (Array.make 1#usize [some seven]).to_slice
private def symbols : Slice bald_input_facts.member.LazySym := (Array.make 1#usize [.Def (Slice.new _)]).to_slice

private theorem named (n : Name (σ := Unit)) : bald_resolve_lazy_table.EntryRef.key n = ok n.ordinal.1 ∧
    ∃ multi dup, bald_resolve_lazy_table.EntryRef.multi n = ok multi ∧ bald_resolve_lazy_table.EntryRef.dup n = ok dup ∧
      n.ordinal.2 = (multi || dup) := ⟨rfl,false,n.ordinal.2,rfl,rfl,by simp⟩

/-- Member 4 defines the name 7 too. -/
theorem defined_again : Chosen.note_lld_definitions chosen_ 4#usize (symbols,Slice.new _,rows) =
    core.sync.atomic.AtomicBoolAlign1U8.store chosen_.lld_conflict true .Relaxed :=
  (definitions_exact chosen_ 4#usize symbols (Slice.new _) rows (·.ordinal.1) (·.ordinal.2) named).trans (ite_eq_left (by decide))

/-- Member 3 itself may define it. -/
theorem defined_once : Chosen.note_lld_definitions chosen_ 3#usize (symbols,Slice.new _,rows) = ok () :=
  (definitions_exact chosen_ 3#usize symbols (Slice.new _) rows (·.ordinal.1) (·.ordinal.2) named).trans (ite_eq_right (by decide))

private theorem quiet : Flags chosen_ false false := ⟨rfl,rfl⟩
private theorem found_ : Flags (conflict .LldWatched) true false := ⟨rfl,rfl⟩

/-- A step that released references is not the last one, unless it found a conflict. -/
theorem goes_on : restarts.ends chosen_ true = ok false ∧ restarts.ends (conflict .LldWatched) true = ok true :=
  ⟨ends_exact chosen_ true quiet,ends_exact _ true found_⟩

/-- Only a selection like ld.lld's looks at the conflict. One like GNU ld's asks whether its files are in order. -/
theorem replaced : restarts.replays_lld (conflict .LldWatched) true = ok true ∧ restarts.replays_lld (conflict .LldWatched) false = ok false ∧
    restarts.replays_gnu yes (conflict .LldWatched) false false = ok true ∧ restarts.replays_gnu yes (conflict .LldWatched) false true = ok false :=
  ⟨replays_lld_exact _ true found_,replays_lld_exact _ false found_,replays_gnu_exact yes false _ false found_ rfl,
    replays_gnu_exact yes true _ false found_ rfl⟩

#print axioms picked_again
#print axioms defined_again
#print axioms defined_once
#print axioms goes_on
#print axioms replaced
end LldWatch
