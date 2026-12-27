import DriverBindRegionsCalls

open Aeneas Aeneas.Std Result LinkReference.Keys KeyNumbers.bald_resolve_names
namespace DriverBindRegions.Controls
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private def emptyRow : Row := (0#u32,0#u32,[])
private def keyed : Row := (2#u32,0#u32,[])
private def item : ShardEntry := ⟨9#u64,3#u32,1#u32⟩
private def mixed : Row := (1#u32,1#u32,[item])
private def rows : Slice Row := .from (keyed :: emptyRow :: mixed :: List.replicate 13 emptyRow)
  (by simp; scalar_tac)

private def allocate (n : Nat) := some (List.range n)

theorem inhabited (enabled : Bool) :
    ∃ t, resolveMid rows [0,128,128,192] enabled allocate = some t ∧
      t.calls.map Walk.shard = List.range 16 ∧
      ∃ w, t.calls[2]? = some w ∧ w.base.val = 2 ∧ w.globals = [2,3] ∧
        w.sections = (if enabled then [0#u32,0#u32] else []) ∧
        w.entries = [⟨9#u64,3#u32,3#u32⟩] := by
  have tables : ∀ r ∈ rows.val, Local r := by
    simp [rows,Local,keyed,emptyRow,mixed,width,item]
  obtain ⟨t,run,h⟩ := serial (ns := rows) rfl (by decide) tables [0,128,128,192] enabled
    (alloc := allocate) rfl (by simp)
  obtain ⟨w,call,_,_,eq,gs,_,ss,es⟩ := h.region (i := 2) (r := mixed) rfl
  have b : w.base = 2#u32 := UScalar.eq_of_val_eq eq
  refine ⟨t,run,h.order,w,call,eq,?_,?_,?_⟩
  · rw [gs,b,List.take_range]
    rfl
  · rw [ss]; cases enabled <;> rfl
  · rw [es,b]
    rfl

theorem rejectCuts :
    split false [keyed] [7] = none ∧
    split true [keyed] [7] = none ∧
    split true [keyed,mixed] ([] : List Nat) = some [[],[]] ∧
    split false [keyed,emptyRow,mixed] [0,1,2,3] ≠ some [[0,1],[2,3],[]] := by
  decide

theorem rejectEntry :
    ¬ Local (1#u32,1#u32,[⟨9#u64,3#u32,2#u32⟩]) ∧
    (shift 2#u32 item).global_index.val ≠ 1 := by
  simp [Local,width,shift,item]
  decide

theorem rejectShort (enabled : Bool) : resolveMid rows [] enabled (fun _ => some [0,1,2]) = none := by
  obtain ⟨n,bs,run,total,_⟩ := bases_ok (ns := rows) (bs := initial) rfl (by decide)
  have sz : n.val = 4 := total
  rw [resolveMid,run,show (ok (some n,bs)).match = MatchResult.ok (some n,bs) from rfl]
  simp [guard,sz]

theorem rejectOverflow {ns : Slice Row} (len : ns.val.length = 16) (over : 2^32 ≤ sum ns.val)
    (alloc : Nat → Option (List Nat)) : resolveMid ns [] true alloc = none := by
  obtain ⟨bs,run,_⟩ := bases_overflow (bs := initial) (show initial.val.length = ns.val.length by rw [len]; rfl) over
  rw [resolveMid,run]
  rfl

#print axioms inhabited
#print axioms rejectCuts
#print axioms rejectEntry
#print axioms rejectShort
#print axioms rejectOverflow
end DriverBindRegions.Controls
