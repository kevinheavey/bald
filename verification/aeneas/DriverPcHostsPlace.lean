import DriverPcHostsLookup
import DriverPcHostsStore

/-! Compose the actual no-script lookup, index, store and placement-table
write. Keep the name table coherent for the next call. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open OutputLookup StoreInput StoreGnu StoreLink SerialRows
namespace DriverPcHosts

variable {out : OutSecs} {ss : List OutputSection} {i : Std.U32} {x : Item}
  {rows : Slice Placement} {old : OutputSection}

def changed (s : OutputSection) (x : Item) : OutputSection :=
  {s with size := Std.U64.wrapping_add s.size x.room, inputs := s.inputs ||| 1#u8}

theorem State.update (st : State out ss) {j : Std.Usize} (pos : ss[j.val]? = some old) (x : Item) :
    State {out with secs := out.secs.set j (changed old x)} (ss.set j.val (changed old x)) := by
  let next := {out with secs := out.secs.set j (changed old x)}
  have val : next.secs.val = ss.set j.val (changed old x) := by simp [next,st.secs]
  refine ⟨st.plain,⟨fun n => ?_,fun s m => ?_⟩,val⟩
  · change (bound out n).map _ = next.secs.val.findIdx? _
    rw [st.table.first,st.secs,val]
    have names : (ss.set j.val (changed old x)).map (named n) = ss.map (named n) := by
      rw [List.map_set,show named n (changed old x) = named n old from rfl]
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_set]
      split
      · rename_i e; subst e
        rw [ite_eq_left (by simpa using (List.getElem?_eq_some_iff.mp pos).1),List.getElem?_map,pos]; rfl
      · rfl
    simpa only [List.findIdx?_map,Function.id_comp] using
      congrArg (List.findIdx? id) names.symm
  · change s ∈ next.secs.val at m
    rw [val] at m
    rcases List.mem_or_eq_of_mem_set m with m|e
    · exact st.table.plain s (st.secs.symm ▸ m)
    · subst s
      exact st.table.plain old (by rw [st.secs]; exact List.mem_of_getElem? pos)

/-- Keep both the call in bin_impl and its interpretation by the
established SerialRows.Filed relation. -/
structure Call (out : OutSecs) (rows : Slice Placement) (n : Std.Usize) (x : Item)
    (i : Std.U32) (o : Std.U64) (next : OutSecs) (after : Slice Placement) : Prop where
  actual : ∃ mid j s t, out.get_default_sec x.called x.flags x.kind = ok (i,mid) ∧
    OutputSectionId.index i = ok j ∧ mid.secs.val[j.val]? = some s ∧
    store s x.stored 62#u16 false false = ok (.Ok o,t) ∧
    write_row rows n i o = ok after ∧ next = {mid with secs := mid.secs.set j t}
  then_ : ∀ {es last final}, Filed gnu next after es last final →
    Filed gnu out rows ((n,some (x,i,o)) :: es) last final

theorem put (got : Look out x i ss) (pos : ss[i.val]? = some old)
    (flags : x.flags = 3#u64 ∨ x.flags = 6#u64) (same : old.flags = x.flags)
    (oldEnt : old.entsize = 0#u64) (ent : x.entsize = 0#u64)
    (oldAlign : old.align = 1#u64) (align : x.align = 1#u64)
    (kind : old.sh_type = x.kind) (fit : old.size.val + x.room.val < 2^64)
    (n : Std.Usize) (low : n.val < rows.val.length) :
    ∃ next after, State next (ss.set i.val (changed old x)) ∧ after.val.length = rows.val.length ∧
      Call out rows n x i old.size next after := by
  obtain ⟨mid,get,lookup,st⟩ := got
  let j : Std.Usize := UScalar.cast .Usize i
  have idx : OutputSectionId.index i = ok j := rfl
  have jv : j.val = i.val := by simp [j]
  have at_ : mid.secs.val[j.val]? = some old := by rw [st.secs,jv,pos]
  have run := storeExact old x flags same oldEnt ent oldAlign align kind fit
  obtain ⟨after,p,wrote,vv,_⟩ := write_exact rows n i old.size low
  refine ⟨{mid with secs := mid.secs.set j (changed old x)},after,?_,by simp [vv],
    ⟨mid,j,old,changed old x,get,idx,at_,run,wrote,rfl⟩,
    fun h => .place lookup idx at_ run wrote h⟩
  rw [← jv] at pos ⊢
  exact st.update pos x

#print axioms State.update
#print axioms put
end DriverPcHosts
