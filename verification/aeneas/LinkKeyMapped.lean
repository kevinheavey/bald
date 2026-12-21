import LinkKeyOrder

/-! Connect the insertion stream to by-name lookup and to every file
slot carrying an unkeyed name. The global ID is the shard base, plus
the number of keys, plus the ordinal of the first such name. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_names
namespace LinkReference.Keys.Extra
set_option maxHeartbeats 2500000

def names (xs : List Stamp) := order [] xs

theorem contains {xs : List Stamp} {q : Stamp} (mem : q ∈ xs) : q ∈ names xs :=
  (member [] xs q).mpr (.inr mem)

theorem idx_unique {ss : List Stamp} {q r : Stamp}
    (hq : q ∈ ss) (hr : r ∈ ss) (eq : ss.idxOf q = ss.idxOf r) : q = r := by
  have left : ss[ss.idxOf q]? = some q := by
    have i := List.idxOf_lt_length_of_mem hq
    rw [List.getElem?_eq_getElem i,List.getElem_idxOf i]
  have j := List.idxOf_lt_length_of_mem hr
  rwa [eq,List.getElem?_eq_getElem j,List.getElem_idxOf j,Option.some.injEq,eq_comm] at left

theorem assigned_id (t : Table) (base keyed : Std.U32) {ss : List Stamp} {q : Stamp}
    (mem : q ∈ ss) (fit : base.val + keyed.val + ss.length < 2^32) :
    Numbered t ⟨base,.mapped (assigned keyed ss q)⟩
      (narrow (base.val + keyed.val + ss.idxOf q)) := by
  have bound := List.idxOf_lt_length_of_mem mem
  change base.val + (narrow (keyed.val + ss.idxOf q)).val = _
  rw [narrow_val (by omega),narrow_val (by omega),Nat.add_assoc]

theorem mapped (t : Table) (base keyed : Std.U32) (xs : List Stamp)
    (fit : base.val + keyed.val + (names xs).length < 2^32) :
    ∃ st, scan keyed (0#u32,[]) xs = ok (xs.map (assigned keyed (names xs)),st) ∧
      st.1.val = (names xs).length ∧ (names xs).Nodup ∧
      ∀ q ∈ xs,
        let e := assigned keyed (names xs) q
        let id := narrow (base.val + keyed.val + (names xs).idxOf q)
        search q st.2 = ok (some e) ∧
        ShardEntry.impl.global_index e = ok (narrow (keyed.val + (names xs).idxOf q)) ∧
        Numbered t ⟨base,.mapped e⟩ id ∧ publish t ⟨base,.mapped e⟩ = ok id ∧
        lookup t ⟨base,.mapped e⟩ = ok (some id) := by
  have room : keyed.val + (order [] xs).length < 2^32 := by unfold names at fit; omega
  refine ⟨table keyed (names xs),scan_ok keyed [] xs room,narrow_val (by omega),
    unique xs (by simp),?_⟩
  intro q mem e id
  have hit := contains mem
  have num := assigned_id t base keyed hit fit
  refine ⟨?_,rfl,num,agreement num⟩
  exact (search_ok keyed.val (names xs) q).trans (by rw [ite_eq_left hit]; rfl)

end LinkReference.Keys.Extra
