import GotAdds
/-! The table of the GOT after any number of demands: one slot for each key, in the order of first use, without gaps. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types FirstUses SlotPlaces
namespace GotTables
open bald_got_key (GotEntry)

/-- The table has exactly the slots of these demands. -/
structure Holds (t : GotTable) (demands : List GotEntry) : Prop where
  rows : (t.entries.val.map fun e => (e.1,e.2.val)) = laid (bytes t.word.val) 0 (firsts demands)
  size : t.size.val = total (bytes t.word.val) (firsts demands)
  finds : ∀ k, (found t k).map (·.val) = place (bytes t.word.val) 0 (firsts demands) k
  descriptors : t.tlsdesc_count.val ≤ t.entries.val.length
  signed : signs t ≤ t.entries.val.length

/-- There is room for these demands. -/
structure Room (word : Nat) (demands : List GotEntry) : Prop where
  some_ : 0 < word
  small : word*2 < 2^64
  bytes : total (bytes word) (firsts demands) < 2^64
  count : (firsts demands).length < 2^32-1

theorem bytes_pos {word : Nat} (h : 0 < word) (k : GotEntry) : 0 < bytes word k := by
  unfold bytes; split <;> omega

theorem Room.before {word : Nat} {a b : List GotEntry} (h : Room word (a++b)) : Room word a := by
  obtain ⟨p,q,r,s⟩ := h
  rw [firsts_append] at r s
  rw [total_append] at r
  rw [List.length_append] at s
  exact ⟨p,q,by omega,by omega⟩

theorem Holds.count {t : GotTable} {l : List GotEntry} (h : Holds t l) : t.entries.val.length = (firsts l).length := by
  have := congrArg List.length h.rows
  simpa [laid_length] using this

theorem Holds.known {t : GotTable} {l : List GotEntry} (h : Holds t l) (k : GotEntry) : found t k = none ↔ k ∉ l := by
  rw [← mem_firsts,← place_none (bytes t.word.val) (n := 0),← h.finds,Option.map_eq_none_iff]

theorem Holds.fits {t : GotTable} {l : List GotEntry} (h : Holds t l) {k : GotEntry} (room : Room t.word.val (l++[k])) (new : found t k = none) : Fits t k := by
  have before := room.before.count
  have len := h.count
  have wide : 2^32-1 ≤ Std.Usize.max := by scalar_tac
  have top : Std.U32.max = 2^32-1 := by scalar_tac
  have a := h.descriptors
  have b := h.signed
  refine ⟨?_,by omega,by omega,by omega⟩
  have := room.bytes
  rw [firsts_push,ite_eq_right ((h.known k).1 new),total_append] at this
  simpa [total,h.size] using this

/-- A step that does what `add` does keeps the table right. -/
theorem Holds.after {t u : GotTable} {l : List GotEntry} (h : Holds t l) {k : GotEntry} (room : Room t.word.val (l++[k])) (is : Added t k u) :
    Holds u (l++[k]) := by
  have word_ := is.kept.word
  by_cases old : k ∈ l
  · obtain ⟨rows,size,index,map⟩ := is.old fun e => (h.known k).1 e old
    have same : firsts (l++[k]) = firsts l := by rw [firsts_push,ite_eq_left old]
    have find_ (j) : found u j = found t j := by unfold found; rw [index,map]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [rows,word_,same]; exact h.rows
    · rw [size,word_,same]; exact h.size
    · intro j; rw [find_,word_,same]; exact h.finds j
    · have a := is.descriptors; have b := h.descriptors; omega
    · have a := is.signs; have b := h.signed; omega
  · have none_ := (h.known k).2 old
    obtain ⟨rows,size,index⟩ := is.new none_
    have more : firsts (l++[k]) = firsts l ++ [k] := by rw [firsts_push,ite_eq_right old]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [rows,word_,more,laid_append,← h.rows]
      simp [laid,h.size]
    · rw [size,word_,more,total_append,h.size]; simp [total]
    · intro j
      have ne : t.size ≠ vacant := by
        intro e
        have a := (h.fits room none_).bytes
        have b := bytes_pos room.some_ k
        rw [e] at a
        have : vacant.val = 2^64-1 := by unfold vacant; rfl
        omega
      rw [found_new index ne,word_,place_push,ite_eq_right old]
      by_cases e : j = k
      · subst e
        rw [(place_none _).2 (by rwa [mem_firsts])]
        simp [h.size]
      · simp [e,h.finds,Ne.symm e]
    · have a := is.descriptors; have b := h.descriptors; omega
    · have a := is.signs; have b := h.signed; omega

/-- One more demand. -/
theorem Holds.add {t : GotTable} {l : List GotEntry} (h : Holds t l) (k : GotEntry) (room : Room t.word.val (l++[k])) :
    ∃ u, GotTable.add t k = ok u ∧ Kept t u ∧ Holds u (l++[k]) := by
  obtain ⟨u,run,is⟩ := add_exact t k room.small (h.fits room)
  exact ⟨u,run,is.kept,h.after room is⟩

/-- `get` gives the slot of each demanded key, and nothing for another key. -/
theorem Holds.get {t : GotTable} {l : List GotEntry} (h : Holds t l) (k : GotEntry) :
    ∃ o, GotTable.get t k = ok o ∧ o.map (·.val) = place (bytes t.word.val) 0 (firsts l) k := ⟨_,get_exact t k,h.finds k⟩

/-- A table without slots has the demands of no file. -/
theorem Holds.start {t : GotTable} (entries : t.entries.val = []) (size : t.size = 0#u64)
    (nothing : ∀ k, found t k = none) (descriptors : t.tlsdesc_count = 0#u32) (signed : t.authenticated = none) : Holds t [] where
  rows := by simp [entries,firsts,fresh,laid]
  size := by simp [size,firsts,fresh,total]
  finds k := by simp [nothing,firsts,fresh,place,laid]
  descriptors := by simp [descriptors]
  signed := by simp [signs,signed]

#print axioms Holds.add
end GotTables
