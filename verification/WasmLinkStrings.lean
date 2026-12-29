import WasmLinkMemory

/-! The strings of a data segment in the claim about WebAssembly links, against a list of them. `pieceStart` and `pieceSize` look for zeros in the
bytes. If the bytes are strings with a zero after each, both find the strings. See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning

/-- Strings with a zero after each. -/
def joined (ts : List Bytes) : Bytes := (ts.map (· ++ [0])).flatten

theorem get_list (b : ByteArray) {i : Nat} {x : UInt8} (h : b.toList[i]? = some x) : b.get! i = x := by
  rw [toList_data] at h
  obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp h
  have lt : i < b.data.size := by simpa using lt
  show b.data[i]! = x
  rw [getElem!_pos b.data i lt, ← is]; simp

theorem size_list (b : ByteArray) : b.size = b.toList.length := by rw [toList_data]; simp

/-- **The string after `front` ends with its own zero.** -/
theorem piece_size {b : ByteArray} {front t back : Bytes} (is : b.toList = front ++ (t ++ [0]) ++ back) (clean : 0 ∉ t) :
    pieceSize true b front.length = t.length+1 := by
  have size : b.size = front.length+(t.length+1)+back.length := by rw [size_list, is]; simp; omega
  have byte : ∀ i, i < t.length+1 → b.get! (front.length+i) = (t ++ [0])[i]?.getD 0 := by
    intro i lt
    refine get_list b ?_
    rw [is, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using lt),
      List.getElem?_eq_getElem (by simpa using lt)]
    rfl
  have found : ((List.range (b.size-front.length)).find? fun i => b.get! (front.length+i) == 0) = some t.length := by
    refine List.find?_range_eq_some.mpr ⟨?_, List.mem_range.mpr (by omega), fun j lt => ?_⟩
    · rw [byte _ (by omega)]; simp
    · rw [byte _ (by omega), List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
      have : t[j] ≠ 0 := fun e => clean (e ▸ List.getElem_mem lt)
      simpa using this
  unfold pieceSize
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, found, Option.map_some, Option.getD_some]

/-- **An offset in a string, or at its zero, belongs to it.** `front` is nothing or ends with a zero. -/
theorem piece_start {b : ByteArray} {front t back : Bytes} (is : b.toList = front ++ (t ++ [0]) ++ back) (clean : 0 ∉ t)
    (ended : front = [] ∨ front.getLast? = some 0) {offset : Nat} (lo : front.length ≤ offset) (hi : offset ≤ front.length+t.length) :
    pieceStart true b offset = front.length := by
  have size : b.size = front.length+(t.length+1)+back.length := by rw [size_list, is]; simp; omega
  have low : min offset (b.size-1) = offset := by omega
  -- No byte of the string itself is a zero.
  have none_ : ∀ j, front.length ≤ j → j < offset → b.get! j ≠ 0 := by
    intro j a c
    have lt : j-front.length < t.length := by omega
    rw [get_list b (x := t[j-front.length]) (by
      rw [is, List.append_assoc, List.getElem?_append_right a, List.append_assoc, List.getElem?_append_left lt, List.getElem?_eq_getElem lt])]
    exact fun e => clean (e ▸ List.getElem_mem lt)
  unfold pieceStart
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, low]
  rcases ended with rfl | last
  · have : (List.range offset).reverse.find? (fun i => b.get! i == 0) = none := by
      refine List.find?_eq_none.mpr fun j mem => ?_
      have := none_ j (Nat.zero_le _) (by simpa using mem)
      simpa using this
    rw [this]; rfl
  · have pos : 0 < front.length := by
      cases front with
      | nil => cases last
      | cons => simp
    have found : (List.range offset).reverse.find? (fun i => b.get! i == 0) = some (front.length-1) := by
      refine List.find?_eq_some_iff_append.mpr ⟨?_, (List.range' front.length (offset-front.length)).reverse, (List.range (front.length-1)).reverse, ?_, fun j mem => ?_⟩
      · rw [get_list b (x := 0) (by
          rw [is, List.append_assoc, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]; exact last)]
        rfl
      · have : List.range offset = List.range (front.length-1) ++ (front.length-1) :: List.range' front.length (offset-front.length) := by
          have whole : List.range offset = List.range' 0 ((front.length-1)+((offset-front.length)+1)) := by rw [List.range_eq_range']; congr 1; omega
          rw [whole, ← List.range'_append_1, List.range'_succ, ← List.range_eq_range', Nat.zero_add, show front.length-1+1 = front.length by omega]
        rw [this]; simp
      · have := List.mem_range'_1.mp (List.mem_reverse.mp mem)
        have := none_ j this.1 (by omega)
        simpa using this
    rw [found]
    show front.length-1+1 = _
    omega

/-- What comes before string `j` is nothing, or ends with a zero. -/
theorem joined_last (ts : List Bytes) : joined ts = [] ∨ (joined ts).getLast? = some 0 := by
  generalize back : ts.reverse = rs
  obtain rfl : ts = rs.reverse := by rw [← back, List.reverse_reverse]
  cases rs with
  | nil => exact .inl rfl
  | cons t rs => refine .inr ?_; simp [joined]

/-- **The strings of a segment are the pieces that the claim means:** each is `t.length+1` long, and an offset in it leads to its start. -/
theorem piece_ok {b : ByteArray} {ts : List Bytes} (is : b.toList = joined ts) (clean : ∀ t ∈ ts, 0 ∉ t) {j : Nat} {t : Bytes} (at_ : ts[j]? = some t) :
    let p := (joined (ts.take j)).length
    pieceSize true b p = t.length+1 ∧ (∀ i, i ≤ t.length → pieceStart true b (p+i) = p) ∧ (b.toList.drop p).take (t.length+1) = t ++ [0] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have split : b.toList = joined (ts.take j) ++ (ts[j] ++ [0]) ++ joined (ts.drop (j+1)) := by
    have e : ts = ts.take j ++ ts[j] :: ts.drop (j+1) := by rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
    rw [is, congrArg joined e]
    simp only [joined, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.append_assoc]
  have own := clean _ (List.getElem_mem lt)
  refine ⟨piece_size split own, fun i le => piece_start split own (joined_last _) (by omega) (by omega), ?_⟩
  rw [split, List.append_assoc, List.drop_left, List.take_left' (by simp)]

#print axioms piece_ok
end WasmLink.Meaning
