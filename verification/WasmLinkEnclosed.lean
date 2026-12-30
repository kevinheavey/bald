import WasmLinkStrings

/-! `__start_` and `__stop_` around strings. If memory between them consists of strings of the section, with a zero after each, and has all of
them, then that is what the claim asks (`Link.Encloses`). See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning

/-- Every place among some strings is in one of them, or at its zero. -/
theorem joined_at : ∀ {ts : List Bytes} {i : Nat}, i < (joined ts).length →
    ∃ (j : Nat) (t : Bytes), ts[j]? = some t ∧ (joined (ts.take j)).length ≤ i ∧ i ≤ (joined (ts.take j)).length+t.length
  | [], i, h => by simp [joined] at h
  | t :: ts, i, h => by
    by_cases first : i ≤ t.length
    · exact ⟨0, t, rfl, by simp [joined], by simpa [joined] using first⟩
    · have size : (joined (t :: ts)).length = t.length+1+(joined ts).length := by simp [joined]; omega
      obtain ⟨j, u, at_, lo, hi⟩ := joined_at (ts := ts) (i := i-(t.length+1)) (by omega)
      have front : (joined ((t :: ts).take (j+1))).length = t.length+1+(joined (ts.take j)).length := by simp [joined]; omega
      exact ⟨j+1, u, by simpa using at_, by omega, by omega⟩

/-- String `j` among some, with its zero. -/
theorem joined_slice {ts : List Bytes} {j : Nat} {t : Bytes} (at_ : ts[j]? = some t) :
    ((joined ts).drop (joined (ts.take j)).length).take (t.length+1) = t ++ [0] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have split : joined ts = joined (ts.take j) ++ ((ts[j] ++ [0]) ++ joined (ts.drop (j+1))) := by
    have e : ts = ts.take j ++ ts[j] :: ts.drop (j+1) := by rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
    rw [congrArg joined e]
    simp only [joined, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.append_assoc]
  rw [split, List.drop_left, List.take_left' (by simp)]

/-- A segment consists of these strings. -/
def Link.Strings (l : Link) (p : Nat × Nat) (ts : List Bytes) : Prop :=
  ∃ info bytes fixups, l.segment? p.1 p.2 = some (info, bytes, fixups) ∧ Segment.strings info = true ∧ bytes.toList = joined ts ∧ ∀ t ∈ ts, 0 ∉ t

/-- Where memory has string `t`, it has the piece of a segment with this string. -/
private theorem piece_there {m : Module} {b : ByteArray} {ts : List Bytes} (is : b.toList = joined ts) {j : Nat} {t : Bytes} (at_ : ts[j]? = some t)
    {n : Nat} (here : ∀ i < t.length+1, byteAt m (n+i) = (t ++ [0])[i]?.getD 0) :
    ∀ i < t.length+1, byteAt m (n+i) = b.get! ((joined (ts.take j)).length+i) := by
  intro i lt
  have := congrArg (·[i]?) (joined_slice at_)
  simp only [List.getElem?_take_of_lt lt, List.getElem?_drop] at this
  rw [here i lt]
  refine (get_list b ?_).symm
  rw [is, this, List.getElem?_eq_getElem (by simpa using lt)]
  rfl

/-- **Merged strings.** From `a` on, memory has the strings `ns`. Each is one of a segment's, and each segment's are among them. -/
theorem encloses_strings {l : Link} {m : Module} {im : Image} {segments : List (Nat × Nat)} {a : Nat} {ns : List Bytes}
    (bytes : ∀ i < (joined ns).length, byteAt m (a+i) = (joined ns)[i]?.getD 0)
    (own : ∀ n ∈ ns, ∃ p ∈ segments, ∃ ts, l.Strings p ts ∧ n ∈ ts)
    (all : ∀ p ∈ segments, ∃ ts, l.Strings p ts ∧ ∀ t ∈ ts, ∃ o, ((joined ns).drop o).take (t.length+1) = t ++ [0])
    (within : ∀ p ∈ segments, ∀ q n x, im.at (.data p.1 p.2 q) = some n → l.span? (.data p.1 p.2 q) n = some x →
      a ≤ n ∧ n+x.size ≤ a+(joined ns).length) :
    l.Encloses m im segments a (a+(joined ns).length) := by
  -- Memory has a slice of these strings.
  have there : ∀ {o : Nat} {t : Bytes}, ((joined ns).drop o).take (t.length+1) = t ++ [0] →
      o+(t.length+1) ≤ (joined ns).length ∧ ∀ i < t.length+1, byteAt m (a+o+i) = (t ++ [0])[i]?.getD 0 := by
    intro o t slice
    have long := congrArg List.length slice
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at long
    refine ⟨by omega, fun i lt => ?_⟩
    have := congrArg (·[i]?) slice
    simp only [List.getElem?_take_of_lt lt, List.getElem?_drop] at this
    rw [Nat.add_assoc, bytes _ (by omega), this]
  refine ⟨Nat.le_add_right .., within, fun p hp info body fixups seg _ q lt start => ?_, fun x lo hi _ => ?_⟩
  · obtain ⟨ts, ⟨info', body', fixups', seg', _, is, clean⟩, found⟩ := all p hp
    cases seg.symm.trans seg'
    -- The piece at `q` is one of the strings.
    obtain ⟨j, t, at_, low, high⟩ := joined_at (ts := ts) (i := q) (by rw [← is, ← size_list]; exact lt)
    obtain ⟨size, starts, -⟩ := piece_ok is clean at_
    have here := starts (q-(joined (ts.take j)).length) (by omega)
    rw [show (joined (ts.take j)).length+(q-(joined (ts.take j)).length) = q by omega, start] at here
    obtain ⟨o, slice⟩ := found t (List.mem_of_getElem? at_)
    obtain ⟨fits, same⟩ := there slice
    rw [here, size]
    exact ⟨a+o, by omega, by omega, piece_there is at_ same⟩
  · obtain ⟨j, n, at_, low, high⟩ := joined_at (ts := ns) (i := x-a) (by omega)
    obtain ⟨p, hp, ts, ⟨info, body, fixups, seg, strings, is, clean⟩, mem⟩ := own n (List.mem_of_getElem? at_)
    obtain ⟨k, atk⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨size, starts, -⟩ := piece_ok is clean atk
    obtain ⟨fits, same⟩ := there (joined_slice at_)
    refine ⟨p, hp, a+(joined (ns.take j)).length, n.length+1, by omega, by omega, by omega, by omega, info, body, fixups, seg, ?_⟩
    rw [ite_eq_left strings]
    refine ⟨_, ?_, by simpa using starts 0 (Nat.zero_le _), size.symm, piece_there is atk same⟩
    have := congrArg List.length (joined_slice atk)
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at this
    rw [size_list, is]
    omega

#print axioms encloses_strings
end WasmLink.Meaning
