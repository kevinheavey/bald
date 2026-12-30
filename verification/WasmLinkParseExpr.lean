import WasmLinkParseSections

/-! The indices in a constant expression, with their places. Bald keeps them for each global. -/
open CoreLink WasmLink.Tables
namespace WasmLink.Parse

/-- What an instruction names: a function (0), a global (2) or a type (6). -/
def _root_.WasmLink.Tables.Constant.names : Constant → Option (Nat × Nat)
  | .refFunc n => some (0, n)
  | .global n => some (2, n)
  | .refNull h => if 0 ≤ h then some (6, h.toNat) else none
  | _ => none

/-- An index, and where the expression has it. -/
structure Mention where
  start : Nat
  stop : Nat
  kind : Nat
  index : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `getConstants`, but for the indices. The expression begins at `base`. An index starts after its opcode. -/
def getMentions (base : Nat) : Nat → List Mention → Get (List Mention)
  | 0, _ => .fail "constant expression without an end"
  | n+1, found => fun b p =>
    if b[p]? = some 0x0b then .ok (found.reverse, p+1)
    else match constant.get b p with
      | .ok (c, q) => getMentions base n (match c.names with | some (k, i) => ⟨p+1-base, q-base, k, i⟩ :: found | none => found) b q
      | .error e => .error e

theorem mentions_of {b : ByteArray} {base : Nat} (n : Nat) {p q : Nat} {found is : List Constant} {ms : List Mention}
    (h : getConstants n found b p = .ok (is, q)) : ∃ ms', getMentions base n ms b p = .ok (ms', q) := by
  induction n generalizing p found ms with
  | zero => exact absurd h get_fail
  | succ n ih =>
    unfold getConstants at h
    unfold getMentions
    split at h
    · rename_i e; cases h; exact ⟨_, by rw [ite_eq_left e]⟩
    · rename_i e
      obtain ⟨c, r, one, rest⟩ := get_bind.1 h
      simp only [e, ite_false, one]
      exact ih rest

theorem getMentions_step {base n p : Nat} {found : List Mention} {b : ByteArray} (e : b[p]? ≠ some 0x0b) {ms : List Mention} {q : Nat}
    (h : getMentions base (n+1) found b p = .ok (ms, q)) : ∃ c r, constant.get b p = .ok (c, r) ∧
      getMentions base n (match c.names with | some (k, i) => ⟨p+1-base, r-base, k, i⟩ :: found | none => found) b r = .ok (ms, q) := by
  unfold getMentions at h
  simp only [e, ite_false] at h
  cases one : constant.get b p with
  | ok x => rw [one] at h; exact ⟨x.1, x.2, rfl, h⟩
  | error => rw [one] at h; cases h

theorem stands_extract {b : ByteArray} {p q : Nat} (h : p ≤ q) (k : q ≤ b.size) : At b p (b.extract p q) := by
  refine ⟨b.extract 0 p, b.extract q b.size, ?_, by simp; omega⟩
  rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right h, ByteArray.extract_append_extract,
    Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right k, ByteArray.extract_zero_size]

/-- What is found in an expression is found wherever it stands, and with any fuel that suffices. -/
theorem mentions_local {e b : ByteArray} {p : Nat} (stands : At b p e) (n m : Nat) : ∀ {i : Nat} {found ms ms' : List Mention} {q q' : Nat},
    getMentions 0 n found e i = .ok (ms, q) → getMentions p m found b (p+i) = .ok (ms', q') → ms' = ms := by
  induction n generalizing m with
  | zero => intro i found ms ms' q q' h; exact absurd h get_fail
  | succ n ih =>
    intro i found ms ms' q q' h h'
    cases m with
    | zero => exact absurd h' get_fail
    | succ m =>
      by_cases last : e[i]? = some 0x0b
      · have there : b[p+i]? = some 0x0b := by
          have lt : i < e.size := Decidable.byContradiction fun c => by rw [getElem?_neg e i c] at last; cases last
          rw [stands.get i lt, ← last, getElem?_pos e i lt]
        unfold getMentions at h h'
        rw [ite_eq_left last] at h
        rw [ite_eq_left there] at h'
        cases h; cases h'; rfl
      · obtain ⟨c, r, one, rest⟩ := getMentions_step last h
        have moved := Local.constant _ _ _ _ _ _ one stands
        have other : b[p+i]? ≠ some 0x0b := by
          have lt : i < e.size := Decidable.byContradiction fun c => by
            simp [constant, Codec.choice, Codec.byte, Get.byte, Bind.bind, c] at one
          rw [stands.get i lt, ← getElem?_pos e i lt]
          exact last
        obtain ⟨c', r', one', rest'⟩ := getMentions_step other h'
        cases one'.symm.trans moved
        have : p+i+1-p = i+1-0 ∧ p+r-p = r-0 := by omega
        rw [this.1, this.2] at rest'
        exact ih m rest rest'

private theorem locate_many {g : Get α} {bytes : α → ByteArray} {b : ByteArray} (n : Nat) {p q : Nat} {xs ys : Array α} {zs : Array (Nat × α)}
    (same : zs.toList.map (·.2) = xs.toList) (h : g.many n xs b p = .ok (ys, q)) :
    ∃ ws, (located g bytes).many n zs b p = .ok (ws, q) ∧ ws.toList.map (·.2) = ys.toList := by
  induction n generalizing p xs zs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    exact ⟨zs, rfl, same⟩
  | succ n ih =>
    obtain ⟨x, r, a, h⟩ := get_bind.1 h
    obtain ⟨ws, run, rest⟩ := ih (zs := zs.push (r-(bytes x).size, x)) (by simp [same]) h
    exact ⟨ws, get_bind.2 ⟨_, r, by unfold located; rw [a], run⟩, rest⟩

/-- A list can also be read with the places of its items. -/
theorem locate_vec {g : Get α} (bytes : α → ByteArray) {b : ByteArray} {p q : Nat} {ys : Array α} (h : vec g b p = .ok (ys, q)) :
    ∃ ws, vec (located g bytes) b p = .ok (ws, q) ∧ ws.toList.map (·.2) = ys.toList := by
  obtain ⟨n, r, a, h⟩ := get_bind.1 h
  obtain ⟨ws, run, rest⟩ := locate_many (zs := #[]) n (by simp) h
  exact ⟨ws, get_bind.2 ⟨n, r, a, run⟩, rest⟩

/-- A section that a file can leave out. -/
theorem find_whole {c : Codec (Array α)} {what : String} {part : Option ByteArray} {vs : Array α} (h : c.block.find what part = .ok vs) :
    (part = none ∧ vs = #[]) ∨ ∃ b, part = some b ∧ c.get b 0 = .ok (vs, b.size) := by
  unfold Block.find at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · rename_i b
    refine .inr ⟨b, rfl, ?_⟩
    have h := label_ok h
    obtain ⟨⟨v, stop⟩, got, h⟩ := bind_ok.1 h
    obtain ⟨_, fits, h⟩ := bind_ok.1 h
    cases h
    have : stop = b.size := by simpa [require] using fits
    rw [got, this]

theorem lookup_kept (parts : List WasmLink.Tables.Part) {id : UInt8} (known : id ≠ 0) : (parts.filter (·.1 != 0)).lookup id = parts.lookup id := by
  induction parts with
  | nil => rfl
  | cons x parts ih =>
    obtain ⟨i, b⟩ := x
    by_cases z : i = 0
    · subst z
      simp [List.lookup_cons, ih, beq_eq_false_iff_ne.mpr known]
    · simp [List.lookup_cons, ih, z]

theorem unsigned_small (bits : Nat) (pos : 0 < bits) {b : ByteArray} {p v q : Nat} (h : getUnsigned bits b p = .ok (v, q)) : v < 2^bits :=
  ((getUnsigned_iff bits pos b p v q).1 h).1

/-- A section has fewer than 2^32 bytes, since its size has 32 bits. -/
theorem frames_small {b : ByteArray} {parts : Array WasmLink.Tables.Part} (h : frames.get b = .ok parts) : ∀ p ∈ parts.toList, p.2.size < 2^32 := by
  have go (n : Nat) : ∀ {found parts : Array WasmLink.Tables.Part} {p q : Nat}, (∀ p ∈ found.toList, p.2.size < 2^32) →
      (Codec.pair .byte .blob).get.fill n found b p = .ok (parts, q) → ∀ p ∈ parts.toList, p.2.size < 2^32 := by
    induction n with
    | zero => intro found parts p q all h; unfold Get.fill at h; split at h <;> cases h; exact all
    | succ n ih =>
      intro found parts p q all h
      unfold Get.fill at h
      split at h
      · cases h; exact all
      · obtain ⟨x, r, one, rest⟩ := get_bind.1 h
        refine ih ?_ rest
        intro y mem
        rcases (by simpa using mem : y ∈ found ∨ y = x) with old | rfl
        · exact all y (by simpa using old)
        · obtain ⟨_, _, _, one⟩ := get_bind.1 one
          obtain ⟨w, _, two, one⟩ := get_bind.1 one
          cases one
          obtain ⟨m, _, size, two⟩ := get_bind.1 two
          have := unsigned_small 32 (by decide) size
          unfold Get.bytes at two
          split at two <;> cases two
          simp only [ByteArray.size_extract]
          omega
  obtain ⟨x, got, h⟩ := CoreLink.bind_ok.1 h
  cases h
  exact go _ (by simp) got

end WasmLink.Parse
