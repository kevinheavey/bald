import WasmLinkInput

/-! Linked contents are the input's bytes with new values in the relocated
fields. `Same` says so without assuming that a field keeps its length, since
a linker may shorten a padded LEB128 number. -/
namespace WasmLink.Meaning
open CoreLink

abbrev Bytes := List UInt8

/-- An unsigned LEB128 number of at most `n` bytes, and what follows it. -/
def uleb : Nat → Bytes → Option (Nat × Bytes)
  | n+1, b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else (uleb n rest).map fun (v, r) => (b.toNat-128+128*v, r)
  | _, _ => none

def sleb : Nat → Bytes → Option (Int × Bytes)
  | n+1, b :: rest =>
    if b.toNat < 64 then some (b.toNat, rest)
    else if b.toNat < 128 then some ((b.toNat : Int)-128, rest)
    else (sleb n rest).map fun (v, r) => ((b.toNat : Int)-128+128*v, r)
  | _, _ => none

/-- A little-endian number of exactly `n` bytes. -/
def fixed : Nat → Bytes → Option (Nat × Bytes)
  | 0, rest => some (0, rest)
  | n+1, b :: rest => (fixed n rest).map fun (v, r) => (b.toNat+256*v, r)
  | _, _ => none

inductive Encoding where
  | uleb | sleb | fixed
  deriving DecidableEq, Repr

/-- How a field is stored, for numbers of `bits` bits. -/
structure Format where
  encoding : Encoding
  bits : Nat
  deriving DecidableEq, Repr

/-- Read a field as an unsigned number below `2^bits`. A signed one is
read modulo `2^bits`, as the instruction holding it does. -/
def Format.read (f : Format) (b : Bytes) : Option (Nat × Bytes) :=
  match f.encoding with
  | .uleb => (Meaning.uleb ((f.bits+6)/7) b).bind fun (v, r) =>
      if v < 2^f.bits then some (v, r) else none
  | .sleb => (Meaning.sleb ((f.bits+6)/7) b).bind fun (v, r) =>
      if -2^(f.bits-1) ≤ v ∧ v < 2^(f.bits-1) then some ((v % 2^f.bits).toNat, r) else none
  | .fixed => Meaning.fixed (f.bits/8) b

/-- How many bytes `read` takes, found without measuring what follows. -/
def Format.length (f : Format) (b : Bytes) : Nat :=
  match f.encoding with
  | .fixed => f.bits/8
  | _ => (b.takeWhile (128 ≤ ·.toNat)).length+1

/-- What a relocated field holds. -/
inductive Role where
  /-- An index in the space of the symbol's kind. A global index of a function
  or data symbol names a global that holds its address. -/
  | func | global | table | tag | type
  /-- A memory address, plus the addend. -/
  | address
  /-- The same, less `__memory_base`, `__tls_base` or the field's own address. -/
  | fromBase | fromThread | fromHere
  /-- The table entry that is a function's address, or that less `__table_base`. -/
  | slot | slotFromBase
  deriving DecidableEq, Repr

/-- The format and role of each R_WASM type that code or data can use.
FUNCTION_OFFSET and SECTION_OFFSET occur only in debug sections. -/
def field? : Nat → Option (Format × Role)
  | 0 => some (⟨.uleb, 32⟩, .func)
  | 1 => some (⟨.sleb, 32⟩, .slot)
  | 2 => some (⟨.fixed, 32⟩, .slot)
  | 3 => some (⟨.uleb, 32⟩, .address)
  | 4 => some (⟨.sleb, 32⟩, .address)
  | 5 => some (⟨.fixed, 32⟩, .address)
  | 6 => some (⟨.uleb, 32⟩, .type)
  | 7 => some (⟨.uleb, 32⟩, .global)
  | 10 => some (⟨.uleb, 32⟩, .tag)
  | 11 => some (⟨.sleb, 32⟩, .fromBase)
  | 12 => some (⟨.sleb, 32⟩, .slotFromBase)
  | 13 => some (⟨.fixed, 32⟩, .global)
  | 14 => some (⟨.uleb, 64⟩, .address)
  | 15 => some (⟨.sleb, 64⟩, .address)
  | 16 => some (⟨.fixed, 64⟩, .address)
  | 17 => some (⟨.sleb, 64⟩, .fromBase)
  | 18 => some (⟨.sleb, 64⟩, .slot)
  | 19 => some (⟨.fixed, 64⟩, .slot)
  | 20 => some (⟨.uleb, 32⟩, .table)
  | 21 => some (⟨.sleb, 32⟩, .fromThread)
  | 23 => some (⟨.fixed, 32⟩, .fromHere)
  | 24 => some (⟨.sleb, 64⟩, .slotFromBase)
  | 25 => some (⟨.sleb, 64⟩, .fromThread)
  | 26 => some (⟨.fixed, 32⟩, .func)
  | 27 => some (⟨.fixed, 64⟩, .fromHere)
  | _ => none

/-- The `n` bytes Bald leaves before a function's final `end` as room for later
edits: `i32.const 0`, `drop` and `nop`s, or only `nop`s if there is no room for
the others. They do nothing. -/
def room (n : Nat) : Bytes :=
  if n < 4 then .replicate n 0x01 else [0x41, 0x80, 0x00, 0x1a] ++ .replicate (n-4) 0x01

/-- Whether the byte before a field starts a block, a loop, an `if`, a `try` or a `try_table`. The type after it is read as a signed
number, as small negative ones stand for types that need no index. -/
def opens (before : Bytes) : Bool := before.getLast?.any fun c => [0x02, 0x03, 0x04, 0x06, 0x1f].contains c

/-- `Same code at input fixups output values`: from position `at`, `output` is
`input` with each field replaced by an encoding of the value listed for it.
In code, `room` may come before the final `end`. -/
inductive Same (code : Bool) : Nat → Bytes → List Fixup → Bytes → List (Fixup × Nat) → Prop where
  | rest : Same code start bytes [] bytes []
  | room : code = true → Same code start (bytes ++ [0x0b]) [] (bytes ++ room n ++ [0x0b]) []
  | field {gap old new : Bytes} {f : Format} :
      fx.offset = start+gap.length →
      (field? fx.kind).map (·.1) = some f →
      f.read old = some (was, []) →
      f.read new = some (value, []) →
      (fx.kind = 6 → opens gap = true → sleb 5 new = some ((value : Int), [])) →
      Same code (fx.offset+old.length) input fixups output values →
      Same code start (gap++old++input) (fx :: fixups) (gap++new++output) ((fx, value) :: values)

/-- A value that must exist. -/
def must (o : Option α) (reason : String) : Result α :=
  match o with
  | some a => .ok a
  | none => .error reason

theorem must_ok {o : Option α} {reason a} (h : must o reason = .ok a) : o = some a := by
  cases o <;> cases h; rfl

/-- Read the values out of `output`, or fail if anything else differs. -/
def same (code : Bool) : Nat → Bytes → List Fixup → Bytes → Result (List (Fixup × Nat))
  | _, input, [], output => do
    let bytes := input.dropLast
    require (input = output ∨ code = true ∧ input = bytes ++ [0x0b] ∧
        output = bytes ++ room (output.length-input.length) ++ [0x0b])
      "contents differ outside relocated fields"
    .ok []
  | start, input, fx :: fixups, output => do
    let n := fx.offset-start
    require (start ≤ fx.offset) s!"overlapping fixup at {fx.offset}"
    require (n ≤ input.length ∧ input.take n = output.take n)
      s!"contents differ before the field at {fx.offset}"
    let f ← must ((field? fx.kind).map (·.1)) s!"unsupported relocation type {fx.kind}"
    let old ← must (f.read (input.drop n)) s!"malformed input field at {fx.offset}"
    let new ← must (f.read (output.drop n)) s!"malformed field at {fx.offset}"
    require (fx.kind = 6 → opens (input.take n) = true → sleb 5 (output.drop n) = some ((new.1 : Int), new.2))
      s!"the type of a block reads as something else at {fx.offset}"
    let values ← same code (fx.offset+f.length (input.drop n)) old.2 fixups new.2
    .ok ((fx, new.1) :: values)

theorem uleb_split {n b v r} (h : uleb n b = some (v, r)) :
    ∃ p, b = p ++ r ∧ uleb n p = some (v, []) := by
  induction n generalizing b v with
  | zero => simp [uleb] at h
  | succ n ih =>
    cases b with
    | nil => simp [uleb] at h
    | cons c rest =>
      by_cases hc : c.toNat < 128
      · simp only [uleb, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[c], by simp [h.2], by simp [uleb, h.1, h.1 ▸ hc]⟩
      · simp only [uleb, hc, ite_false, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨w, s, hw, hv, rfl⟩ := h
        obtain ⟨p, hp, hr⟩ := ih hw
        exact ⟨c :: p, by simp [hp], by simp [uleb, hc, hr, hv]⟩

theorem sleb_split {n b v r} (h : sleb n b = some (v, r)) :
    ∃ p, b = p ++ r ∧ sleb n p = some (v, []) := by
  induction n generalizing b v with
  | zero => simp [sleb] at h
  | succ n ih =>
    cases b with
    | nil => simp [sleb] at h
    | cons c rest =>
      by_cases ha : c.toNat < 64
      · simp only [sleb, ha, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[c], by simp [h.2], by simp [sleb, ha, h.1]⟩
      by_cases hc : c.toNat < 128
      · simp only [sleb, ha, hc, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨[c], by simp [h.2], by simp [sleb, ha, hc, h.1]⟩
      · simp only [sleb, ha, hc, ite_false, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨w, s, hw, hv, rfl⟩ := h
        obtain ⟨p, hp, hr⟩ := ih hw
        exact ⟨c :: p, by simp [hp], by simp [sleb, ha, hc, hr, hv]⟩

theorem fixed_split {n b v r} (h : fixed n b = some (v, r)) :
    ∃ p, b = p ++ r ∧ fixed n p = some (v, []) := by
  induction n generalizing b v with
  | zero =>
    simp only [fixed, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [h.2], by simp [fixed, h.1]⟩
  | succ n ih =>
    cases b with
    | nil => simp [fixed] at h
    | cons c rest =>
      simp only [fixed, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨w, s, hw, hv, rfl⟩ := h
      obtain ⟨p, hp, hr⟩ := ih hw
      exact ⟨c :: p, by simp [hp], by simp [fixed, hr, hv]⟩

theorem Format.read_split {f : Format} {b v r} (h : f.read b = some (v, r)) :
    ∃ p, b = p ++ r ∧ f.read p = some (v, []) := by
  unfold Format.read at h ⊢
  split at h
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨w, s, hw, h⟩ := h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨p, hp, hr⟩ := uleb_split hw
    exact ⟨p, hp, by simp [*]⟩
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨w, s, hw, h⟩ := h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨p, hp, hr⟩ := sleb_split hw
    exact ⟨p, hp, by simp [*]⟩
  · exact fixed_split h

theorem uleb_length {n b v r} (h : uleb n b = some (v, r)) :
    (b.takeWhile (128 ≤ ·.toNat)).length+1+r.length = b.length := by
  induction n generalizing b v with
  | zero => simp [uleb] at h
  | succ n ih =>
    cases b with
    | nil => simp [uleb] at h
    | cons c rest =>
      by_cases hc : c.toNat < 128
      · simp only [uleb, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        simp [Nat.not_le.mpr hc, h.2, Nat.add_comm]
      · simp only [uleb, hc, ite_false, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨w, s, hw, -, rfl⟩ := h
        have := ih hw
        simp only [List.takeWhile_cons, Nat.not_lt.mp hc, decide_true, ite_true, List.length_cons]
        omega

theorem sleb_length {n b v r} (h : sleb n b = some (v, r)) :
    (b.takeWhile (128 ≤ ·.toNat)).length+1+r.length = b.length := by
  induction n generalizing b v with
  | zero => simp [sleb] at h
  | succ n ih =>
    cases b with
    | nil => simp [sleb] at h
    | cons c rest =>
      by_cases ha : c.toNat < 64
      · simp only [sleb, ha, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        simp [show ¬ 128 ≤ c.toNat by omega, h.2, Nat.add_comm]
      by_cases hc : c.toNat < 128
      · simp only [sleb, ha, hc, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        simp [Nat.not_le.mpr hc, h.2, Nat.add_comm]
      · simp only [sleb, ha, hc, ite_false, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨w, s, hw, -, rfl⟩ := h
        have := ih hw
        simp only [List.takeWhile_cons, Nat.not_lt.mp hc, decide_true, ite_true, List.length_cons]
        omega

theorem fixed_length {n b v r} (h : fixed n b = some (v, r)) : n+r.length = b.length := by
  induction n generalizing b v with
  | zero =>
    simp only [fixed, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]
  | succ n ih =>
    cases b with
    | nil => simp [fixed] at h
    | cons c rest =>
      simp only [fixed, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨w, s, hw, -, rfl⟩ := h
      have := ih hw
      simp only [List.length_cons]
      omega

theorem Format.read_length {f : Format} {b v r} (h : f.read b = some (v, r)) :
    f.length b+r.length = b.length := by
  unfold Format.read at h
  unfold Format.length
  split at h
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨w, s, hw, h⟩ := h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl⟩ := h
    simpa [*] using uleb_length hw
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨w, s, hw, h⟩ := h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl⟩ := h
    simpa [*] using sleb_length hw
  · simpa [*] using fixed_length h

theorem same_sound {code start input fixups output values}
    (h : same code start input fixups output = .ok values) : Same code start input fixups output values := by
  induction fixups generalizing start input output values with
  | nil =>
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    cases h
    rcases of_decide_eq_true (require_ok.mp h1) with h | ⟨hc, hi, ho⟩
    · exact h ▸ .rest
    · rw [hi, ho]
      exact .room hc
  | cons fx fixups ih =>
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    obtain ⟨_, h2, h⟩ := bind_ok.mp h
    obtain ⟨f, hf, h⟩ := bind_ok.mp h
    obtain ⟨⟨was, input'⟩, hi, h⟩ := bind_ok.mp h
    obtain ⟨⟨value, output'⟩, ho, h⟩ := bind_ok.mp h
    obtain ⟨_, h3, h⟩ := bind_ok.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    cases h
    have hle : start ≤ fx.offset := by simpa using require_ok.mp h1
    have hgap : fx.offset-start ≤ input.length ∧
        input.take (fx.offset-start) = output.take (fx.offset-start) := by simpa using require_ok.mp h2
    obtain ⟨old, hold, hor⟩ := Format.read_split (must_ok hi)
    obtain ⟨new, hnew, hnr⟩ := Format.read_split (must_ok ho)
    have hin : input = input.take (fx.offset-start) ++ old ++ input' := by
      rw [List.append_assoc, ← hold, List.take_append_drop]
    have hout : output = input.take (fx.offset-start) ++ new ++ output' := by
      rw [hgap.2, List.append_assoc, ← hnew, List.take_append_drop]
    have hlen : f.length (input.drop (fx.offset-start)) = old.length := by
      have := Format.read_length (must_ok hi)
      have h2 := congrArg List.length hold
      rw [List.length_append] at h2
      omega
    have hrest' := ih hrest
    simp only [hlen] at hrest'
    have signed : fx.kind = 6 → opens (input.take (fx.offset-start)) = true → sleb 5 new = some ((value : Int), []) := fun k o => by
      obtain ⟨p, hp, hs⟩ := sleb_split (of_decide_eq_true (require_ok.mp h3) k o)
      rwa [List.append_cancel_right (hnew.symm.trans hp)]
    have := Same.field (gap := input.take (fx.offset-start)) (start := start) (fx := fx)
      (by rw [List.length_take]; omega) (must_ok hf) hor hnr signed hrest'
    rw [← hin, ← hout] at this
    exact this

end WasmLink.Meaning
