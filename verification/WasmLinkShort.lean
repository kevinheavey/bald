import WasmLinkFill
import WasmLinkFilled
import WasmLinkValidFill

/-! `--compress-relocations`: a body whose fields have the shortest numbers has the contents that the claim asks for if the one with padded
numbers does. -/
namespace WasmLink.Meaning
open CoreLink

private theorem list_unsigned (n : Nat) : (putUnsigned n).toList = numberBytes n := by rw [toList_data]; rfl
private theorem list_signed (n : Int) : (putSigned n).toList = signedBytes n := by rw [toList_data]; rfl

/-- A number that isn't negative reads the same as an unsigned one, whichever way it was written. -/
theorem uleb_signed : ∀ {k : Nat} {n : Int} {rest : Bytes}, 0 ≤ n → n < 64*128^k → uleb (k+1) (signedBytes n++rest) = some (n.toNat, rest)
  | k, n, rest, low, high => by
    rw [signedBytes_eq]
    split
    · have e : (UInt8.ofNat (n%128).toNat).toNat = (n%128).toNat := by simp; omega
      simp only [List.cons_append, List.nil_append, uleb, e]
      rw [ite_eq_left (by omega)]
      exact congrArg some (Prod.ext (by show (n%128).toNat = _; omega) rfl)
    · have e : (UInt8.ofNat ((n%128).toNat+128)).toNat = (n%128).toNat+128 := by simp; omega
      cases k with
      | zero => simp at high; omega
      | succ k =>
        rw [Int.pow_succ] at high
        have := uleb_signed (k := k) (n := n/128) (rest := rest) (by omega) (by omega)
        rw [List.cons_append, uleb, e, ite_eq_right (by omega), this]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

/-- An engine reads the shortest number of a field as it reads the padded one. -/
theorem read_short {k : Nat} {r : Rule} {f : Format} {role : Role} (known : rule k = some r) (same : field? k = some (f, role)) (leb : r.field.leb = true)
    {v : Int} (type : k = 6 → 0 ≤ v ∧ v < 2^31) : f.read (r.short v).toList = some ((v % 2^f.bits).toNat, []) := by
  have cong := number_congr r.field v
  have range := number_range r.field v
  unfold Rule.short
  generalize r.field.number v = n at cong range ⊢
  unfold rule at known
  unfold field? at same
  split at known <;> cases known <;> cases same <;> cases leb
  all_goals
    simp only [uleb32, sleb32, uleb64, sleb64, Field.bits, ite_true, ite_false, Bool.false_eq_true, Format.read, List.isEmpty_cons, or_false, or_true,
      List.isEmpty_nil, list_unsigned, list_signed] at cong range ⊢
  all_goals
    first
    | -- An unsigned number.
      (obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
       have := uleb_number (k := 4) (n := m) (rest := []) (by omega)
       rw [List.append_nil] at this
       simp only [Int.toNat_natCast, show (32+6)/7 = 4+1 from rfl, this, Option.bind_some]
       rw [ite_eq_left (by omega)]
       exact congrArg some (Prod.ext (by show m = _; omega) rfl))
    | (obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
       have := uleb_number (k := 9) (n := m) (rest := []) (by omega)
       rw [List.append_nil] at this
       simp only [Int.toNat_natCast, show (64+6)/7 = 9+1 from rfl, this, Option.bind_some]
       rw [ite_eq_left (by omega)]
       exact congrArg some (Prod.ext (by show m = _; omega) rfl))
    | -- The number of a type, whose sign is clear.
      (have := type rfl
       have e : n = v := by omega
       subst e
       have := uleb_signed (k := 4) (n := n) (rest := []) (by omega) (by omega)
       rw [List.append_nil] at this
       simp only [show (32+6)/7 = 4+1 from rfl, this, Option.bind_some]
       rw [ite_eq_left (by omega)]
       exact congrArg some (Prod.ext (by show n.toNat = _; omega) rfl))
    | (have := sleb_signed (k := 4) (n := n) (rest := []) (by omega) (by omega)
       rw [List.append_nil] at this
       simp only [show (32+6)/7 = 4+1 from rfl, this, Option.bind_some]
       rw [ite_eq_left (by omega)]
       exact congrArg some (Prod.ext (by show (n % 2^32).toNat = _; omega) rfl))
    | (have := sleb_signed (k := 9) (n := n) (rest := []) (by omega) (by omega)
       rw [List.append_nil] at this
       simp only [show (64+6)/7 = 9+1 from rfl, this, Option.bind_some]
       rw [ite_eq_left (by omega)]
       exact congrArg some (Prod.ext (by show (n % 2^64).toNat = _; omega) rfl))

/-- The bytes of a field once its number is as short as it can be. Other fields have a fixed width. -/
def _root_.WasmLink.Rule.brief (r : Rule) (v : Int) : Bytes := if r.field.leb then (r.short v).toList else r.field.encode v

/-- `b` from `p` on, with the shortest numbers in these fields. -/
def shortAll (b : Bytes) : Nat → List (Fixup × Int) → Bytes
  | p, [] => b.drop p
  | p, (fx, v) :: rest => match rule fx.kind with
    | some r => (b.drop p).take (fx.offset-p) ++ r.brief v ++ shortAll b (fx.offset+r.field.width) rest
    | none => b.drop p

theorem read_brief {k : Nat} {r : Rule} {f : Format} {role : Role} (known : rule k = some r) (same : field? k = some (f, role))
    {v : Int} (type : k = 6 → 0 ≤ v ∧ v < 2^31) : f.read (r.brief v) = some ((v % 2^f.bits).toNat, []) := by
  unfold Rule.brief
  split
  · next leb => exact read_short known same leb type
  · exact read_field known same v

/-- The output is the input with these numbers, read as before. -/
theorem short_same (code : Bool) {b : Bytes} {p : Nat} {l : List (Fixup × Int)} (h : Whole b p (l.map (·.1))) (start : p ≤ b.length)
    (types : ∀ x ∈ l, x.1.kind = 6 → 0 ≤ x.2 ∧ x.2 < 2^31) :
    Same code p (b.drop p) (l.map (·.1)) (shortAll b p l) (l.map fun x => (x.1, stored x.1 x.2)) := by
  induction l generalizing p with
  | nil => exact .rest
  | cons x rest ih =>
    obtain ⟨fx, v⟩ := x
    obtain ⟨r, f, role, was, known, form, le, room, old, more⟩ := h
    simp only [] at known form le room old more
    have type := types (fx, v) (by simp)
    have value : stored fx v = (v % 2^f.bits).toNat := by simp [stored, form]
    have before : b.drop p = (b.drop p).take (fx.offset-p) ++ (b.drop fx.offset).take r.field.width ++ b.drop (fx.offset+r.field.width) := by
      have one := List.take_append_drop (fx.offset-p) (b.drop p)
      have two := List.take_append_drop r.field.width (b.drop fx.offset)
      rw [List.drop_drop, Nat.add_sub_cancel' le] at one
      rw [List.drop_drop] at two
      rw [List.append_assoc, two, one]
    simp only [shortAll, known, List.map_cons, value]
    conv => arg 3; rw [before]
    refine .field (f := f) (was := was) ?_ (by simp [form]) old (read_brief known form type) ?_ ?_
    · simp; omega
    · intro six _
      obtain ⟨low, high⟩ := type six
      rw [six] at known form
      cases known
      cases form
      show sleb 5 (Rule.short _ v).toList = _
      have number : uleb32.number v = v := number_exact uleb32 v (by simpa [uleb32] using low) (by simp [uleb32, Field.bits]; omega)
      have := sleb_signed (k := 4) (n := v) (rest := []) (by omega) (by omega)
      rw [List.append_nil] at this
      unfold Rule.short
      rw [ite_eq_left (by simp), number, list_signed, this]
      show some (v, ([] : Bytes)) = some ((((v % 2^32).toNat : Nat) : Int), [])
      exact congrArg some (Prod.ext (by show v = _; omega) rfl)
    · have : ((b.drop fx.offset).take r.field.width).length = r.field.width := by simp; omega
      rw [this]
      exact ih more (by omega) fun x hx => types x (by simp [hx])

private theorem list_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by simp [toList_data]

private theorem list_extract (b : ByteArray) (p q : Nat) : (b.extract p q).toList = (b.toList.drop p).take (q-p) := by
  rw [toList_data, toList_data, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- **So that is what the Lean linker writes with short numbers.** -/
theorem fill_short {b : ByteArray} {value : Fixup → Result Int} : ∀ {fs p out o}, fillFrom true b value fs p out = .ok o →
    ∃ l : List (Fixup × Int), l.map (·.1) = fs ∧ (∀ x ∈ l, value x.1 = .ok x.2) ∧ o.toList = out.toList ++ shortAll b.toList p l := by
  intro fs
  induction fs with
  | nil =>
    intro p out o run
    cases run
    refine ⟨[], rfl, nofun, ?_⟩
    rw [list_append, list_extract]
    exact congrArg _ (List.take_of_length_le (by rw [List.length_drop, toList_data]; simp))
  | cons fx fs ih =>
    intro p out o run
    rw [fillFrom] at run
    split at run
    · cases run
    · next r known =>
      obtain ⟨v, hv, run⟩ := CoreLink.bind_ok.1 run
      obtain ⟨_, _, run⟩ := CoreLink.bind_ok.1 run
      obtain ⟨l, names, values, is⟩ := ih run
      refine ⟨(fx, v) :: l, by simp [names], List.forall_mem_cons.mpr ⟨hv, values⟩, ?_⟩
      rw [is, list_append, list_append, list_extract]
      simp only [shortAll, known, List.append_assoc]
      congr 2
      congr 1
      unfold Rule.encode Rule.brief
      cases r.field.leb with
      | true => simp
      | false => simp [toList_data]

/-- **Contents with short numbers.** A body that the Lean linker's rule for `--compress-relocations` writes with Bald's numbers is what the claim
asks for. -/
theorem Records.Fits.contents_short {r : Records} {l : Link} {out : Module} {im : Image} {fields : Nat → Fixup → Prop} (h : r.Fits l out im fields)
    {f : Nat} {input output : ByteArray} {fixups : List Fixup} (whole : Whole input.toList 0 fixups)
    {value : Fixup → Result Int} (run : fillFrom true input value fixups 0 .empty = .ok output)
    (values : ∀ fx ∈ fixups, ∀ v, value fx = .ok v → r.field (r.object f) none fx = some v ∧ (fx.kind = 6 → 0 ≤ v ∧ v < 2^31))
    (claims : ∀ fx ∈ fixups, r.Fills f none fx → ∃ c, l.claim im f none fx = .ok c ∧ ∀ t, c.thing? = some t → (im.at t).isSome = true)
    (plain : ∀ fx ∈ fixups, Plain fx) (mine : ∀ fx ∈ fixups, fields f fx) : l.Contents out im true f 0 input.toList fixups output.toList := by
  obtain ⟨filled, rfl, is, written⟩ := fill_short run
  have inside : ∀ x ∈ filled, x.1 ∈ filled.map (·.1) := fun x mem => List.mem_map_of_mem mem
  have value_ := fun x mem => values x.1 (inside x mem) x.2 (is x mem)
  have same := short_same true whole (Nat.zero_le _) fun x mem => (value_ x mem).2
  rw [show ByteArray.empty.toList = [] by rw [toList_data]; rfl, List.nil_append] at written
  rw [written]
  exact h.contents_of (code := true) (data := none) (by simpa using same) (fun _ _ => .inl ⟨rfl, rfl⟩)
    (fun x mem => claims _ (inside x mem) ⟨none, x.2, rfl, (value_ x mem).1⟩) (fun x mem => plain _ (inside x mem))
    (fun x mem => mine _ (inside x mem)) fun x mem => (value_ x mem).1

#print axioms Records.Fits.contents_short
#print axioms fill_short
#print axioms short_same
end WasmLink.Meaning
