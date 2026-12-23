import SystemLinkMachine
import SystemLinkX86
import LinkPlan
import LinkObjects

/-! A section with its fields written by the reference's step, and what a static
link asks of the same fields. Neither side depends on a translation of Rust. -/
open Relr Relr.Store LinkLayout LinkPlan

namespace Apply

/-- A field of the reference: `Image.fields` gives its rule and its value, and
`at_` is its offset in the section. -/
structure Field where
  at_ : Nat
  rule : SystemLink.Rule
  value : Int

/-- The reference's step for a field, in `Image.body`. -/
def Field.put (b : ByteArray) (f : Field) : CoreLink.Result ByteArray :=
  CoreLink.Patch.put b f.at_ (SystemLink.Machine.x86.store f.rule.width (f.rule.insert (SystemLink.Machine.x86.read b f.at_ f.rule.width) f.value))

/-- The rule of a field of a static link. -/
def ruleOf : Kind → SystemLink.Rule
  | .abs64 => .whole .address 8 .wrap
  | .pc32 => .whole .relative 4 .signed
  | .plt32 => .whole .branch 4 .signed
  | .abs32 => .whole .address 4 .unsigned
  | .signed32 => .whole .address 4 .signed
  | .abs16 => .whole .address 2 .either
  | .pc16 => .whole .relative 2 .signed
  | .abs8 => .whole .address 1 .either
  | .pc8 => .whole .relative 1 .signed
  | .pc64 => .whole .relative 8 .wrap
  | .size32 => .whole .size 4 .unsigned
  | .size64 => .whole .size 8 .wrap
  | .literal => .whole .address 1 .unsigned

/-- The two references give a relocation type the same rule. -/
theorem rule_kind {c : Nat} {k : Kind} (h : LinkObjects.kindOf c = .ok k) : SystemLink.X86.rule c = some (ruleOf k) := by
  unfold LinkObjects.kindOf at h
  split at h <;> cases h <;> rfl

/-- The field of the other reference for this one. -/
def fieldOf (start : Nat) (x : LinkLayout.Field) : Field :=
  ⟨x.file - start, ruleOf x.kind, SystemLink.reduce (ruleOf x.kind).fit x.expression⟩

theorem rule_width (k : Kind) : (ruleOf k).width = k.form.width := by cases k <;> rfl

/-- The addresses that this field mentions are those of its target. -/
def Names (m : SystemLink.Meaning) (x : LinkLayout.Field) : Prop :=
  if x.kind.isSize then m.size = x.target else if x.kind = .plt32 then m.branch = x.target else m.symbol = x.target

/-- `Known.field` in ApplySection is this field when the lookups find the target. -/
theorem field_known {m : SystemLink.Meaning} {x : LinkLayout.Field} {start at_ : Nat} (names : Names m x)
    (here : x.file = start + at_) (real : x.kind ≠ .literal) :
    (⟨at_, ruleOf x.kind, SystemLink.reduce (ruleOf x.kind).fit ((ruleOf x.kind).value.compute m x.addend x.place)⟩ : Field) = fieldOf start x := by
  have offset : x.file - start = at_ := by omega
  unfold fieldOf
  rw [offset]
  congr 2
  unfold Names at names
  unfold LinkLayout.Field.expression LinkLayout.Field.base
  cases k : x.kind <;> simp_all [ruleOf, SystemLink.Rule.whole, SystemLink.Value.compute, Kind.isSize]

/-- The two references accept the same values in a field. -/
theorem holds_admit (k : Kind) (real : k ≠ .literal) (x : Int) :
    (ruleOf k).holds (SystemLink.reduce (ruleOf k).fit x) = k.form.admit x := by
  apply Bool.eq_iff_iff.mpr
  cases k <;> first | exact absurd rfl real | skip
  all_goals
    simp only [ruleOf, SystemLink.Rule.whole, SystemLink.Rule.holds, SystemLink.reduce, CoreLink.Patch.Fit.within, Kind.form, Form.admit,
      signed64, modulus, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.reduceMul, Nat.reduceSub, Int.reducePow, Int.reduceNeg,
      Int.natCast_zero, Int.natCast_one, Int.add_zero, Int.emod_one, and_true]
  all_goals try (split <;> omega)
  all_goals omega

/-! ## Bytes -/

theorem byte_at (b : ByteArray) (p : Nat) : Relr.Elf.bytes b p = (b.data[p]?.map UInt8.toNat).getD 0 := by
  unfold Relr.Elf.bytes
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem h]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem digits_octets (w n : Nat) : (Relr.Elf.digits w n).map UInt8.toNat = octets w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [Relr.Elf.digits, List.map_cons, ih, octets]
    congr 1

theorem read_small (b : ByteArray) (p n : Nat) : Relr.Elf.number b p n < 2 ^ (8 * n) := by
  have go (l : List Nat) (all : ∀ x ∈ l, x < 256) : value l < 2 ^ (8 * l.length) := by
    induction l with
    | nil => simp [value]
    | cons x l ih =>
      have := all x (by simp)
      have := ih fun y m => all y (by simp [m])
      rw [value, List.length_cons, show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add]
      omega
  have h := go (read (Relr.Elf.bytes b) p n) (by
    intro x m
    simp only [Relr.Store.read, List.mem_map] at m
    obtain ⟨i, _, rfl⟩ := m
    unfold Relr.Elf.bytes
    split
    · exact UInt8.toNat_lt _
    · omega)
  rwa [read_length] at h

theorem insert_wide {old : Nat} (v : SystemLink.Value) (w : Nat) (f : SystemLink.Fit) (y : Int) (small : old < 2 ^ (8 * w)) :
    (SystemLink.Rule.whole v w f).insert old y = (y % 2 ^ (8 * w)).toNat := by
  simp only [SystemLink.Rule.whole, SystemLink.Rule.insert, SystemLink.Shape.apply, List.foldl_cons, List.foldl_nil, SystemLink.Part.erase,
    SystemLink.Part.read, SystemLink.Part.take, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt small,
    Nat.sub_self, Nat.zero_add]
  simp

theorem insert_bits (k : Kind) (old : Nat) (x : Int) (small : old < 2 ^ (8 * k.form.width)) :
    (ruleOf k).insert old (SystemLink.reduce (ruleOf k).fit x) = k.form.bits x := by
  cases k <;> simp only [ruleOf, Kind.form, Form.width] at small ⊢ <;> rw [insert_wide _ _ _ _ small] <;>
    simp only [SystemLink.Rule.whole, SystemLink.reduce, Form.bits, Form.width, Nat.reduceMul, Nat.reduceSub, Int.reducePow] <;> omega

/-- The two fields store the same bytes, and both or neither fit. -/
structure Field.Like (f g : Field) : Prop where
  put (b : ByteArray) : Field.put b f = Field.put b g
  holds : f.rule.holds f.value = g.rule.holds g.value

/-- A field of the thread pointer's offset, which the other reference reads as an address less the pointer
(`LinkReference.Tls.lower`). The code is R_X86_64_TPOFF64 or R_X86_64_TPOFF32. -/
theorem field_thread {m : SystemLink.Meaning} {x : LinkLayout.Field} {start at_ : Nat} {a : Int} {code : Nat} {rule : SystemLink.Rule}
    (pair : (code = 18 ∧ x.kind = .abs64) ∨ (code = 23 ∧ x.kind = .signed32)) (known : SystemLink.X86.rule code = some rule)
    (target : m.symbol = x.target) (addend : x.addend = signed64 (a - m.thread)) (here : x.file = start + at_) :
    (⟨at_, rule, SystemLink.reduce rule.fit (rule.value.compute m a x.place)⟩ : Field).Like (fieldOf start x) := by
  have offset : x.file - start = at_ := by omega
  have small (b : ByteArray) (p n : Nat) : SystemLink.Machine.x86.read b p n < 2 ^ (8 * n) := read_small b p n
  have value : x.expression = x.target + signed64 (a - m.thread) := by
    unfold LinkLayout.Field.expression LinkLayout.Field.base
    rcases pair with ⟨_, kind⟩ | ⟨_, kind⟩ <;> simp [kind, addend]
  unfold fieldOf
  rw [offset, value]
  rcases pair with ⟨rfl, kind⟩ | ⟨rfl, kind⟩ <;> cases known
  · refine ⟨fun b => ?_, by rw [kind]; simp [ruleOf, SystemLink.Rule.whole, SystemLink.Rule.holds, CoreLink.Patch.Fit.within]⟩
    unfold Field.put
    simp only [kind, ruleOf, show ∀ v f, (SystemLink.Rule.whole v 8 f).width = 8 from fun _ _ => rfl]
    rw [insert_wide _ _ _ _ (small b at_ 8), insert_wide _ _ _ _ (small b at_ 8)]
    congr 3
    simp only [SystemLink.Rule.whole, SystemLink.Value.compute, SystemLink.reduce, target, signed64, modulus, Nat.reduceMul, Int.reducePow]
    split <;> omega
  · have same : SystemLink.reduce (.signed : SystemLink.Fit) (SystemLink.Value.threadOffset.compute m a x.place) =
        SystemLink.reduce .signed (x.target + signed64 (a - m.thread)) := by
      simp only [SystemLink.Value.compute, SystemLink.reduce, target, signed64, modulus, Nat.reduceMul, Nat.reduceSub, Int.reducePow]
      split <;> omega
    rw [kind]
    simp only [ruleOf, SystemLink.Rule.whole]
    rw [same]
    exact ⟨fun _ => rfl, rfl⟩

/-- The step stores the field, and leaves the rest of the section. -/
theorem put_write {b c : ByteArray} {start : Nat} {x : LinkLayout.Field} (put : Field.put b (fieldOf start x) = .ok c) :
    c.size = b.size ∧ x.file - start + x.width ≤ b.size ∧
      Relr.Elf.bytes c = applyWrite (Relr.Elf.bytes b) ⟨x.file - start, x.write.bytes⟩ := by
  unfold Field.put fieldOf at put
  dsimp only at put
  rw [insert_bits x.kind _ x.expression (by rw [rule_width]; exact read_small ..), rule_width] at put
  obtain ⟨size, room, here, rest⟩ := CoreLink.Patch.put_exact put
  have data : (SystemLink.Machine.x86.store x.kind.form.width (x.kind.form.bits x.expression)).data.toList.map UInt8.toNat = x.write.bytes :=
    digits_octets _ _
  have long : (SystemLink.Machine.x86.store x.kind.form.width (x.kind.form.bits x.expression)).size = x.width :=
    Relr.Elf.Format.encode_size ..
  rw [long] at room here rest
  refine ⟨size, room, ?_⟩
  funext p
  by_cases inside : x.file - start ≤ p ∧ p < x.file - start + x.width
  · rw [changed _ _ _ (by rw [Field.length]; exact inside)]
    have at_ : c.data[p]? = (c.extract (x.file - start) (x.file - start + x.width)).data[p - (x.file - start)]? := by
      have cs : c.data.size = b.size := size
      rw [ByteArray.data_extract, Array.getElem?_extract, ite_eq_left (by omega)]
      congr 1; omega
    rw [byte_at, at_, here]
    simp only [← data, ← Array.getElem?_toList, List.getElem_map]
    rw [List.getElem?_eq_getElem]; rfl
  · rw [unchanged _ _ _ (by rw [Field.length]; dsimp only; omega), byte_at, byte_at, rest p (by omega)]

/-- All steps store their fields, if these do not overlap. -/
theorem puts_hold {start : Nat} {xs : List LinkLayout.Field} {b c : ByteArray} (after : ∀ x ∈ xs, start ≤ x.file)
    (apart : xs.Pairwise LinkLayout.Field.apart) (run : (xs.map (fieldOf start)).foldlM Field.put b = .ok c) :
    c.size = b.size ∧ (∀ x ∈ xs, x.file - start + x.width ≤ b.size ∧ read (Relr.Elf.bytes c) (x.file - start) x.width = x.write.bytes) ∧
      ∀ p, (∀ x ∈ xs, p < x.file - start ∨ x.file - start + x.width ≤ p) → c.data[p]? = b.data[p]? := by
  induction xs generalizing b with
  | nil =>
    cases run
    exact ⟨rfl, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at apart
    rw [List.map_cons, List.foldlM_cons] at run
    cases one : Field.put b (fieldOf start x) with
    | error => rw [one] at run; cases run
    | ok d =>
      rw [one] at run
      obtain ⟨size, room, is⟩ := put_write one
      obtain ⟨size', all, rest⟩ := ih (fun y m => after y (List.mem_cons_of_mem _ m)) apart.2 run
      have first := after x (by simp)
      have clear : ∀ y ∈ xs, x.file - start + x.width ≤ y.file - start ∨ y.file - start + y.width ≤ x.file - start := by
        intro y m
        have a := apart.1 y m
        have := after y (List.mem_cons_of_mem _ m)
        unfold LinkLayout.Field.apart at a
        omega
      refine ⟨size'.trans size, ?_, ?_⟩
      · intro y m
        rcases List.mem_cons.mp m with rfl | m
        · refine ⟨room, ?_⟩
          have same : Relr.Store.read (Relr.Elf.bytes c) (y.file - start) y.width = Relr.Store.read (Relr.Elf.bytes d) (y.file - start) y.width := by
            apply List.ext_getElem (by simp)
            intro i h _
            rw [read_at, read_at, byte_at, byte_at, rest _ fun z mz => by
              have := clear z mz
              rw [read_length] at h
              omega]
          rw [same, is]
          have w := read_write (Relr.Elf.bytes b) ⟨y.file - start, y.write.bytes⟩
          rwa [LinkLayout.Field.length] at w
        · obtain ⟨room', held⟩ := all y m
          exact ⟨size ▸ room', held⟩
      · intro p out
        rw [rest p fun y m => out y (List.mem_cons_of_mem _ m)]
        obtain ⟨_, _, _, keep⟩ := CoreLink.Patch.put_exact one
        apply keep
        have long : (SystemLink.Machine.x86.store (fieldOf start x).rule.width ((fieldOf start x).rule.insert
            (SystemLink.Machine.x86.read b (fieldOf start x).at_ (fieldOf start x).rule.width) (fieldOf start x).value)).size = x.width :=
          (Relr.Elf.Format.encode_size ..).trans (rule_width _)
        rw [long]
        exact out x (by simp)

end Apply
