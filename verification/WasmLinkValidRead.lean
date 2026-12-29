import WasmLinkValidCode

/-! The readers of instructions only look at the bytes that they take. So an instruction is read the same way wherever
its bytes stand, which is what lets a linker move code. -/
namespace WasmLink
open CoreLink Tables

/-- What is left to read at a position. -/
def left (b : ByteArray) (p : Nat) : List UInt8 := b.data.toList.drop p

theorem left_append {b p} {s r : List UInt8} (h : left b p = s++r) : left b (p+s.length) = r := by
  rw [left, ← List.drop_drop, ← left, h, List.drop_left]

theorem left_cons {b p c r} (h : left b p = c::r) : left b (p+1) = r := left_append (s := [c]) h

theorem left_bound {b p c r} (h : left b p = c::r) : p < b.size := by
  have := congrArg List.length h
  simp only [left, List.length_drop, List.length_cons, Array.length_toList, ByteArray.size_data] at this
  omega

theorem left_step {b p} {s r : List UInt8} (i : p ≤ b.size) (h : left b p = s++r) : p+s.length ≤ b.size := by
  have := congrArg List.length h
  simp only [left, List.length_drop, List.length_append, Array.length_toList, ByteArray.size_data] at this
  omega

theorem left_length {b p} : (left b p).length = b.size-p := by simp [left]

theorem left_end {b p} (h : p ≤ b.size) (e : left b p = []) : p = b.size := by
  have := left_length (b := b) (p := p)
  rw [e] at this
  simp at this
  omega

/-- `g` reads `v` from the bytes `s`, whatever is around them. -/
def Takes (g : Get α) (s : List UInt8) (v : α) : Prop := ∀ b p r, p ≤ b.size → left b p = s++r → g b p = .ok (v, p+s.length)

/-- What `g` reads depends only on the bytes that it takes. -/
def Local (g : Get α) : Prop := ∀ b p v q, g b p = .ok (v, q) → ∃ s, left b p = s++left b q ∧ q = p+s.length ∧ Takes g s v

theorem get_bind {g : Get α} {f : α → Get β} {b p r} : (g >>= f) b p = .ok r ↔ ∃ v q, g b p = .ok (v, q) ∧ f v b q = .ok r := by
  change (match g b p with | .ok (v, q) => f v b q | .error e => .error e) = _ ↔ _
  cases g b p with
  | error e => simp
  | ok x =>
    obtain ⟨v, q⟩ := x
    simp only [Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨v, q, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e, f⟩, h⟩ => e ▸ f ▸ h⟩

theorem get_pure {v : α} {b p r} : (pure v : Get α) b p = .ok r ↔ r = (v, p) := by
  change Except.ok _ = _ ↔ _
  simp only [Except.ok.injEq]; exact eq_comm

theorem get_check {test : Bool} {why b p r} : Get.check test why b p = .ok r ↔ test = true ∧ r = ((), p) := by
  unfold Get.check
  cases test
  · simp [Get.fail]
  · simp only [ite_true, true_and]
    exact get_pure

theorem get_byte {b p c q} : Get.byte b p = .ok (c, q) ↔ left b p = c::left b q ∧ q = p+1 := by
  unfold Get.byte
  constructor
  · intro h
    split at h
    · rename_i i
      cases h
      refine ⟨?_, rfl⟩
      have i' : p < b.data.toList.length := by simpa using i
      rw [left, List.drop_eq_getElem_cons i']
      rfl
    · cases h
  · rintro ⟨h, rfl⟩
    have i := left_bound h
    have i' : p < b.data.toList.length := by simpa using i
    rw [left, List.drop_eq_getElem_cons i'] at h
    rw [dite_eq_left i]
    congr 2
    exact (List.cons.inj h).1

theorem Takes.pure (v : α) : Takes (Pure.pure v) [] v := fun _ _ _ _ _ => rfl

theorem Takes.bind {g : Get α} {f : α → Get β} (h : Takes g s v) (k : Takes (f v) t w) : Takes (g >>= f) (s++t) w := by
  intro b p r i e
  rw [List.append_assoc] at e
  exact get_bind.mpr ⟨v, _, h b p _ i e, by rw [k b _ r (left_step i e) (left_append e), List.length_append, Nat.add_assoc]⟩

theorem Takes.bind_pure {g : Get α} {f : α → Get β} (h : Takes g s v) (k : f v = Pure.pure w) : Takes (g >>= f) s w := by
  rw [← List.append_nil s]
  exact h.bind (k ▸ Takes.pure w)

theorem Takes.byte (c : UInt8) : Takes Get.byte [c] c := fun _ _ _ _ e => get_byte.mpr ⟨by rw [show [c].length = 1 from rfl, left_cons e]; exact e, rfl⟩

theorem Takes.nat (c : UInt8) : Takes Decode.byte [c] c.toNat := (Takes.byte c).bind_pure rfl

theorem Local.pure (v : α) : Local (Pure.pure v) := by
  intro b p w q h
  cases get_pure.mp h
  exact ⟨[], rfl, rfl, .pure v⟩

theorem Local.bind {g : Get α} {f : α → Get β} (h : Local g) (k : ∀ v, Local (f v)) : Local (g >>= f) := by
  intro b p w q e
  obtain ⟨v, r, e, e'⟩ := get_bind.mp e
  obtain ⟨s, hs, rfl, ts⟩ := h _ _ _ _ e
  obtain ⟨t, ht, rfl, tt⟩ := k v _ _ _ _ e'
  exact ⟨s++t, by rw [hs, ht, List.append_assoc], by simp [Nat.add_assoc], ts.bind tt⟩

theorem Local.fail {why} : Local (Get.fail why : Get α) := by
  intro b p w q h
  simp [Get.fail] at h

theorem Local.check {test why} : Local (Get.check test why) := by
  unfold Get.check
  cases test
  · exact .fail
  · exact .pure ()

theorem Local.byte : Local Get.byte := by
  intro b p v q h
  obtain ⟨h, rfl⟩ := get_byte.mp h
  exact ⟨[v], h, rfl, .byte v⟩

theorem extract_left {b : ByteArray} {p n : Nat} : b.extract p (p+n) = ⟨((left b p).take n).toArray⟩ := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, ← Array.toList_inj]
  simp [left]

theorem Local.bytes (n : Nat) : Local (Get.bytes n) := by
  intro b p v q h
  unfold Get.bytes at h
  split at h
  · rename_i room
    cases h
    have size : ((left b p).take n).length = n := by rw [List.length_take, left_length]; omega
    refine ⟨(left b p).take n, ?_, by rw [size], fun c q r i e => ?_⟩
    · conv => lhs; rw [← List.take_append_drop n (left b p)]
      rw [left, left, List.drop_drop]
    · have room := left_step i e
      rw [size] at room ⊢
      unfold Get.bytes
      rw [ite_eq_left room, extract_left, extract_left, e, List.take_left' size]
  · cases h

theorem Local.many {g : Get α} (h : Local g) : ∀ n found, Local (g.many n found)
  | 0, found => .pure found
  | n+1, _ => .bind h fun _ => many h n _

theorem Local.ite {t : Prop} [Decidable t] {f g : Get α} (h : Local f) (k : Local g) : Local (if t then f else g) := by
  split <;> assumption

theorem Local.unsigned (bits : Nat) : Local (getUnsigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    unfold getUnsigned
    refine .bind .byte fun c => .ite (.bind .check fun _ => .pure _) ?_
    split
    · exact .fail
    · exact .bind (ih _ (by omega)) fun _ => .pure _

theorem Local.signed (bits : Nat) : Local (getSigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    unfold getSigned
    refine .bind .byte fun c => .ite (.bind .check fun _ => .pure _) ?_
    split
    · exact .fail
    · exact .bind (ih _ (by omega)) fun _ => .pure _

theorem Local.u32 : Local Decode.u32 := .unsigned 32
theorem Local.nat : Local Decode.byte := .bind .byte fun _ => .pure _
theorem Local.vector {g : Get α} (h : Local g) : Local (Decode.vector g) := .bind .u32 fun _ => .many h _ _
theorem Local.heap : Local heap.get := .bind (.signed 33) fun _ => .bind .check fun _ => .pure _

theorem Local.valType : Local valType.get := by
  refine .bind .byte fun c => ?_
  dsimp only
  split
  iterate 5 exact .pure _
  iterate 2 exact .bind .heap fun _ => .pure _
  split
  · exact .pure _
  · exact .fail

theorem Takes.cons {f : UInt8 → Get α} (h : Takes (Get.byte >>= f) s v) : ∃ c t, s = c::t := by
  cases s with
  | cons c t => exact ⟨c, t, rfl⟩
  | nil =>
    have := h .empty 0 [] (Nat.zero_le _) rfl
    obtain ⟨_, _, this, _⟩ := get_bind.mp this
    exact absurd (left_bound (get_byte.mp this).1) (Nat.not_lt_zero _)

theorem nat_get {b p n q} : Decode.byte b p = .ok (n, q) ↔ ∃ c, left b p = c::left b q ∧ q = p+1 ∧ n = c.toNat := by
  unfold Decode.byte
  rw [get_bind]
  constructor
  · rintro ⟨c, q, h, e⟩
    cases get_pure.mp e
    exact ⟨c, (get_byte.mp h).1, (get_byte.mp h).2, rfl⟩
  · rintro ⟨c, h, rfl, rfl⟩
    exact ⟨c, _, get_byte.mpr ⟨h, rfl⟩, rfl⟩

/-- How `readBlockType` goes on, given the first byte. It reads that byte again. -/
theorem blockType_get {b p t q} : readBlockType b p = .ok (t, q) ↔ ∃ c r, left b p = c::r ∧
    if c.toNat = 0x40 then t = .empty ∧ q = p+1 else if 0x40 ≤ c.toNat ∧ c.toNat < 0x80 then ∃ v, t = .result v ∧ valType.get b p = .ok (v, q)
      else ∃ i : Int, 0 ≤ i ∧ t = .type i.toNat ∧ getSigned 33 b p = .ok (i, q) := by
  have first : (∃ c r, left b p = c::r) ↔ ∃ n q, Decode.byte b p = .ok (n, q) := by
    constructor
    · rintro ⟨c, r, h⟩
      exact ⟨_, _, nat_get.mpr ⟨c, by rw [left_cons h]; exact h, rfl, rfl⟩⟩
    · rintro ⟨n, q, h⟩
      obtain ⟨c, h, _⟩ := nat_get.mp h
      exact ⟨c, _, h⟩
  unfold readBlockType
  cases e : Decode.byte b p with
  | error =>
    constructor
    · intro h; cases h
    · rintro ⟨c, r, h, _⟩
      obtain ⟨_, _, h⟩ := first.mp ⟨c, r, h⟩
      rw [e] at h; cases h
  | ok x =>
    obtain ⟨n, m⟩ := x
    obtain ⟨c, h, rfl, rfl⟩ := nat_get.mp e
    have only : ∀ P : UInt8 → Prop, (∃ d r, left b p = d::r ∧ P d) ↔ P c := fun P =>
      ⟨fun ⟨d, r, k, hp⟩ => (List.cons.inj (k.symm.trans h)).1 ▸ hp, fun hp => ⟨c, _, h, hp⟩⟩
    rw [only]
    simp only [bind, Except.bind, pure, Except.pure, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    split
    · simp [eq_comm]
    · split
      · cases valType.get b p with
        | error => simp
        | ok y =>
          simp only [Except.ok.injEq, Prod.mk.injEq]
          exact ⟨fun ⟨h, k⟩ => ⟨y.1, h.symm, Prod.ext rfl k⟩, fun ⟨v, h, k⟩ => by rw [k, h]; exact ⟨rfl, rfl⟩⟩
      · cases getSigned 33 b p with
        | error => simp
        | ok y =>
          simp only
          split
          · simp only [reduceCtorEq, Except.ok.injEq, false_iff, not_exists, not_and]
            rintro i pos _ rfl
            simp only at *
            omega
          · simp only [Except.ok.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩; exact ⟨y.1, by omega, rfl, rfl⟩
            · rintro ⟨i, _, rfl, e⟩; rw [e]; exact ⟨rfl, rfl⟩

theorem Local.blockType : Local readBlockType := by
  intro b p t q h
  obtain ⟨c, r, h, k⟩ := blockType_get.mp h
  have again : ∀ {s : List UInt8} {c' r'}, left b p = s++left b q → s = c'::r' → c' = c := by
    intro s c' r' e z
    rw [z, h] at e
    exact (List.cons.inj e).1.symm
  split at k
  · obtain ⟨rfl, rfl⟩ := k
    have l := left_cons ‹left b p = c::r›
    refine ⟨[c], by rw [l]; assumption, rfl, fun b p r i e => ?_⟩
    exact blockType_get.mpr ⟨c, r, e, by simp [*]⟩
  · split at k
    · obtain ⟨v, rfl, k⟩ := k
      obtain ⟨s, e, rfl, ts⟩ := Local.valType _ _ _ _ k
      obtain ⟨c', r', z⟩ := Takes.cons ts
      cases again e z
      refine ⟨s, e, rfl, fun b p r i e => ?_⟩
      exact blockType_get.mpr ⟨c, _, by rw [e, z]; rfl, by rw [ite_eq_right ‹_›, ite_eq_left ‹_›]; exact ⟨v, rfl, ts b p r i e⟩⟩
    · obtain ⟨n, pos, rfl, k⟩ := k
      obtain ⟨s, e, rfl, ts⟩ := Local.signed _ _ _ _ _ k
      obtain ⟨c', r', z⟩ := Takes.cons (by unfold getSigned at ts; exact ts)
      cases again e z
      refine ⟨s, e, rfl, fun b p r i e => ?_⟩
      exact blockType_get.mpr ⟨c, _, by rw [e, z]; rfl, by rw [ite_eq_right ‹_›, ite_eq_right ‹_›]; exact ⟨n, pos, rfl, ts b p r i e⟩⟩

theorem Local.memArg : Local readMemArg := by
  refine .bind .u32 fun _ => .bind .check fun _ => .ite (.bind .u32 fun _ => ?_) (.bind (.pure _) fun _ => ?_)
  all_goals exact .bind (.unsigned 64) fun _ => .pure _

theorem Local.catch : Local readCatch := by
  refine .bind .nat fun _ => ?_
  split
  · exact .bind .u32 fun _ => .bind .u32 fun _ => .pure _
  · exact .bind .u32 fun _ => .bind .u32 fun _ => .pure _
  · exact .bind .u32 fun _ => .pure _
  · exact .bind .u32 fun _ => .pure _
  · exact .fail

/-- Follow a reader of an instruction to its immediates. -/
macro "local_get" : tactic => `(tactic| repeat first
  | with_reducible first
    | exact Local.u32 | exact Local.memArg | exact Local.fail | exact Local.nat | exact Local.check | exact Local.pure _
    | exact Local.heap | exact Local.bytes _ | exact Local.signed _ | exact Local.vector Local.u32 | exact Local.vector Local.valType
    | refine Local.bind ?_ fun _ => ?_ | refine Local.ite ?_ ?_
  | exact Local.pure _
  | split
  | refine Local.bind ?_ fun _ => ?_)

theorem Local.misc : Local readMiscOp := by
  unfold readMiscOp
  local_get

theorem Local.atomic : Local readAtomicOp := by
  unfold readAtomicOp
  local_get

theorem Local.vectorOp : Local readVectorOp := by
  unfold readVectorOp
  local_get

theorem Local.op (x : Nat) : Local (readOp x) := by
  unfold readOp
  split
  all_goals first
    | with_reducible first | exact Local.misc | exact Local.vectorOp | exact Local.atomic
    | local_get

end WasmLink
