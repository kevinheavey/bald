import WasmLinkValidFill

/-! `token_moved`: each instruction of a body is, after a linker has filled in the fields, the same instruction with the new numbers. -/
namespace WasmLink.Meaning
open CoreLink

/-- The number `n` at position `p` of the input became `n'`, by a relocation or because it needs none. -/
def Filled (o : ObjectFile) (zero : Bool) (vals : List (Fixup × Nat)) (k : Slot) (p n n' : Nat) : Prop :=
  (∃ fx, (fx, n') ∈ vals ∧ k.takes o n fx = true ∧ fx.offset = p) ∨ k.bare zero n = true ∧ n' = n

/-- The new numbers in `vals` mean in `D` what the old ones in the body `b` mean in `C`. -/
structure Renumbers (o : ObjectFile) (zero : Bool) (b : ByteArray) (C D : Context) (vals : List (Fixup × Nat)) : Prop where
  func : ∀ p n n', Filled o zero vals .func p n n' → Carries (C.funcType n) (D.funcType n') fun t u => t.flat = true ∧ u = t
  /-- `ref.func` can only name functions that something outside of the code names too. -/
  reference : ∀ p n n', byteOf b p = some 0xd2 → Filled o zero vals .reference (p+1) n n' →
    Carries C.funcs[n]? D.funcs[n']? (fun a b => ∃ t, C.flatAt a = some t ∧ D.flatAt b = some t) ∧ D.declared[n']? = some true
  type : ∀ p n n', Filled o zero vals .type p n n' ∨ Filled o zero vals .block p n n' → ∃ t, C.flatAt n = some t ∧ D.flatAt n' = some t
  global : ∀ p n n', Filled o zero vals .global p n n' → Carries C.globals[n]? D.globals[n']? fun g h => g.type.flat = true ∧ h.type = g.type
  assigned : ∀ p n n', byteOf b p = some 0x24 → Filled o zero vals .assigned (p+1) n n' →
    Carries C.globals[n]? D.globals[n']? fun g h => g.type.flat = true ∧ h.type = g.type ∧ (g.mutable = true → h.mutable = true)
  table : ∀ p n n', Filled o zero vals .table p n n' → Carries C.tables[n]? D.tables[n']? TableType.Alike
  tag : ∀ p n n', Filled o zero vals .tag p n n' → Carries (C.tagType n) (D.tagType n') fun t u => t.flat = true ∧ u = t
  memory : Carries C.memories[0]? D.memories[0]? Limits.Alike
  wide : wideMemory o.module = true → ∀ l, C.memories[0]? = some l → l.wide = true

/-! ## Positions -/

theorem u32_after {b p n q} (h : Decode.u32 b p = .ok (n, q)) : after b p = q ∧ numberAt b p = n ∧ p ≤ q := by
  obtain ⟨s, _, e, _⟩ := Local.u32 _ _ _ _ h
  exact ⟨by simp [after, h], by simp [numberAt, h], by omega⟩

theorem after_le (b : ByteArray) (p : Nat) : p ≤ after b p := by
  cases h : Decode.u32 b p with
  | error => simp [after, h]
  | ok x => rw [(u32_after h).1]; exact (u32_after h).2.2

theorem fills_clear {o zero b} : ∀ {ss : List (Nat × Slot)} {fs r a q}, fills o zero b ss fs = some r → Clear r q → a ≤ q → (∀ s ∈ ss, a ≤ s.1) → Clear fs a
  | [], _, _, _, _, h, c, le, _ => by cases h; exact c.mono le
  | (p, s)::ss, [], _, _, _, _, _, _, _ => rfl
  | (p, s)::ss, fx::fs, r, a, q, h, c, le, all => by
    simp only [fills] at h
    split at h
    · rename_i here
      have := all _ List.mem_cons_self
      simp only [Clear, List.head?_cons, Option.all_some, decide_eq_true_eq, here]
      exact this
    · split at h
      · exact fills_clear h c le fun s m => all s (List.mem_cons_of_mem _ m)
      · cases h

/-- What is left of the relocations and values comes from those of the body. -/
abbrev Sub (a b : List (Fixup × Nat)) : Prop := ∀ x ∈ a, x ∈ b

/-- One index: read, renumbered. -/
theorem Reach.slot {o : ObjectFile} {zero : Bool} {b b' p p' fs vals all ss r n q z} {k : Slot} (h : Reach b b' p p' fs vals) (sub : Sub vals all)
    (u : Decode.u32 b p = .ok (n, q)) (f : fills o zero b ((p, k)::ss) fs = some r) (c : Clear r z) (le : q ≤ z) (more : q < b.size)
    (later : ∀ s ∈ ss, q ≤ s.1) (kind : ∀ fx, k.takes o n fx = true → (field? fx.kind).map (·.1) = some ⟨.uleb, 32⟩) :
    ∃ n' q' fs' vals', Decode.u32 b' p' = .ok (n', q') ∧ Filled o zero all k p n n' ∧ fills o zero b ss fs' = some r ∧
      Reach b b' q q' fs' vals' ∧ Sub vals' all := by
  have bare : ∀ {fs}, k.bare zero n = true → Reach b b' p p' fs vals → fills o zero b ss fs = some r → ∃ n' q' fs' vals',
      Decode.u32 b' p' = .ok (n', q') ∧ Filled o zero all k p n n' ∧ fills o zero b ss fs' = some r ∧ Reach b b' q q' fs' vals' ∧ Sub vals' all := by
    intro fs plain h f
    obtain ⟨q', u', h', _⟩ := h.skip .u32 u more (fills_clear f c le later)
    exact ⟨n, q', fs, vals, u', .inr ⟨plain, rfl⟩, f, h', sub⟩
  cases fs with
  | nil =>
    simp only [fills, (u32_after u).2.1] at f
    split at f
    · exact bare ‹_› h f
    · cases f
  | cons fx fs =>
    simp only [fills, (u32_after u).2.1] at f
    split at f
    · rename_i here
      split at f
      · rename_i takes
        obtain ⟨n', q', vals', rfl, u', h'⟩ := h.index here (kind fx takes) u
        exact ⟨n', q', fs, vals', u', .inl ⟨fx, sub _ List.mem_cons_self, takes, here⟩, f, h', fun x m => sub x (List.mem_cons_of_mem _ m)⟩
      · cases f
    · split at f
      · exact bare ‹_› h f
      · cases f

/-- The value of a constant. -/
theorem Reach.const {o : ObjectFile} {zero : Bool} {b b' p p' fs vals all ss r q z bits} {i : Int} (h : Reach b b' p p' fs vals) (sub : Sub vals all)
    (u : getSigned bits b p = .ok (i, q)) (f : fills o zero b ((p, .const bits)::ss) fs = some r) (c : Clear r z) (le : q ≤ z) (more : q < b.size)
    (later : ∀ s ∈ ss, q ≤ s.1) :
    ∃ i' q' fs' vals', getSigned bits b' p' = .ok (i', q') ∧ fills o zero b ss fs' = some r ∧ Reach b b' q q' fs' vals' ∧ Sub vals' all := by
  have bare : ∀ {fs}, Reach b b' p p' fs vals → fills o zero b ss fs = some r → ∃ i' q' fs' vals',
      getSigned bits b' p' = .ok (i', q') ∧ fills o zero b ss fs' = some r ∧ Reach b b' q q' fs' vals' ∧ Sub vals' all := by
    intro fs h f
    obtain ⟨q', u', h', _⟩ := h.skip (.signed bits) u more (fills_clear f c le later)
    exact ⟨i, q', fs, vals, u', f, h', sub⟩
  cases fs with
  | nil => simp only [fills, Slot.bare, ite_true] at f; exact bare h f
  | cons fx fs =>
    simp only [fills, Slot.bare, ite_true] at f
    split at f
    · rename_i here
      split at f
      · rename_i takes
        obtain ⟨f', old, new, was, value, vals', kf, read, write, rfl, ei, eo, next⟩ := h.field here
        have : f' = ⟨.sleb, bits⟩ := by
          simp only [Slot.takes, Option.any_eq_true, decide_eq_true_eq] at takes
          obtain ⟨x, hx, e⟩ := takes
          rw [hx] at kf
          cases kf
          exact e
        subst this
        obtain ⟨v, read, fits⟩ := read_sleb read
        obtain ⟨w, write, fits'⟩ := read_sleb write
        have input := sleb_takes read fits (Nat.le_refl _) b p _ h.low ei
        have output := sleb_takes write fits' (Nat.le_refl _) b' p' _ h.low' eo
        cases u.symm.trans input
        exact ⟨w, _, fs, vals', output, f, next, fun x m => sub x (List.mem_cons_of_mem _ m)⟩
      · cases f
    · exact bare h f

/-- The offset of a memory access. It stays small if addresses are. -/
theorem Reach.offset {o : ObjectFile} {zero : Bool} {b b' p p' fs vals all ss r q z n} (h : Reach b b' p p' fs vals) (sub : Sub vals all)
    (u : getUnsigned 64 b p = .ok (n, q)) (f : fills o zero b ((p, .offset)::ss) fs = some r) (c : Clear r z) (le : q ≤ z) (more : q < b.size)
    (later : ∀ s ∈ ss, q ≤ s.1) :
    ∃ n' q' fs' vals', getUnsigned 64 b' p' = .ok (n', q') ∧ (wideMemory o.module = true ∨ (n < 2^32 → n' < 2^32)) ∧ fills o zero b ss fs' = some r ∧
      Reach b b' q q' fs' vals' ∧ Sub vals' all := by
  have bare : ∀ {fs}, Reach b b' p p' fs vals → fills o zero b ss fs = some r → ∃ n' q' fs' vals',
      getUnsigned 64 b' p' = .ok (n', q') ∧ (wideMemory o.module = true ∨ (n < 2^32 → n' < 2^32)) ∧ fills o zero b ss fs' = some r ∧
      Reach b b' q q' fs' vals' ∧ Sub vals' all := by
    intro fs h f
    obtain ⟨q', u', h', _⟩ := h.skip (.unsigned 64) u more (fills_clear f c le later)
    exact ⟨n, q', fs, vals, u', .inr id, f, h', sub⟩
  cases fs with
  | nil => simp only [fills, Slot.bare, ite_true] at f; exact bare h f
  | cons fx fs =>
    simp only [fills, Slot.bare, ite_true] at f
    split at f
    · rename_i here
      split at f
      · rename_i takes
        obtain ⟨f', old, new, was, value, vals', kf, read, write, rfl, ei, eo, next⟩ := h.field here
        have wide : ∃ bits, bits ≤ 64 ∧ f' = ⟨.uleb, bits⟩ ∧ (wideMemory o.module = true ∨ bits = 32) := by
          simp only [Slot.takes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at takes
          rcases takes with k | ⟨k, w⟩ <;> rw [k] at kf <;> cases kf
          · exact ⟨32, by decide, rfl, .inr rfl⟩
          · exact ⟨64, by decide, rfl, .inl w⟩
        obtain ⟨bits, le, rfl, wide⟩ := wide
        obtain ⟨read, fits⟩ := read_uleb read
        obtain ⟨write, fits'⟩ := read_uleb write
        have pow : 2^bits ≤ 2^64 := Nat.pow_le_pow_right (by decide) le
        have input := uleb_takes (bits := 64) read (by omega) (by omega) b p _ h.low ei
        have output := uleb_takes (bits := 64) write (by omega) (by omega) b' p' _ h.low' eo
        cases u.symm.trans input
        exact ⟨value, _, fs, vals', output, wide.imp id (fun e _ => by rw [e] at fits'; exact fits'), f, next, fun x m => sub x (List.mem_cons_of_mem _ m)⟩
      · cases f
    · exact bare h f

/-- The first byte of an instruction. -/
theorem Reach.first {b b' p p' fs vals x m} (h : Reach b b' p p' fs vals) (u : Decode.byte b p = .ok (x, m)) (more : m < b.size) (clear : Clear fs m) :
    ∃ m', Decode.byte b' p' = .ok (x, m') ∧ Reach b b' m m' fs vals := by
  obtain ⟨m', u', h', _⟩ := h.skip .nat u more clear
  exact ⟨m', u', h'⟩

/-- The type of a block that has a relocation, with the byte before it. -/
theorem Reach.block {b b' p p' fs vals x m} {fx : Fixup} {i : Int} (h : Reach b b' p p' (fx::fs) vals) (u : Decode.byte b p = .ok (x, m))
    (open_ : [0x02, 0x03, 0x04, 0x06, 0x1f].contains x = true) (here : fx.offset = m) (kind : fx.kind = 6) (r : getSigned 33 b m = .ok (i, q)) (pos : 0 ≤ i) :
    ∃ m' n' q' vals', Decode.byte b' p' = .ok (x, m') ∧ vals = (fx, n')::vals' ∧ readBlockType b' m' = .ok (.type n', q') ∧
      Decode.u32 b m = .ok (i.toNat, q) ∧ Reach b b' q q' fs vals' := by
  obtain ⟨c, hl, rfl, rfl⟩ := nat_get.mp u
  have same := h.same
  rw [hl] at same
  generalize whole : c::left b (p+1) = input at same
  generalize out : left b' p' = output at same
  cases same with
  | @field _ was value rest _ outs values _ gap old new f at_ kf read write signed next =>
    obtain ⟨d, rfl⟩ : ∃ d, gap = [d] := List.length_eq_one_iff.mp (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at whole
    obtain ⟨rfl, whole⟩ := whole
    rw [kind] at kf
    cases kf
    have signed := signed kind (by
      simp only [opens, List.getLast?_singleton, Option.any_some, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false,
        ← UInt8.toNat_inj] at open_ ⊢
      exact open_)
    obtain ⟨read, fits⟩ := read_uleb read
    obtain ⟨write, fits'⟩ := read_uleb write
    have low := left_step (s := [c]) h.low hl
    have low' := left_step (s := [c]) (r := new++outs) h.low' (by simpa using out)
    have out' : left b' (p'+1) = new++outs := left_append (s := [c]) (by simpa using out)
    have input := uleb_takes (bits := 32) read fits (Nat.le_refl _) b (p+1) _ low whole
    have output := sleb_takes (bits := 33) signed ⟨by omega, by simpa using (by exact_mod_cast fits' : (value : Int) < 2^32)⟩ (by decide) b' (p'+1) _ low' out'
    have both := signed_unsigned (bits := 32) (by decide) r pos
    cases both.symm.trans input
    refine ⟨p'+1, value, _, values, nat_get.mpr ⟨c, by rw [out']; simpa using out, rfl, rfl⟩, rfl, ?_, both,
      left_step low whole, left_step low' out', ?_⟩
    · cases new with
      | nil => simp [sleb] at signed
      | cons d new =>
        refine blockType_get.mpr ⟨d, _, out', ?_⟩
        have large : ¬ (0x40 ≤ d.toNat ∧ d.toNat < 0x80) := by
          rintro ⟨l, r⟩
          simp only [sleb, show ¬ d.toNat < 64 by omega, r, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at signed
          omega
        rw [ite_eq_right (by omega), ite_eq_right large]
        exact ⟨value, by omega, by simp, output⟩
    · rw [left_append whole, show p'+[c].length+new.length = p'+1+new.length from rfl, left_append out', ← here]
      exact next

/-! ## Instructions -/

/-- In the output, `g` reads from `m'` the renumbered token, and both bodies go on at the same place. -/
def Goes (C D : Context) (b b' : ByteArray) (all : List (Fixup × Nat)) (g : Get Token) (m' : Nat) (t : Token) (q : Nat) (r : List Fixup) : Prop :=
  ∃ t' q' vals', g b' m' = .ok (t', q') ∧ t.Moved C D t' ∧ Reach b b' q q' r vals' ∧ Sub vals' all

variable {o : ObjectFile} {zero : Bool} {C D : Context} {b b' : ByteArray} {all : List (Fixup × Nat)}

theorem Reach.one {f : Nat → Token} {g : Get Token} (hg : g = do return f (← Decode.u32)) (h : Reach b b' m m' fs vals) (sub : Sub vals all)
    (e : g b m = .ok (t, q)) (fl : fills o zero b [(m, k)] fs = some r) (c : Clear r q) (more : q < b.size)
    (kind : ∀ n fx, k.takes o n fx = true → (field? fx.kind).map (·.1) = some ⟨.uleb, 32⟩)
    (mv : ∀ n n', Filled o zero all k m n n' → (f n).Moved C D (f n')) : Goes C D b b' all g m' t q r := by
  subst hg
  obtain ⟨n, _, u, e⟩ := get_bind.mp e
  cases get_pure.mp e
  obtain ⟨n', q', fs', vals', u', filled, fl, h', sub'⟩ := h.slot sub u fl c (Nat.le_refl _) more (by simp) (kind n)
  cases fl
  exact ⟨f n', q', vals', get_bind.mpr ⟨n', q', u', rfl⟩, mv n n' filled, h', sub'⟩

theorem Reach.two {f : Nat → Nat → Token} {g : Get Token} (hg : g = do return f (← Decode.u32) (← Decode.u32)) (h : Reach b b' m m' fs vals)
    (sub : Sub vals all) (e : g b m = .ok (t, q)) (fl : fills o zero b [(m, k), (after b m, l)] fs = some r) (c : Clear r q) (more : q < b.size)
    (kind : ∀ n fx, k.takes o n fx = true → (field? fx.kind).map (·.1) = some ⟨.uleb, 32⟩)
    (kind' : ∀ n fx, l.takes o n fx = true → (field? fx.kind).map (·.1) = some ⟨.uleb, 32⟩)
    (mv : ∀ n n' i i', Filled o zero all k m n n' → Filled o zero all l (after b m) i i' → (f n i).Moved C D (f n' i')) : Goes C D b b' all g m' t q r := by
  subst hg
  obtain ⟨n, z, u, e⟩ := get_bind.mp e
  obtain ⟨i, _, v, e⟩ := get_bind.mp e
  cases get_pure.mp e
  have le := (u32_after v).2.2
  rw [(u32_after u).1] at fl
  obtain ⟨n', q', fs', vals', u', filled, fl, h', sub'⟩ := h.slot sub u fl c le (by omega) (by simp) (kind n)
  obtain ⟨i', q', fs', vals', v', filled', fl, h', sub'⟩ := h'.slot sub' v fl c (Nat.le_refl _) more (by simp) (kind' i)
  cases fl
  exact ⟨f n' i', q', vals', get_bind.mpr ⟨n', _, u', get_bind.mpr ⟨i', q', v', rfl⟩⟩, mv n n' i i' filled ((u32_after u).1 ▸ filled'), h', sub'⟩

theorem Reach.constant {f : Token} {g : Get Token} (hg : g = do let _ ← getSigned bits; return f) (h : Reach b b' m m' fs vals) (sub : Sub vals all)
    (e : g b m = .ok (t, q)) (fl : fills o zero b [(m, .const bits)] fs = some r) (c : Clear r q) (more : q < b.size)
    (mv : f.Moved C D f) : Goes C D b b' all g m' t q r := by
  subst hg
  obtain ⟨n, _, u, e⟩ := get_bind.mp e
  cases get_pure.mp e
  obtain ⟨n', q', fs', vals', u', fl, h', sub'⟩ := h.const sub u fl c (Nat.le_refl _) more (by simp)
  cases fl
  exact ⟨t, q', vals', get_bind.mpr ⟨n', q', u', rfl⟩, mv, h', sub'⟩

/-- A memory access, with a `tail` such as the number of a lane. -/
theorem Reach.access {f : MemArg → Token} {tail : Get Unit} {g : Get Token} (lt : Local tail) (hg : g = do let a ← readMemArg; tail; return f a)
    (h : Reach b b' m m' fs vals) (sub : Sub vals all)
    (e : g b m = .ok (t, q)) (fl : fills o zero b (accessSlot b m) fs = some r) (c : Clear r q) (more : q < b.size)
    (mv : ∀ a a', a'.align = a.align → a'.memory = a.memory → (wideMemory o.module = true ∨ (a.offset < 2^32 → a'.offset < 2^32)) →
      t = f a → (f a).Moved C D (f a')) : Goes C D b b' all g m' t q r := by
  subst hg
  obtain ⟨a, z, ea, e⟩ := get_bind.mp e
  obtain ⟨_, _, et, e⟩ := get_bind.mp e
  cases get_pure.mp e
  have lez : z ≤ q := by obtain ⟨_, _, rfl, _⟩ := lt _ _ _ _ et; omega
  unfold readMemArg at ea
  obtain ⟨flags, z1, eu, ea⟩ := get_bind.mp ea
  obtain ⟨_, _, ec, ea⟩ := get_bind.mp ea
  obtain ⟨small, k⟩ := get_check.mp ec
  cases k
  obtain ⟨af, nu, le1⟩ := u32_after eu
  unfold accessSlot at fl
  rw [nu, af] at fl
  -- What follows the flags and the number of the memory is the same for both forms.
  have rest : ∀ {z2 z2' memory}, Reach b b' z2 z2' fs vals → fills o zero b [(z2, .offset)] fs = some r →
      (do return {align := flags%64, offset := ← getUnsigned 64, memory} : Get MemArg) b z2 = .ok (a, z) →
      ∃ a' z' vals', (do return {align := flags%64, offset := ← getUnsigned 64, memory} : Get MemArg) b' z2' = .ok (a', z') ∧
        a'.align = a.align ∧ a'.memory = a.memory ∧ (wideMemory o.module = true ∨ (a.offset < 2^32 → a'.offset < 2^32)) ∧
        Reach b b' z z' r vals' ∧ Sub vals' all := by
    intro z2 z2' memory h fl ea
    obtain ⟨n, _, u, ea⟩ := get_bind.mp ea
    cases get_pure.mp ea
    obtain ⟨n', z', fs', vals', u', w, fl, h', sub'⟩ := h.offset sub u fl c lez (by omega) (by simp)
    cases fl
    exact ⟨_, z', vals', get_bind.mpr ⟨n', z', u', rfl⟩, rfl, rfl, w, h', sub'⟩
  obtain ⟨a', z', vals', ea', al, me, w, h', sub'⟩ : ∃ a' z' vals', readMemArg b' m' = .ok (a', z') ∧ a'.align = a.align ∧
      a'.memory = a.memory ∧ (wideMemory o.module = true ∨ (a.offset < 2^32 → a'.offset < 2^32)) ∧ Reach b b' z z' r vals' ∧ Sub vals' all := by
    split at fl
    · rename_i two
      rw [ite_eq_left two] at ea
      obtain ⟨memory, z2, em, ea⟩ := get_bind.mp ea
      obtain ⟨am, _, le2⟩ := u32_after em
      rw [am] at fl
      have le3 : z2 ≤ z := by
        obtain ⟨_, _, u, k⟩ := get_bind.mp ea
        cases get_pure.mp k
        obtain ⟨_, _, rfl, _⟩ := Local.unsigned _ _ _ _ _ u
        omega
      have clear : Clear fs z2 := fills_clear fl c (by omega) (by simp)
      obtain ⟨z1', eu', h1, _⟩ := h.skip .u32 eu (by omega) (clear.mono le2)
      obtain ⟨z2', em', h2, _⟩ := h1.skip .u32 em (by omega) clear
      obtain ⟨a', z', vals', ea', more⟩ := rest h2 fl ea
      refine ⟨a', z', vals', ?_, more⟩
      unfold readMemArg
      refine get_bind.mpr ⟨flags, z1', eu', get_bind.mpr ⟨(), z1', get_check.mpr ⟨small, rfl⟩, ?_⟩⟩
      rw [ite_eq_left two]
      exact get_bind.mpr ⟨memory, z2', em', ea'⟩
    · rename_i one
      rw [ite_eq_right one] at ea
      obtain ⟨memory, z2, em, ea⟩ := get_bind.mp ea
      cases get_pure.mp em
      have le3 : z1 ≤ z := by
        obtain ⟨_, _, u, k⟩ := get_bind.mp ea
        cases get_pure.mp k
        obtain ⟨_, _, rfl, _⟩ := Local.unsigned _ _ _ _ _ u
        omega
      obtain ⟨z1', eu', h1, _⟩ := h.skip .u32 eu (by omega) (fills_clear fl c (by omega) (by simp))
      obtain ⟨a', z', vals', ea', more⟩ := rest h1 fl ea
      refine ⟨a', z', vals', ?_, more⟩
      unfold readMemArg
      refine get_bind.mpr ⟨flags, z1', eu', get_bind.mpr ⟨(), z1', get_check.mpr ⟨small, rfl⟩, ?_⟩⟩
      rw [ite_eq_right one]
      exact get_bind.mpr ⟨0, z1', rfl, ea'⟩
  obtain ⟨q', et', h', _⟩ := h'.skip lt et more c
  exact ⟨f a', q', vals', get_bind.mpr ⟨a', z', ea', get_bind.mpr ⟨(), q', et', rfl⟩⟩, mv a a' al me w rfl, h', sub'⟩

/-! ## Clauses of `try_table` -/

theorem catchSlots_after : ∀ {n p}, ∀ s ∈ catchSlots b n p, p ≤ s.1
  | 0, _, _, h => by simp [catchSlots] at h
  | n+1, p, s, h => by
    have a1 := after_le b (p+1)
    have a2 := after_le b (after b (p+1))
    unfold catchSlots at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_succ _
        · have := catchSlots_after s h
          omega
      · have := catchSlots_after s h
        omega
    · cases h

theorem _root_.WasmLink.CatchesMoved.append {C D a b c d} (h : CatchesMoved C D a b) (k : CatchesMoved C D c d) : CatchesMoved C D (a++c) (b++d) := by
  induction h with
  | nil => exact k
  | cons x _ ih => exact .cons x ih

theorem Reach.catches (tag : ∀ p n n', Filled o zero all .tag p n n' → Carries (C.tagType n) (D.tagType n') fun t u => t.flat = true ∧ u = t) :
    ∀ {n m m' fs vals found found' cs q r z}, Reach b b' m m' fs vals → Sub vals all → CatchesMoved C D found.toList found'.toList →
      (readCatch.many n found) b m = .ok (cs, q) → fills o zero b (catchSlots b n m) fs = some r → Clear r z → q ≤ z → z < b.size →
      ∃ cs' q' vals', (readCatch.many n found') b' m' = .ok (cs', q') ∧ CatchesMoved C D cs.toList cs'.toList ∧ Reach b b' q q' r vals' ∧ Sub vals' all
  | 0, m, m', fs, vals, found, found', cs, q, r, z, h, sub, mv, e, fl, c, le, more => by
    cases get_pure.mp e
    cases fl
    exact ⟨found', m', vals, rfl, mv, h, sub⟩
  | n+1, m, m', fs, vals, found, found', cs, q, r, z, h, sub, mv, e, fl, c, le, more => by
    have later : ∀ {n p g x p'}, (readCatch.many n g) b p = .ok (x, p') → p ≤ p' := by
      intro n p g x p' e
      obtain ⟨_, _, rfl, _⟩ := Local.many .catch _ _ _ _ _ _ e
      omega
    obtain ⟨one, m2, e1, e⟩ := get_bind.mp e
    have le2 := later e
    unfold readCatch at e1
    obtain ⟨x, _, ex, e1⟩ := get_bind.mp e1
    obtain ⟨ch, hl, rfl, rfl⟩ := nat_get.mp ex
    unfold catchSlots at fl
    rw [byteOf_of hl] at fl
    dsimp only at fl
    -- A clause with a tag, and one without.
    have tagged : ∀ {ref}, ch.toNat < 2 → (do return {tag := some (← Decode.u32), ref, label := ← Decode.u32} : Get Catch) b (m+1) = .ok (one, m2) →
        ∃ one' m2' fs' vals', (∃ m1', Decode.byte b' m' = .ok (ch.toNat, m1') ∧
            (do return {tag := some (← Decode.u32), ref, label := ← Decode.u32} : Get Catch) b' m1' = .ok (one', m2')) ∧
          one.Moved C D one' ∧ fills o zero b (catchSlots b n m2) fs' = some r ∧ Reach b b' m2 m2' fs' vals' ∧ Sub vals' all := by
      intro ref small e1
      rw [ite_eq_left small] at fl
      obtain ⟨t, m3, et, e1⟩ := get_bind.mp e1
      obtain ⟨l, _, el, e1⟩ := get_bind.mp e1
      cases get_pure.mp e1
      have pos : ∀ s ∈ catchSlots b n (after b (after b (m+1))), after b (after b (m+1)) ≤ s.1 := catchSlots_after
      rw [(u32_after et).1, (u32_after el).1] at fl pos
      have l1 := (u32_after et).2.2
      have l2 := (u32_after el).2.2
      obtain ⟨m1', eb, h, _⟩ := h.skip .nat ex (by omega) (fills_clear fl c (by omega) (by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Nat.le_refl _
        · have := pos s hs; omega))
      obtain ⟨t', m3', fs', vals', et', filled, fl, h, sub⟩ := h.slot sub et fl c (by omega) (by omega) (fun s hs => by have := pos s hs; omega) (by
        intro fx k
        simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at k
        rw [k.1]; rfl)
      obtain ⟨m2', el', h, _⟩ := h.skip .u32 el (by omega) (fills_clear fl c (by omega) pos)
      exact ⟨_, m2', fs', vals', ⟨m1', eb, get_bind.mpr ⟨t', m3', et', get_bind.mpr ⟨l, m2', el', rfl⟩⟩⟩, ⟨tag _ _ _ filled, rfl, rfl⟩, fl, h, sub⟩
    have plain : ∀ {ref}, ¬ ch.toNat < 2 → (do return {tag := none, ref, label := ← Decode.u32} : Get Catch) b (m+1) = .ok (one, m2) →
        ∃ one' m2' fs' vals', (∃ m1', Decode.byte b' m' = .ok (ch.toNat, m1') ∧
            (do return {tag := none, ref, label := ← Decode.u32} : Get Catch) b' m1' = .ok (one', m2')) ∧
          one.Moved C D one' ∧ fills o zero b (catchSlots b n m2) fs' = some r ∧ Reach b b' m2 m2' fs' vals' ∧ Sub vals' all := by
      intro ref large e1
      rw [ite_eq_right large] at fl
      obtain ⟨l, _, el, e1⟩ := get_bind.mp e1
      cases get_pure.mp e1
      have pos : ∀ s ∈ catchSlots b n (after b (m+1)), after b (m+1) ≤ s.1 := catchSlots_after
      rw [(u32_after el).1] at fl pos
      have l2 := (u32_after el).2.2
      have clear := fills_clear fl c (by omega) pos
      obtain ⟨m1', eb, h, _⟩ := h.skip .nat ex (by omega) (clear.mono l2)
      obtain ⟨m2', el', h, _⟩ := h.skip .u32 el (by omega) clear
      exact ⟨_, m2', fs, vals, ⟨m1', eb, get_bind.mpr ⟨l, m2', el', rfl⟩⟩, ⟨trivial, rfl, rfl⟩, fl, h, sub⟩
    obtain ⟨one', m2', fs', vals', e1', mo, fl, h, sub⟩ : ∃ one' m2' fs' vals', readCatch b' m' = .ok (one', m2') ∧ one.Moved C D one' ∧
        fills o zero b (catchSlots b n m2) fs' = some r ∧ Reach b b' m2 m2' fs' vals' ∧ Sub vals' all := by
      have : ch.toNat = 0 ∨ ch.toNat = 1 ∨ ch.toNat = 2 ∨ ch.toNat = 3 ∨ ∃ j, ch.toNat = j+4 := by
        have : ∀ n : Nat, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ ∃ j, n = j+4 := fun
          | 0 | 1 | 2 | 3 => by simp
          | j+4 => by simp
        exact this _
      rcases this with k | k | k | k | ⟨j, k⟩ <;> rw [k] at e1
      · obtain ⟨one', m2', fs', vals', ⟨m1', eb, e1'⟩, more⟩ := tagged (by omega) e1
        exact ⟨one', m2', fs', vals', get_bind.mpr ⟨_, m1', eb, by rw [k]; exact e1'⟩, more⟩
      · obtain ⟨one', m2', fs', vals', ⟨m1', eb, e1'⟩, more⟩ := tagged (by omega) e1
        exact ⟨one', m2', fs', vals', get_bind.mpr ⟨_, m1', eb, by rw [k]; exact e1'⟩, more⟩
      · obtain ⟨one', m2', fs', vals', ⟨m1', eb, e1'⟩, more⟩ := plain (by omega) e1
        exact ⟨one', m2', fs', vals', get_bind.mpr ⟨_, m1', eb, by rw [k]; exact e1'⟩, more⟩
      · obtain ⟨one', m2', fs', vals', ⟨m1', eb, e1'⟩, more⟩ := plain (by omega) e1
        exact ⟨one', m2', fs', vals', get_bind.mpr ⟨_, m1', eb, by rw [k]; exact e1'⟩, more⟩
      · simp [Get.fail] at e1
    obtain ⟨cs', q', vals', e', mv', h, sub⟩ := Reach.catches tag h sub (found' := found'.push one')
      (by simpa using mv.append (.cons mo .nil)) e fl c le more
    exact ⟨cs', q', vals', get_bind.mpr ⟨one', m2', e1', e'⟩, mv', h, sub⟩

/-! ## All instructions -/

theorem quiet_moved (R : Renumbers o zero b C D all) {t : Token} (s : Token.still t = true) (q : Token.quiet t = true) : t.Moved C D t := by
  have type : ∀ {t}, BlockType.still t = true → BlockType.quiet t = true → t.Moved C D t := by
    intro t s q
    cases t with
    | empty => exact .empty
    | result => exact .result s
    | type => cases q
  cases t with
  | «end» => exact .end
  | «else» => exact .else
  | delegate => exact .delegate
  | block => exact .block (type s q)
  | loop => exact .loop (type s q)
  | «if» => exact .if (type s q)
  | «try» => exact .try (type s q)
  | «catch» tag => cases tag <;> first | exact .catch trivial | cases q
  | tryTable t cs =>
    simp only [Token.quiet, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at q
    refine .tryTable (type s q.1) ?_
    have := q.2
    clear q
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      refine .cons ⟨?_, rfl, rfl⟩ (ih s fun c m => this c (List.mem_cons_of_mem _ m))
      rw [this c List.mem_cons_self]
      trivial
  | op x =>
    refine .op ?_
    cases x <;> simp only [Token.quiet, Op.quiet, Bool.false_eq_true, Token.still, Op.still, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q s
    case plain => exact .plain s.1 s.2
    case const => exact .const s
    case arith => exact .arith s
    case selectAs => exact .selectAs s
    case refNull => exact .refNull s
    case memorySize => subst s; exact .memorySize R.memory
    case memoryGrow => subst s; exact .memoryGrow R.memory
    case memoryFill => subst s; exact .memoryFill R.memory
    case memoryCopy => obtain ⟨rfl, rfl⟩ := s; exact .memoryCopy R.memory R.memory
    all_goals exact .same trivial

theorem accessSlot_after {p} : ∀ s ∈ accessSlot b p, p ≤ s.1 := by
  intro s h
  have a1 := after_le b p
  have a2 := after_le b (after b p)
  simp only [accessSlot, List.mem_singleton] at h
  subst h
  dsimp only
  split <;> omega

theorem blockSlot_after {p} : ∀ s ∈ blockSlot b p, p ≤ s.1 := by
  intro s h
  unfold blockSlot at h
  split at h
  · split at h
    · cases h
    · simp only [List.mem_singleton] at h; subst h; exact Nat.le_refl _
  · cases h

theorem blockType_after {t p q} (h : readBlockType b p = .ok (t, q)) : p ≤ q := by
  obtain ⟨_, _, rfl, _⟩ := Local.blockType _ _ _ _ h
  omega

theorem slots_after {p} : ∀ s ∈ slots b p, p+1 ≤ s.1 := by
  intro s h
  have a1 := after_le b (p+1)
  have a2 := after_le b (after b (p+1))
  unfold slots at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at h)
    all_goals try (rcases h with rfl | rfl <;> dsimp only <;> omega)
    all_goals try (subst h; exact Nat.le_refl _)
    iterate 4 exact blockSlot_after s h
    · rcases List.mem_append.mp h with h | h
      · exact blockSlot_after s h
      · split at h
        · rename_i r e
          have := catchSlots_after s h
          have := blockType_after e
          have := after_le b r
          omega
        · cases h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact a1
        · simp only [List.mem_singleton] at h; subst h; dsimp only; omega
      iterate 3 simp only [List.mem_singleton] at h; subst h; exact a1
      cases h
    iterate 2
      split at h
      · have := accessSlot_after s h; omega
      · cases h
    split at h
    · have := accessSlot_after s h; omega
    · cases h

theorem Goes.first {p' m'} (h : Decode.byte b' p' = .ok (x, m')) (k : Goes C D b b' all (tokenAfter x) m' t q r) : Goes C D b b' all readToken p' t q r := by
  obtain ⟨t', q', vals', e, more⟩ := k
  exact ⟨t', q', vals', token_get.mpr ⟨x, m', h, e⟩, more⟩

end WasmLink.Meaning
