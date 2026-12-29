import WasmLinkValidBody

/-! `body_moved`: a function body that a linker has filled in is the same code with the new numbers, and perhaps some room
for later edits. -/
namespace WasmLink.Meaning
open CoreLink

variable {o : ObjectFile} {zero : Bool} {C D : Context} {b b' : ByteArray} {all : List (Fixup × Nat)}

theorem get_assoc {g : Get α} {f : α → Get β} {h : β → Get γ} : (g >>= f) >>= h = g >>= fun x => f x >>= h := by
  funext b p
  change (match (match g b p with | .ok (v, q) => f v b q | .error e => .error e) with | .ok (v, q) => h v b q | .error e => .error e) =
    (match g b p with | .ok (v, q) => (match f v b q with | .ok (v, q) => h v b q | .error e => .error e) | .error e => .error e)
  cases g b p <;> rfl

theorem op_one {f : Nat → WasmLink.Op} (h : tokenAfter x = do return .op (← readOp x)) (k : readOp x = do return f (← Decode.u32)) :
    tokenAfter x = do return .op (f (← Decode.u32)) := by rw [h, k]; exact get_assoc

theorem op_two {f : Nat → Nat → WasmLink.Op} (h : tokenAfter x = do return .op (← readOp x)) (k : readOp x = do return f (← Decode.u32) (← Decode.u32)) :
    tokenAfter x = do return .op (f (← Decode.u32) (← Decode.u32)) := by
  rw [h, k, get_assoc]
  congr 1
  funext n
  exact get_assoc

/-- A reader of a memory access, up to its opcode. -/
def Accesses (g : Get WasmLink.Op) : Prop :=
  ∃ i o n at_, ∃ tail : Get Unit, Local tail ∧ g = do let a ← readMemArg; tail; return .access i o n at_ a

/-- Loads and stores that are not vector instructions. -/
theorem readOp_access {x : Nat} (h : 0x28 ≤ x ∧ x ≤ 0x3e) : Accesses (readOp x) ∧ tokenAfter x = do return .op (← readOp x) := by
  obtain ⟨l, u⟩ := h
  match x with
  | 0x28 | 0x29 | 0x2a | 0x2b | 0x2c | 0x2d | 0x2e | 0x2f | 0x30 | 0x31 | 0x32 | 0x33 | 0x34 | 0x35 | 0x36 | 0x37 | 0x38 | 0x39 | 0x3a | 0x3b
  | 0x3c | 0x3d | 0x3e => exact ⟨⟨_, _, _, _, pure (), .pure _, rfl⟩, rfl⟩
  | n+0x3f => omega

theorem vector_access : ∃ f, readVectorOp = Decode.u32 >>= f ∧ ∀ n, n ≤ 11 ∨ 84 ≤ n ∧ n ≤ 93 → Accesses (f n) := by
  refine ⟨_, rfl, fun n h => ?_⟩
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 92 | 93 => exact ⟨_, _, _, _, pure (), .pure _, rfl⟩
  | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 => exact ⟨_, _, _, _, _, .bind .nat fun _ => .check, rfl⟩
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 |
    35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 |
    58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 |
    81 | 82 | 83 => omega
  | n+94 => omega

theorem atomic_access : ∃ f, readAtomicOp = Decode.u32 >>= f ∧ ∀ n, n ≤ 2 ∨ 16 ≤ n → Accesses (f n) ∨ ∀ b p r, f n b p ≠ .ok r := by
  refine ⟨_, rfl, fun n h => ?_⟩
  match n with
  | 0 | 1 | 2 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |
    37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 |
    60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 => exact .inl ⟨_, _, _, _, pure (), .pure _, rfl⟩
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega
  | n+79 =>
    refine .inr fun b p r e => ?_
    obtain ⟨_, _, k, _⟩ := get_bind.mp e
    have := (get_check.mp k).1
    simp at this

/-- What `still` says of a memory access is all that its type needs. -/
theorem access_moved (R : Renumbers o zero b C D all) {a a' : MemArg} (s : Token.still (.op (.access i j n at_ a)) = true) (al : a'.align = a.align)
    (me : a'.memory = a.memory) (w : wideMemory o.module = true ∨ (a.offset < 2^32 → a'.offset < 2^32)) :
    (Token.op (.access i j n at_ a)).Moved C D (.op (.access i j n at_ a')) := by
  simp only [Token.still, Op.still, Bool.and_eq_true, beq_iff_eq] at s
  refine .op (.access s.1.1 s.1.2 ?_ al)
  rw [me, s.2]
  intro l hl
  obtain ⟨k, hk, m⟩ := R.memory l hl
  refine ⟨k, hk, m, fun narrow => ?_⟩
  rcases w with w | w
  · rw [R.wide w l hl] at narrow; cases narrow
  · exact w

/-- An instruction with a memory access after its opcode. -/
theorem Reach.accesses (R : Renumbers o zero b C D all) {g : Get WasmLink.Op} (a : Accesses g) (h : Reach b b' m m' fs vals) (sub : Sub vals all)
    (e : (do return .op (← g) : Get Token) b m = .ok (t, q)) (still : Token.still t = true) (fl : fills o zero b (accessSlot b m) fs = some r)
    (c : Clear r q) (more : q < b.size) : Goes C D b b' all (do return .op (← g)) m' t q r := by
  obtain ⟨i, o', n, at_, tail, lt, rfl⟩ := a
  refine h.access (f := fun a => .op (.access i o' n at_ a)) lt (get_assoc.trans (by congr 1; funext a; exact get_assoc)) sub e fl c more ?_
  intro a a' al me w ht
  exact access_moved R (ht ▸ still) al me w

theorem Reach.number {m m' n fs vals} (h : Reach b b' m m' fs vals) (u : Decode.u32 b m = .ok (n, m1)) (more : m1 < b.size) (c : Clear fs m1) :
    ∃ m1', Decode.u32 b' m' = .ok (n, m1') ∧ Reach b b' m1 m1' fs vals := by
  obtain ⟨m1', u', h', _⟩ := h.skip .u32 u more c
  exact ⟨m1', u', h'⟩

theorem Accesses.local_ {g : Get WasmLink.Op} (a : Accesses g) : Local g := by
  obtain ⟨_, _, _, _, _, lt, rfl⟩ := a
  exact .bind .memArg fun _ => .bind lt fun _ => .pure _

theorem Local.le {g : Get α} (h : Local g) (e : g b p = .ok (v, q)) : p ≤ q := by
  obtain ⟨_, _, rfl, _⟩ := h _ _ _ _ e
  omega

theorem Goes.after {g : Get Token} {f : Nat → Get Token} (hg : g = Decode.u32 >>= f) (u : Decode.u32 b' m' = .ok (n, m1'))
    (k : Goes C D b b' all (f n) m1' t q r) : Goes C D b b' all g m' t q r := by
  obtain ⟨t', q', vals', e, more⟩ := k
  exact ⟨t', q', vals', by rw [hg]; exact get_bind.mpr ⟨n, m1', u, e⟩, more⟩

/-- A block, before its body. -/
theorem block_moved (R : Renumbers o zero b C D all) {p p' fs vals x m bt q ss r z} (h : Reach b b' p p' fs vals) (sub : Sub vals all)
    (ex : Decode.byte b p = .ok (x, m)) (open_ : [0x02, 0x03, 0x04, 0x06, 0x1f].contains x = true) (e : readBlockType b m = .ok (bt, q))
    (still : BlockType.still bt = true) (fl : fills o zero b (blockSlot b m ++ ss) fs = some r) (c : Clear r z) (le : q ≤ z) (more : z < b.size)
    (later : ∀ s ∈ ss, q ≤ s.1) :
    ∃ m' bt' q' fs' vals', Decode.byte b' p' = .ok (x, m') ∧ readBlockType b' m' = .ok (bt', q') ∧ bt.Moved C D bt' ∧ fills o zero b ss fs' = some r ∧
      Reach b b' q q' fs' vals' ∧ Sub vals' all := by
  have after_ := blockType_after e
  obtain ⟨ch, rest, hl, k⟩ := blockType_get.mp e
  have plain : BlockType.quiet bt = true → fills o zero b ss fs = some r → ∃ m' bt' q' fs' vals', Decode.byte b' p' = .ok (x, m') ∧
      readBlockType b' m' = .ok (bt', q') ∧ bt.Moved C D bt' ∧ fills o zero b ss fs' = some r ∧ Reach b b' q q' fs' vals' ∧ Sub vals' all := by
    intro quiet fl
    have clear := fills_clear fl c le later
    obtain ⟨m', ex', h1⟩ := h.first ex (by omega) (clear.mono after_)
    obtain ⟨q', e', h2, _⟩ := h1.skip .blockType e (by omega) clear
    refine ⟨m', bt, q', fs, vals, ex', e', ?_, fl, h2, sub⟩
    cases bt with
    | empty => exact .empty
    | result => exact .result still
    | type => cases quiet
  unfold blockSlot at fl
  rw [byteOf_of hl] at fl
  dsimp only at fl
  split at fl
  · rename_i short
    split at k
    · obtain ⟨rfl, _⟩ := k; exact plain rfl fl
    · obtain ⟨_, rfl, _⟩ := k; exact plain rfl fl
  · rename_i long
    rw [ite_eq_right (by omega), ite_eq_right long] at k
    obtain ⟨i, pos, rfl, k⟩ := k
    have u := signed_unsigned (bits := 32) (by decide) k pos
    have nu : numberAt b m = i.toNat := (u32_after u).2.1
    cases fs with
    | nil => simp [fills, Slot.bare] at fl
    | cons fx fs =>
      simp only [List.singleton_append, fills, Slot.bare, Bool.false_eq_true, ite_false, nu] at fl
      split at fl
      · rename_i here
        split at fl
        · rename_i takes
          have kind : fx.kind = 6 := by simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at takes; exact takes.1
          obtain ⟨m', n', q', vals', ex', rfl, e', _, h'⟩ := h.block ex open_ here kind k pos
          obtain ⟨ty, h1, h2⟩ := R.type _ i.toNat n' (.inr (.inl ⟨fx, sub _ List.mem_cons_self, takes, rfl⟩))
          exact ⟨m', _, q', fs, vals', ex', e', .type h1 h2, fl, h', fun x m => sub x (List.mem_cons_of_mem _ m)⟩
        · cases fl
      · cases fl

/-- **An instruction that a linker has filled in is the same instruction with the new numbers.** -/
theorem token_moved (R : Renumbers o zero b C D all) {p p' fs vals t q r} (h : Reach b b' p p' fs vals) (sub : Sub vals all)
    (e : readToken b p = .ok (t, q)) (still : Token.still t = true) (quiet : (!(slots b p).isEmpty || Token.quiet t) = true)
    (fl : fills o zero b (slots b p) fs = some r) (c : Clear r q) (more : q < b.size) : Goes C D b b' all readToken p' t q r := by
  by_cases empty : slots b p = []
  · rw [empty] at fl quiet
    cases fl
    obtain ⟨q', e', h', _⟩ := h.skip .token e more c
    exact ⟨t, q', vals, e', quiet_moved R still (by simpa using quiet), h', sub⟩
  clear quiet
  have full := empty
  have after_ := slots_after (b := b) (p := p)
  obtain ⟨x, m, ex, e⟩ := token_get.mp e
  obtain ⟨ch, hl, rfl, rfl⟩ := nat_get.mp ex
  have le : p+1 ≤ q := by
    obtain ⟨_, _, rfl, _⟩ := Local.tokenAfter _ _ _ _ _ e
    omega
  obtain ⟨m', ex', h1⟩ := h.first ex (by omega) (fills_clear fl c le after_)
  have k7 : ∀ {k : Slot} {n fx}, k ∈ [Slot.func, .reference, .type, .global, .assigned, .table, .tag] → k.takes o n fx = true →
      (field? fx.kind).map (·.1) = some ⟨.uleb, 32⟩ := by
    intro k n fx m t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Slot.takes, Bool.and_eq_true, decide_eq_true_eq] at t <;> rw [t.1] <;> rfl
  have block : ∀ {f : BlockType → Token}, tokenAfter ch.toNat = (do return f (← readBlockType)) → [0x02, 0x03, 0x04, 0x06, 0x1f].contains ch.toNat = true →
      (∀ t u, t.Moved C D u → (f t).Moved C D (f u)) → (∀ t, Token.still (f t) = BlockType.still t) → fills o zero b (blockSlot b (p+1)) fs = some r →
      Goes C D b b' all readToken p' t q r := by
    intro f hf open_ mv st fl
    rw [hf] at e
    obtain ⟨bt, _, eb, e⟩ := get_bind.mp e
    cases get_pure.mp e
    obtain ⟨m', bt', q', fs', vals', ex', eb', mb, fl, h', sub'⟩ := block_moved R h sub ex open_ eb (by rw [← st]; exact still)
      (ss := []) (by simpa using fl) c (Nat.le_refl _) more (by simp)
    cases fl
    exact .first ex' ⟨f bt', q', vals', by rw [hf]; exact get_bind.mpr ⟨bt', q', eb', rfl⟩, mv _ _ mb, h', sub'⟩
  unfold slots at fl full
  rw [byteOf_of hl] at fl full
  dsimp only at fl full
  split at fl
  case h_1 k => exact block (f := .block) (by rw [k]; rfl) (by rw [k]; rfl) (fun _ _ => .block) (fun _ => rfl) fl
  case h_2 k => exact block (f := .loop) (by rw [k]; rfl) (by rw [k]; rfl) (fun _ _ => .loop) (fun _ => rfl) fl
  case h_3 k => exact block (f := .if) (by rw [k]; rfl) (by rw [k]; rfl) (fun _ _ => .if) (fun _ => rfl) fl
  case h_4 k => exact block (f := .try) (by rw [k]; rfl) (by rw [k]; rfl) (fun _ _ => .try) (fun _ => rfl) fl
  case h_5 k => rw [k] at e ex'; exact .first ex' (h1.one (f := fun n => .catch (some n)) rfl sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .catch (R.tag _ n n' f))
  case h_6 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .throw) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.throw (R.tag _ n n' f)))
  case h_7 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .call) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.call (R.func _ n n' f)))
  case h_8 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .returnCall) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.returnCall (R.func _ n n' f)))
  case h_9 k =>
    rw [k] at e ex'
    exact .first ex' (h1.one (op_one (f := .refFunc) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f =>
      .op (.refFunc (R.reference _ n n' (by rw [byteOf_of hl, show ch = 0xd2 from UInt8.toNat_inj.mp k]) f).1
        (R.reference _ n n' (by rw [byteOf_of hl, show ch = 0xd2 from UInt8.toNat_inj.mp k]) f).2))
  case h_10 k =>
    rw [k] at e ex'
    exact .first ex' (h1.two (op_two (f := .callIndirect) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) (fun _ _ => k7 (by simp)) fun n n' i i' f g => by
      obtain ⟨_, h1, h2⟩ := R.type _ n n' (.inl f)
      exact .op (.callIndirect h1 h2 (R.table _ i i' g)))
  case h_11 k =>
    rw [k] at e ex'
    exact .first ex' (h1.two (op_two (f := .returnCallIndirect) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) (fun _ _ => k7 (by simp)) fun n n' i i' f g => by
      obtain ⟨_, h1, h2⟩ := R.type _ n n' (.inl f)
      exact .op (.returnCallIndirect h1 h2 (R.table _ i i' g)))
  case h_12 k =>
    rw [k] at e ex'
    exact .first ex' (h1.one (op_one (f := .callRef) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => by
      obtain ⟨_, h1, h2⟩ := R.type _ n n' (.inl f)
      exact .op (.callRef h1 h2))
  case h_13 k =>
    rw [k] at e ex'
    exact .first ex' (h1.one (op_one (f := .returnCallRef) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => by
      obtain ⟨_, h1, h2⟩ := R.type _ n n' (.inl f)
      exact .op (.returnCallRef h1 h2))
  case h_14 k =>
    rw [k] at e
    obtain ⟨bt, q1, eb, e⟩ := get_bind.mp e
    obtain ⟨cs, _, ec, e⟩ := get_bind.mp e
    cases get_pure.mp e
    obtain ⟨n, q2, eu, ec⟩ := get_bind.mp ec
    rw [eb] at fl
    dsimp only at fl
    rw [(u32_after eu).1, (u32_after eu).2.1] at fl
    have l1 := (u32_after eu).2.2
    have l2 : q2 ≤ q := by obtain ⟨_, _, rfl, _⟩ := Local.many .catch _ _ _ _ _ _ ec; omega
    have pos : ∀ s ∈ catchSlots b n q2, q2 ≤ s.1 := catchSlots_after
    obtain ⟨m', bt', q1', fs', vals', ex', eb', mb, fl, h', sub'⟩ := block_moved R h sub ex (by rw [k]; rfl) eb still fl c (by omega) more
      (fun s hs => by have := pos s hs; omega)
    obtain ⟨q2', eu', h'⟩ := h'.number eu (by omega) (fills_clear fl c l2 pos)
    obtain ⟨cs', q', vals', ec', mc, h', sub'⟩ := h'.catches R.tag sub' .nil ec fl c (Nat.le_refl _) more
    refine .first ex' ⟨.tryTable bt' cs'.toList, q', vals', ?_, .tryTable mb mc, h', sub'⟩
    rw [k]
    exact get_bind.mpr ⟨bt', q1', eb', get_bind.mpr ⟨cs', q', get_bind.mpr ⟨n, q2', eu', ec'⟩, rfl⟩⟩
  case h_15 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .globalGet) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.globalGet (R.global _ n n' f)))
  case h_16 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .globalSet) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.globalSet (R.assigned _ n n' (by rw [byteOf_of hl, show ch = 0x24 from UInt8.toNat_inj.mp k]) f)))
  case h_17 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .tableGet) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.tableGet (R.table _ n n' f)))
  case h_18 k => rw [k] at e ex'; exact .first ex' (h1.one (op_one (f := .tableSet) rfl rfl) sub e fl c more (fun _ _ => k7 (by simp)) fun n n' f => .op (.tableSet (R.table _ n n' f)))
  case h_19 k => rw [k] at e ex'; exact .first ex' (h1.constant (f := .op (.const .i32)) (bits := 32) get_assoc sub e fl c more (.op (.const rfl)))
  case h_20 k => rw [k] at e ex'; exact .first ex' (h1.constant (f := .op (.const .i64)) (bits := 64) get_assoc sub e fl c more (.op (.const rfl)))
  case h_21 k =>
    rw [k] at e ex' full
    obtain ⟨f, hf, f14, f15, f16, f17⟩ : ∃ f, readMiscOp = Decode.u32 >>= f ∧ (f 14 = do return .tableCopy (← Decode.u32) (← Decode.u32)) ∧
      (f 15 = do return .tableGrow (← Decode.u32)) ∧ (f 16 = do return .tableSize (← Decode.u32)) ∧ (f 17 = do return .tableFill (← Decode.u32)) :=
      ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    have hg : tokenAfter 0xfc = Decode.u32 >>= fun n => do return .op (← f n) := by
      rw [show tokenAfter 0xfc = do return .op (← readMiscOp) from rfl, hf]; exact get_assoc
    rw [hg] at e
    obtain ⟨n, m1, u, e⟩ := get_bind.mp e
    rw [(u32_after u).1, (u32_after u).2.1] at fl full
    have single : ∀ {g : Nat → WasmLink.Op}, (f n = do return g (← Decode.u32)) → (∀ i i', Filled o zero all .table m1 i i' → (g i).Moved C D (g i')) →
        fills o zero b [(m1, .table)] fs = some r → Goes C D b b' all readToken p' t q r := by
      intro g hn mv fl
      have hn : (do return .op (← f n) : Get Token) = do return .op (g (← Decode.u32)) := by rw [hn]; exact get_assoc
      have l1 : m1 ≤ q := Local.le (by rw [hn]; exact .bind .u32 fun _ => .pure _) e
      obtain ⟨m1', u', h2⟩ := h1.number u (by omega) (fills_clear fl c l1 (by simp))
      exact .first ex' (.after hg u' (h2.one (f := fun i => .op (g i)) hn sub e fl c more (fun _ _ => k7 (by simp)) fun i i' f => .op (mv i i' f)))
    split at fl
    · have hn : (do return .op (← f 14) : Get Token) = do return .op (.tableCopy (← Decode.u32) (← Decode.u32)) := by
        rw [f14, get_assoc]
        congr 1
        funext _
        exact get_assoc
      have l1 : m1 ≤ q := Local.le (by rw [hn]; exact .bind .u32 fun _ => .bind .u32 fun _ => .pure _) e
      obtain ⟨m1', u', h2⟩ := h1.number u (by omega) (fills_clear fl c l1 (by simp [after_le]))
      exact .first ex' (.after hg u' (h2.two (f := fun i j => .op (.tableCopy i j)) hn sub e fl c more (fun _ _ => k7 (by simp)) (fun _ _ => k7 (by simp))
        fun i i' j j' f g => .op (.tableCopy (R.table _ i i' f) (R.table _ j j' g))))
    · exact single f15 (fun i i' f => .tableGrow (R.table _ i i' f)) fl
    · exact single f16 (fun i i' f => .tableSize (R.table _ i i' f)) fl
    · exact single f17 (fun i i' f => .tableFill (R.table _ i i' f)) fl
    · rename_i n14 n15 n16 n17
      refine absurd (show (match n with | 14 => _ | 15 | 16 | 17 => _ | _ => ([] : List (Nat × Slot))) = [] from ?_) full
      split <;> first | rfl | exact absurd rfl ‹_› 
  case h_22 k =>
    rw [k] at e ex' full
    obtain ⟨f, hf, acc⟩ := vector_access
    have hg : tokenAfter 0xfd = Decode.u32 >>= fun n => do return .op (← f n) := by
      rw [show tokenAfter 0xfd = do return .op (← readVectorOp) from rfl, hf]; exact get_assoc
    rw [hg] at e
    obtain ⟨n, m1, u, e⟩ := get_bind.mp e
    rw [(u32_after u).1, (u32_after u).2.1] at fl full
    split at fl
    · rename_i range
      have acc := acc n range
      have l1 : m1 ≤ q := Local.le (.bind acc.local_ fun _ => .pure _) e
      obtain ⟨m1', u', h2⟩ := h1.number u (by omega) (fills_clear fl c l1 accessSlot_after)
      exact .first ex' (.after hg u' (h2.accesses R acc sub e still fl c more))
    · rename_i range
      exact absurd (ite_eq_right range) full
  case h_23 k =>
    rw [k] at e ex' full
    obtain ⟨f, hf, acc⟩ := atomic_access
    have hg : tokenAfter 0xfe = Decode.u32 >>= fun n => do return .op (← f n) := by
      rw [show tokenAfter 0xfe = do return .op (← readAtomicOp) from rfl, hf]; exact get_assoc
    rw [hg] at e
    obtain ⟨n, m1, u, e⟩ := get_bind.mp e
    rw [(u32_after u).1, (u32_after u).2.1] at fl full
    split at fl
    · rename_i range
      have acc : Accesses (f n) := by
        refine (acc n range).resolve_right fun no => ?_
        obtain ⟨_, _, e, _⟩ := get_bind.mp e
        exact no _ _ _ e
      have l1 : m1 ≤ q := Local.le (.bind acc.local_ fun _ => .pure _) e
      obtain ⟨m1', u', h2⟩ := h1.number u (by omega) (fills_clear fl c l1 accessSlot_after)
      exact .first ex' (.after hg u' (h2.accesses R acc sub e still fl c more))
    · rename_i range
      exact absurd (ite_eq_right range) full
  case h_24 =>
    split at fl
    · rename_i range
      obtain ⟨acc, hg⟩ := readOp_access range
      rw [hg] at e
      exact .first ex' (by rw [hg]; exact h1.accesses R acc sub e still fl c more)
    · rename_i range
      refine absurd ?_ full
      split <;> simp_all

/-! ## Whole bodies -/

/-- Code that goes on after other code. -/
def _root_.WasmLink.Code.then : Code → Code → Code
  | .nil, r => r
  | .op x c, r => .op x (c.then r)
  | .block t a c, r => .block t a (c.then r)
  | .loop t a c, r => .loop t a (c.then r)
  | .cond t a e c, r => .cond t a e (c.then r)
  | .tryTable t cs a c, r => .tryTable t cs a (c.then r)
  | .tryCatch t a hs c, r => .tryCatch t a hs (c.then r)
  | .tryDelegate t a l c, r => .tryDelegate t a l (c.then r)

/-- Code that needs nothing and leaves everything alone can follow any other. -/
theorem _root_.WasmLink.Typed.then {C : Context} {r : Code} {outs : List ValType} (idle : ∀ known s, allFit C s outs.reverse = true → Typed C known r s outs) :
    ∀ {c : Code} {known s}, Typed C known c s outs → Typed C known (c.then r) s outs
  | .nil, _, _, .nil fit => idle _ _ fit
  | .op _ _, _, _, .op e k => .op e (k.then idle)
  | .op _ _, _, _, .final e k => .final e (k.then idle)
  | .block _ _ _, _, _, .block a b c k => .block a b c (k.then idle)
  | .loop _ _ _, _, _, .loop a b c k => .loop a b c (k.then idle)
  | .cond _ _ _ _, _, _, .cond a b c d k => .cond a b c d (k.then idle)
  | .tryTable _ _ _ _, _, _, .tryTable a b c d k => .tryTable a b c d (k.then idle)
  | .tryCatch _ _ _ _, _, _, .tryCatch a b c d k => .tryCatch a b c d (k.then idle)
  | .tryDelegate _ _ _ _, _, _, .tryDelegate a b c d k => .tryDelegate a b c d (k.then idle)

/-- Pieces of code that wait for what follows, and pass it on to their end. -/
def Passing (fs : Decode.Pieces) : Prop := ∀ f ∈ fs, ∀ a r, f (Code.then a r) = (f a).then r

theorem Passing.close {fs : Decode.Pieces} (h : Passing fs) (r : Code) : fs.foldl (fun rest f => f rest) r = fs.close.then r := by
  suffices ∀ a, fs.foldl (fun rest f => f rest) (Code.then a r) = (fs.foldl (fun rest f => f rest) a).then r from this .nil
  induction fs with
  | nil => exact fun _ => rfl
  | cons f fs ih =>
    intro a
    simp only [List.foldl_cons, h f List.mem_cons_self]
    exact ih (fun g m => h g (List.mem_cons_of_mem _ m)) _

/-- Every open body passes on what follows. -/
def _root_.WasmLink.Place.Passing (s : Place) : Prop := Meaning.Passing s.now ∧ ∀ x ∈ s.outer, Meaning.Passing x.2

theorem finish_then (f : Decode.Frame) (a c r : Code) : f.finish a (c.then r) = (f.finish a c).then r := by cases f <;> rfl

theorem Passing.cons {f : Code → Code} {fs} (h : ∀ a r, f (Code.then a r) = (f a).then r) (k : Passing fs) : Passing (f::fs) := by
  intro g m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact k g m

theorem Place.Passing.step {s u : Place} (h : s.Passing) {t : Token} (k : s.step t = some (.inr u)) : u.Passing := by
  obtain ⟨now, outer⟩ := s
  obtain ⟨hn, ho⟩ := h
  have empty : Meaning.Passing [] := by intro f m; cases m
  have push : ∀ {f}, ∀ x ∈ (f, now)::outer, Meaning.Passing x.2 := by
    intro f x m
    rcases List.mem_cons.mp m with rfl | m
    · exact hn
    · exact ho x m
  cases t <;> simp only [Place.step] at k
  case op => cases k; exact ⟨hn.cons fun _ _ => rfl, ho⟩
  case block | loop | «if» | «try» | tryTable => cases k; exact ⟨empty, push⟩
  case «end» =>
    split at k <;> cases k
    exact ⟨(ho _ List.mem_cons_self).cons (finish_then _ _), fun x m => ho x (List.mem_cons_of_mem _ m)⟩
  case «else» =>
    split at k <;> cases k
    have top := ho _ List.mem_cons_self
    refine ⟨empty, fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact top
    · exact ho x (List.mem_cons_of_mem _ m)
  case «catch» =>
    split at k
    · obtain ⟨_, _, k⟩ := Option.map_eq_some_iff.mp k
      cases k
      have top := ho _ List.mem_cons_self
      refine ⟨empty, fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact top
      · exact ho x (List.mem_cons_of_mem _ m)
    · cases k
  case delegate =>
    split at k <;> cases k
    exact ⟨(ho _ List.mem_cons_self).cons fun _ _ => rfl, fun x m => ho x (List.mem_cons_of_mem _ m)⟩

/-- The decoder needs no more steps than there are bytes. -/
theorem code_fuel {b : ByteArray} {c q} : ∀ {n : Nat} {s : Place} {p}, p ≤ b.size → Decode.code n s.now s.outer b p = .ok (c, q) →
    ∀ m, b.size-p < m → Decode.code m s.now s.outer b p = .ok (c, q) := by
  intro n
  induction n with
  | zero => intro s p _ h; simp [Decode.code, Get.fail] at h
  | succ n ih =>
    intro s p low h m more
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    obtain ⟨t, z, e, h⟩ := code_step.mp h
    refine code_step.mpr ⟨t, z, e, h.imp id ?_⟩
    rintro ⟨u, hu, k⟩
    obtain ⟨s', es, rfl, ts⟩ := Local.token _ _ _ _ e
    rw [show readToken = Get.byte >>= fun c => tokenAfter c.toNat from get_assoc] at ts
    obtain ⟨_, _, rfl⟩ := Takes.cons ts
    have room := left_step low es
    exact ⟨u, hu, ih room k m (by simp only [List.length_cons] at room ⊢; omega)⟩

/-- `nop`s. -/
def nops : Nat → Code
  | 0 => .nil
  | n+1 => .op (.plain [] []) (nops n)

/-- What `room` decodes to. -/
def roomCode (n : Nat) : Code := if n < 4 then nops n else .op (.const .i32) (.op .drop (nops (n-4)))

theorem nops_idle {C : Context} {outs} : ∀ {n known s}, allFit C s outs.reverse = true → Typed C known (nops n) s outs
  | 0, _, _, h => .nil h
  | _+1, _, s, h => .op (ins := []) (mid := []) (below := s) (.fixed (outs := []) rfl rfl) (nops_idle h)

theorem room_idle {C : Context} {outs n known s} (h : allFit C s outs.reverse = true) : Typed C known (roomCode n) s outs := by
  unfold roomCode
  split
  · exact nops_idle h
  · exact .op (ins := []) (below := s) (.fixed (outs := [.i32]) rfl rfl) (.op (ins := [.val .i32]) (below := s) .drop (nops_idle h))

theorem read_nops {b : ByteArray} : ∀ {n now p}, p ≤ b.size → left b p = .replicate n 0x01++[0x0b] →
    Decode.code (n+1) now [] b p = .ok (now.foldl (fun rest f => f rest) (nops n), b.size)
  | 0, now, p, low, h => by
    have next := left_cons h
    refine code_step (s := ⟨now, []⟩) |>.mpr ⟨.end, p+1, token_get.mpr ⟨0x0b, p+1, nat_get.mpr ⟨0x0b, by rw [next]; exact h, rfl, rfl⟩, rfl⟩, .inl ⟨rfl, ?_⟩⟩
    exact left_end (left_step (s := [0x0b]) low h) next
  | n+1, now, p, low, h => by
    have next := left_cons h
    exact code_step (s := ⟨now, []⟩) |>.mpr ⟨.op (.plain [] []), p+1,
      token_get.mpr ⟨0x01, p+1, nat_get.mpr ⟨0x01, by rw [next]; exact h, rfl, rfl⟩, rfl⟩,
      .inr ⟨_, rfl, read_nops (now := .op (.plain [] [])::now) (left_step (s := [0x01]) low h) next⟩⟩

theorem read_room {b : ByteArray} {n now p} (low : p ≤ b.size) (h : left b p = room n++[0x0b]) :
    ∃ m, Decode.code m now [] b p = .ok (now.foldl (fun rest f => f rest) (roomCode n), b.size) := by
  unfold room at h
  unfold roomCode
  split at h
  · rename_i small
    rw [ite_eq_left small]
    exact ⟨_, read_nops low h⟩
  · rename_i large
    rw [ite_eq_right large]
    have number : getSigned 32 b (p+1) = .ok (0, p+3) :=
      sleb_takes (bits := 32) (k := 5) (s := [0x80, 0x00]) (v := 0) (by decide) (by decide) (by decide) b (p+1) _
        (left_step (s := [0x41]) low h) (left_append (s := [0x41]) h)
    have drop := left_append (s := [0x41, 0x80, 0x00]) h
    have rest := left_append (s := [0x41, 0x80, 0x00, 0x1a]) h
    refine ⟨n-4+1+1+1, code_step (s := ⟨now, []⟩) |>.mpr ⟨.op (.const .i32), p+3,
      token_get.mpr ⟨0x41, p+1, nat_get.mpr ⟨0x41, by rw [left_cons h]; exact h, rfl, rfl⟩, ?_⟩, .inr ⟨_, rfl, ?_⟩⟩⟩
    · exact get_bind.mpr ⟨_, _, get_bind.mpr ⟨_, _, number, rfl⟩, rfl⟩
    refine code_step (s := ⟨_::now, []⟩) |>.mpr ⟨.op .drop, p+4,
      token_get.mpr ⟨0x1a, p+4, nat_get.mpr ⟨0x1a, by rw [show left b (p+4) = _ from rest]; exact drop, rfl, rfl⟩, rfl⟩, .inr ⟨_, rfl, ?_⟩⟩
    exact read_nops (now := _::_::now) (left_step (s := [0x41, 0x80, 0x00, 0x1a]) low h) rest

theorem Place.step_end {s : Place} {t : Token} {c : Code} (h : s.step t = some (.inl c)) : t = .end ∧ s.outer = [] ∧ c = s.now.close := by
  obtain ⟨now, outer⟩ := s
  cases t <;> simp only [Place.step] at h
  case «end» => split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩
  case «catch» =>
    split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h
    · cases h
  case «else» | delegate => split at h <;> cases h
  all_goals cases h

theorem token_end {b p q} (h : readToken b p = .ok (.end, q)) : left b p = 0x0b::left b (p+1) ∧ q = p+1 := by
  obtain ⟨x, m, ex, e⟩ := token_get.mp h
  obtain ⟨c, hl, rfl, rfl⟩ := nat_get.mp ex
  have only : ∀ x, tokenAfter x b (p+1) = .ok (.end, q) → x = 0x0b ∧ q = p+1 := by
    intro x
    unfold tokenAfter
    split <;> intro e
    · cases e; exact ⟨rfl, rfl⟩
    all_goals
      first
      | cases e; done
      | obtain ⟨_, _, _, e⟩ := get_bind.mp e
        first
        | cases get_pure.mp e
        | obtain ⟨_, _, _, e⟩ := get_bind.mp e
          cases get_pure.mp e
  obtain ⟨k, rfl⟩ := only _ e
  rw [show c = 0x0b from UInt8.toNat_inj.mp k] at hl
  exact ⟨hl, rfl⟩

theorem code_moved (R : Renumbers o zero b C D all) {c : Code} : ∀ {n p p' fs vals} {s u : Place}, relatedFrom o zero b n p fs = true →
    Reach b b' p p' fs vals → Sub vals all → s.Moved C D u → u.Passing → ∀ {k}, Decode.code k s.now s.outer b p = .ok (c, b.size) →
    ∃ m c' r, Decode.code m u.now u.outer b' p' = .ok (c'.then (roomCode r), b'.size) ∧ c.Moved C D c'
  | 0, _, _, _, _, _, _, rel, _, _, _, _, _, _ => by cases rel
  | n+1, p, p', fs, vals, s, u, rel, h, sub, mv, pass, 0, e => by simp [Decode.code, Get.fail] at e
  | n+1, p, p', fs, vals, s, u, rel, h, sub, mv, pass, k+1, e => by
    obtain ⟨t, q, et, e⟩ := code_step.mp e
    simp only [relatedFrom, et, Bool.and_eq_true, Option.any_eq_true] at rel
    obtain ⟨⟨still, quiet⟩, r, fl, rel⟩ := rel
    rcases e with ⟨e, rfl⟩ | ⟨s', e, ek⟩
    · -- The last `end`.
      obtain ⟨rfl, outer, rfl⟩ := Place.step_end e
      obtain ⟨hl, last⟩ := token_end et
      have outer' : u.outer = [] := by
        have := mv.outer
        rw [outer] at this
        generalize u.outer = o at this ⊢
        cases this
        rfl
      have slots_ : slots b p = [] := by unfold slots; rw [byteOf_of hl]; rfl
      rw [slots_] at fl
      cases fl
      rw [ite_eq_right (Nat.lt_irrefl _), List.isEmpty_iff] at rel
      subst rel
      have empty : left b (p+1) = [] := by rw [← last, left, List.drop_eq_nil_of_le (by simp)]
      have same := h.same
      rw [hl, empty] at same
      rw [outer']
      generalize whole : [(0x0b : UInt8)] = input at same
      generalize out : left b' p' = output at same
      have moved := mv.now.close
      cases same with
      | rest =>
        subst whole
        exact ⟨1, _, 0, by rw [← pass.1.close]; exact read_nops (n := 0) h.low' out, moved⟩
      | @room _ bytes n on =>
        have : bytes = [] := by
          have := congrArg List.length whole
          rw [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
        subst this
        obtain ⟨m, e⟩ := read_room (now := u.now) h.low' (by simpa using out)
        exact ⟨m, _, n, by rw [← pass.1.close]; exact e, moved⟩
    · have more : q < b.size := by
        cases k with
        | zero => simp [Decode.code, Get.fail] at ek
        | succ k =>
          obtain ⟨_, _, et, _⟩ := code_step.mp ek
          obtain ⟨_, _, ex, _⟩ := token_get.mp et
          obtain ⟨_, hl, _⟩ := nat_get.mp ex
          exact left_bound hl
      rw [ite_eq_left more, Bool.and_eq_true] at rel
      obtain ⟨t', q', vals', et', mt, h', sub'⟩ := token_moved R h sub et still quiet fl rel.1 more
      obtain ⟨w, eu, next⟩ := Place.step_moved mv mt e
      cases next with
      | on mv' =>
        obtain ⟨m, c', r', em, mc⟩ := code_moved R rel.2 h' sub' mv' (Place.Passing.step pass eu) ek
        exact ⟨m+1, c', r', code_step.mpr ⟨t', q', et', .inr ⟨_, eu, em⟩⟩, mc⟩

theorem _root_.WasmLink.Local.locals : ∀ {n found}, Local (localsFrom n found)
  | 0, _ => .pure _
  | _+1, _ => .bind .u32 fun _ => .bind .valType fun _ => .bind .check fun _ => WasmLink.Local.locals

/-- **A body that a linker has filled in** is the input's code with the new numbers, and perhaps some room that does nothing. -/
theorem body_moved {input output : ByteArray} {fixups : List Fixup} {vals : List (Fixup × Nat)} {locals c}
    (rel : related o input fixups zero = true) (same : Same true 0 input.toList fixups output.toList vals) (R : Renumbers o zero input C D vals)
    (e : decodeBody input = .ok (locals, c)) :
    ∃ c' r, decodeBody output = .ok (locals, c'.then (roomCode r)) ∧ c.Moved C D c' ∧ locals.all ValType.flat = true := by
  simp only [decodeBody, bind_ok, Prod.exists] at e
  obtain ⟨n, p1, e1, _, p2, e2, _, p3, e3, _, e4, e⟩ := e
  cases e
  have full : p3 = input.size := by simpa using require_ok.mp e4
  subst full
  have el : (do localsFrom (← Decode.u32) #[] : Get (Array ValType)) input 0 = .ok (locals, p2) := get_bind.mpr ⟨n, p1, e1, e2⟩
  have le : Local (do localsFrom (← Decode.u32) #[] : Get (Array ValType)) := .bind .u32 fun _ => .locals
  simp only [related, readLocals, el, Bool.and_eq_true] at rel
  have more : p2 < input.size := by
    obtain ⟨k, hk⟩ : ∃ k, input.size+1-p2 = k ∧ Decode.code k [] [] input p2 = .ok (c, input.size) := ⟨_, rfl, e3⟩
    cases k with
    | zero => simp [Decode.code, Get.fail] at hk
    | succ k =>
      obtain ⟨_, _, et, _⟩ := (code_step (s := ⟨[], []⟩)).mp hk.2
      obtain ⟨_, _, ex, _⟩ := token_get.mp et
      obtain ⟨_, hl, _⟩ := nat_get.mp ex
      exact left_bound hl
  have start : Reach input output 0 0 fixups vals := ⟨Nat.zero_le _, Nat.zero_le _, by simpa [left, toList_data] using same⟩
  obtain ⟨p2', el', h, _⟩ := start.skip le el more rel.1.2
  obtain ⟨n', p1', e1', e2'⟩ := get_bind.mp el'
  have empty : Passing [] := by intro f m; cases m
  obtain ⟨m, c', r, em, mc⟩ := code_moved R (s := ⟨[], []⟩) (u := ⟨[], []⟩) rel.2 h (fun _ m => m) ⟨.nil, .nil⟩ ⟨empty, by simp⟩ e3
  refine ⟨c', r, ?_, mc, by simpa using rel.1.1⟩
  have em := code_fuel (s := ⟨[], []⟩) h.low' em (output.size+1-p2') (by have := h.low'; omega)
  simp only [decodeBody, bind_ok, Prod.exists]
  exact ⟨n', p1', e1', locals, p2', e2', _, output.size, em, (), by simp [require], rfl⟩

end WasmLink.Meaning
