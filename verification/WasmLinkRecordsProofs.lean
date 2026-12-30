import WasmLinkRecords
import WasmLinkPut

/-! The numbers that Bald fills in are those that the claim asks for, if its tables mean what `Records.Fits` says. -/
namespace WasmLink.Meaning
open CoreLink
set_option linter.unusedSimpArgs false

/-- Where a field of file `f` is: in code, or in the data segment `data`, which starts at address `here`. -/
def FieldIn (l : Link) (im : Image) (f : Nat) (fx : Fixup) (data here : Option Nat) : Prop :=
  data = none ∧ here = none ∨ ∃ s n info bytes fixups, data = some s ∧ here = some n ∧ im.at (.data f s 0) = some n ∧
    l.segment? f s = some (info, bytes, fixups) ∧ fx ∈ fixups

private theorem low (v : Int) (bits : Nat) : (((v % 2^bits).toNat : Nat) : Int) = v % 2^bits :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Nat.two_pow_pos bits; exact_mod_cast Nat.ne_of_gt this))

private theorem nat_low {n bits : Nat} (h : n < 2^bits) : ((n : Int) % 2^bits).toNat = n := by
  have : ((n : Int) % 2^bits) = n := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h)
  rw [this]; rfl

private theorem bits_of {k : Nat} {format role} (h : field? k = some (format, role)) : format.bits = 32 ∨ format.bits = 64 := by
  unfold field? at h
  split at h <;> cases h <;> simp

private theorem index_bits {k : Nat} {format role} (h : field? k = some (format, role))
    (x : role ∈ [.func, .global, .table, .tag, .type]) : format.bits = 32 := by
  unfold field? at h
  split at h <;> cases h <;> first | rfl | exact absurd x (by decide)

private theorem thing_holds {out im bits t offset} {m : Nat} (v : Int) (here : im.at t = some m) (same : v = m+offset) :
    (Claim.thing t offset).Holds out im bits (v % 2^bits).toNat :=
  ⟨m, here, by rw [low, same]⟩

/-- What the claim says of a field for an address, by what the symbol means. -/
private theorem pointer_cases {l im f here fx role i kind base near c}
    (h : Link.claim.pointer l im f here fx role i kind base near = .ok c) :
    ∃ s, l.symbol? (f, i) = some s ∧ s.kind = kind ∧ (
      c.at?.isSome = true ∧ here.isSome = true ∨
      (∃ t offset, l.address f i near = .ok (.thing t offset) ∧ t.isLoaderAddress = false ∧
        (near = false → l.options.movable = false) ∧
        (l.options.shared = true → (role = .fromThread → l.threadLocal t = true) ∧ (role = .fromHere → l.threadLocal t = false)) ∧
        c = .thing t (offset+fx.addend-(if l.options.shared = true ∧ l.threadLocal t = true then im.threadBase else base : Nat))) ∨
      (∃ a, l.address f i near = .ok (.number a) ∧ (near = true → l.options.movable = false) ∧
        (l.options.movable = true → here = none) ∧ c = .number (a+fx.addend-base)) ∨
      (∃ type, l.address f i near = .ok (.trap type) ∧ l.options.movable = false ∧ c = .trapAddress type base (Symbol.weak s)) ∨
      (l.address f i near = .ok .null ∧ (near = false ∧ (l.options.movable = true → here = none) ∧
          c = .number (if l.options.movable then fx.addend else 0) ∨
        near = true ∧ l.options.movable = false ∧ (role = .fromHere ∨ base = 0 ∨ kind = .func) ∧
          c = .number (if role = .fromHere then 0 else -base)))) := by
  unfold Link.claim.pointer at h
  obtain ⟨s, hs, h1⟩ := bind_ok.mp h
  obtain ⟨_, hk, h2⟩ := bind_ok.mp h1
  obtain ⟨x, hx, h3⟩ := bind_ok.mp h2
  clear h h1 h2
  refine ⟨s, must_ok hs, by simpa using require_ok.mp hk, ?_⟩
  have fixed : ∀ n, Link.claim.constant l here fx n = c → c.at?.isSome = true ∧ here.isSome = true ∨
      (l.options.movable = true → here = none) ∧ c = .number n := by
    rintro n rfl
    unfold Link.claim.constant
    cases here with
    | none => exact .inr ⟨fun _ => rfl, rfl⟩
    | some => cases l.options.movable <;> simp [Claim.at?]
  cases x with
  | thing t offset =>
    have rest : ∀ c', (if (!l.options.shared) = true then pure (Claim.thing t (offset+fx.addend-base)) else do
        require (l.threadLocal t || role != .fromThread) (toString s.name ++ toString " is not thread-local")
        require (!l.threadLocal t || role != .fromHere)
          (toString "relative address of the thread-local " ++ toString s.name)
        pure (Claim.thing t (offset+fx.addend-(if l.threadLocal t = true then im.threadBase else base : Nat))) : Result Claim) = .ok c' →
        (l.options.shared = true → (role = .fromThread → l.threadLocal t = true) ∧ (role = .fromHere → l.threadLocal t = false)) ∧
        c' = .thing t (offset+fx.addend-(if l.options.shared = true ∧ l.threadLocal t = true then im.threadBase else base : Nat)) := by
      intro c' h
      cases shared : l.options.shared with
      | false => simp [shared] at h; cases h; simp
      | true =>
        simp only [shared, Bool.not_true, Bool.false_eq_true, ite_false] at h
        obtain ⟨_, a, h⟩ := bind_ok.mp h
        obtain ⟨_, b, h⟩ := bind_ok.mp h
        cases h
        have a := require_ok.mp a
        have b := require_ok.mp b
        simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at a b
        exact ⟨fun _ => ⟨fun x => a.resolve_right (absurd x), fun x => b.resolve_right (absurd x)⟩, by simp⟩
    cases near with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h3
      split at h3
      · obtain ⟨a, there, h3⟩ := bind_ok.mp h3
        cases h3
        exact .inl ⟨rfl, by rw [must_ok there]; rfl⟩
      next x =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at x
        exact .inr (.inl ⟨t, offset, hx, x.2, fun _ => x.1, rest _ h3⟩)
    | true =>
      simp only [ite_true] at h3
      obtain ⟨_, a, h3⟩ := bind_ok.mp h3
      exact .inr (.inl ⟨t, offset, hx, by simpa using (Bool.and_eq_true_iff.mp (require_ok.mp a)).1, nofun, rest _ h3⟩)
  | number a =>
    obtain ⟨_, b, h3⟩ := bind_ok.mp h3
    have b := require_ok.mp b
    rcases fixed _ (Except.ok.inj h3) with x | x
    · exact .inl x
    · exact .inr (.inr (.inl ⟨a, hx, by rintro rfl; simpa using b, x⟩))
  | trap type =>
    obtain ⟨_, b, h3⟩ := bind_ok.mp h3
    exact .inr (.inr (.inr (.inl ⟨type, hx, by simpa using require_ok.mp b, (Except.ok.inj h3).symm⟩)))
  | null =>
    cases near with
    | false =>
      simp only [Bool.not_false, ite_true] at h3
      rcases fixed _ (Except.ok.inj h3) with x | x
      · exact .inl x
      · exact .inr (.inr (.inr (.inr ⟨hx, .inl ⟨rfl, x⟩⟩)))
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h3
      obtain ⟨_, b, h3⟩ := bind_ok.mp h3
      have fixed_ : l.options.movable = false := by simpa using require_ok.mp b
      split at h3
      · next here_ =>
        exact .inr (.inr (.inr (.inr ⟨hx, .inr ⟨rfl, fixed_, .inl here_, by rw [ite_eq_left here_]; exact (Except.ok.inj h3).symm⟩⟩)))
      next else_ =>
      obtain ⟨_, d, h3⟩ := bind_ok.mp h3
      have d := require_ok.mp d
      simp only [decide_eq_true_eq] at d
      exact .inr (.inr (.inr (.inr ⟨hx, .inr ⟨rfl, fixed_, .inr (d.imp (·.1) id), by rw [ite_eq_right else_]; exact (Except.ok.inj h3).symm⟩⟩)))

/-- A name means a thing, nothing, or for data a number. -/
def Usual (kind : SymbolKind) (x : Referent) : Prop :=
  (∀ a, x = .number a → kind = .data) ∧ ∀ type, x ≠ .trap type

private theorem definition_usual {l : Link} {f s x} (h : l.definition f s = .ok x) : Usual s.kind x := by
  unfold Link.definition at h
  split at h
  case h_5 kind _ => exact ⟨fun _ _ => kind, by cases h; nofun⟩
  case h_7 => cases h
  case h_6 => obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h; exact ⟨nofun, nofun⟩
  all_goals cases h; exact ⟨nofun, nofun⟩

private theorem undefined_usual {l : Link} {f i s name x} (h : l.undefined f i s name = .ok x) : Usual s.kind x := by
  have load : ∀ {y : Referent}, (do
      if s.kind = .func then
        return .thing (.outside "env" name (.func (← must (l.missingType f i name) (toString "unsupported type of " ++ toString s.name)))) 0
      return .thing (l.options.loaderAddress s.kind name) 0 : Result Referent) = .ok y → Usual s.kind y := by
    intro y h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h; exact ⟨nofun, nofun⟩
    · cases h; exact ⟨nofun, nofun⟩
  unfold Link.undefined at h
  simp only [] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h; exact ⟨nofun, nofun⟩
  split at h
  · cases h; exact ⟨nofun, nofun⟩
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h; exact load h
  split at h
  · split at h
    · exact load h
    · cases h; exact ⟨nofun, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.mp h
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      cases h; exact ⟨nofun, nofun⟩
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok.mp h
        obtain ⟨_, _, h⟩ := bind_ok.mp h
        cases h; exact ⟨nofun, nofun⟩
      · split at h
        · exact load (by simpa using h)
        · obtain ⟨_, _, h⟩ := bind_ok.mp h
          cases h; exact ⟨nofun, nofun⟩

theorem referent_usual {l : Link} {f i s x} (hs : l.symbol? (f, i) = some s) (h : l.referent f i = .ok x) : Usual s.kind x := by
  unfold Link.referent at h
  obtain ⟨o, ho, h⟩ := bind_ok.mp h
  obtain ⟨s', hs', h⟩ := bind_ok.mp h
  have ho := must_ok ho
  have hs' := must_ok hs'
  have same : s' = s := by simp [Link.symbol?, ho, hs'] at hs; exact hs
  subst same
  simp only [] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h; exact definition_usual h
  split at h
  · obtain ⟨d, _, h⟩ := bind_ok.mp h
    obtain ⟨_, k, h⟩ := bind_ok.mp h
    have k : d.kind = s'.kind := by simpa using require_ok.mp k
    exact k ▸ definition_usual h
  · exact undefined_usual h

private theorem loader_is (o : Options) (kind : SymbolKind) (name : String) : (o.loaderAddress kind name).isLoaderAddress = true := by
  unfold Options.loaderAddress Thing.isLoaderAddress
  by_cases k : kind = .func <;> simp [k]

/-- A function's address is that of its table entry, unless a loader supplies it. -/
theorem Link.func_address {l : Link} {f i near x s} (hs : l.symbol? (f, i) = some s) (kind : s.kind = .func)
    (h : l.address f i near = .ok x) :
    (∀ a, x ≠ .number a) ∧ ∀ t offset, x = .thing t offset → t.isLoaderAddress = true ∨ ∃ u, t = .slot u := by
  unfold Link.address at h
  obtain ⟨s', hs', h⟩ := bind_ok.mp h
  cases hs.symm.trans (must_ok hs')
  simp only [kind, ite_true] at h
  split at h
  · cases h; exact ⟨nofun, fun _ _ e => by cases e; exact .inl (loader_is ..)⟩
  obtain ⟨y, hy, h⟩ := bind_ok.mp h
  have usual := referent_usual hs hy
  split at h
  · cases h
    refine ⟨nofun, fun _ _ e => ?_⟩
    cases e
    split
    · exact .inl (loader_is ..)
    · exact .inr ⟨_, rfl⟩
  · obtain ⟨z, hz, h⟩ := bind_ok.mp h
    split at h
    · cases h
      constructor
      · intro a; split <;> nofun
      · intro t offset e; split at e <;> cases e; exact .inr ⟨_, rfl⟩
    · cases h; exact ⟨nofun, fun _ _ e => by cases e; exact .inr ⟨_, rfl⟩⟩
  next no _ =>
    cases h
    exact ⟨fun a e => by simpa [kind] using usual.1 a e, fun t offset e => (by rename_i no; exact (no t offset e).elim)⟩

private theorem data_address {l : Link} {f i near s type} (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data)
    (h : l.address f i near = .ok (.trap type)) : False := by
  unfold Link.address at h
  obtain ⟨s', hs', h⟩ := bind_ok.mp h
  cases hs.symm.trans (must_ok hs')
  simp only [kind, reduceCtorEq, ite_false] at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  exact (referent_usual hs h).2 _ rfl

variable {r : Records} {l : Link} {out : Module} {im : Image} {fields : Nat → Fixup → Prop}

/-- What the relocator stores is for others to prove. -/
private theorem stored_holds (h : r.Fits l out im fields) {f fx data here c format role} {v : Int} (place : FieldIn l im f fx data here)
    (known : field? fx.kind = some (format, role)) (claim : l.claim im f here fx = .ok c) (at_ : c.at?.isSome = true)
    (inData : here.isSome = true) : c.Holds out im format.bits (v % 2^format.bits).toNat := by
  rcases place with ⟨_, rfl⟩ | ⟨s, n, info, bytes, fixups, rfl, rfl, placed, seg, mem⟩
  · cases inData
  · exact h.stores f s n info bytes fixups fx c placed seg mem claim at_ _ _ (by simp [known])

/-- Fields for table entries. -/
private theorem slot_holds (h : r.Fits l out im fields) {f i fx data here c format role} {v : Int} (relative : Bool) (names : Records.Names fields f i)
    (uses : Records.Addressed fields f i relative)
    (place : FieldIn l im f fx data here) (known : field? fx.kind = some (format, role)) (claim : l.claim im f here fx = .ok c)
    (is : Link.claim.pointer l im f here fx role i .func (if relative then im.tableBase else 0) relative = .ok c) (other : role ≠ .fromHere)
    (plain : fx.addend = 0) (found : ∀ t, c.thing? = some t → (im.at t).isSome = true)
    (run : r.slotField (r.at_ f i) relative (format.encoding = .fixed) data = some v) :
    c.Holds out im format.bits (v % 2^format.bits).toNat := by
  obtain ⟨s, hs, kind, cases_⟩ := pointer_cases is
  rcases cases_ with ⟨x, y⟩ | rest
  · exact stored_holds h place known claim x y
  have big : (2 : Int)^32 ≤ 2^format.bits := by rcases bits_of known with x | x <;> simp [x]
  have entry : ∀ n, (r.fromSlot relative n : Int) = n - (if relative then im.tableBase else 0 : Nat) := by
    intro n; cases relative <;> simp [Records.fromSlot, h.tableBase]
  unfold Records.slotField at run
  split at run
  · cases run
  next here_ =>
  -- A loader never stores an address in a program with a fixed one, unless it supplies that.
  have fixed : relative = true ∨ l.options.movable = false ∨ l.address f i relative = .ok .null := by
    cases relative with
    | true => exact .inl rfl
    | false =>
      rcases rest with ⟨t, offset, _, _, m, _⟩ | ⟨a, ha, _⟩ | ⟨_, _, m, _⟩ | ⟨a, _⟩
      · exact .inr (.inl (m rfl))
      · exact absurd rfl ((Link.func_address hs kind ha).1 a)
      · exact .inr (.inl m)
      · exact .inr (.inr a)
  have unloaded : r.loaded (r.at_ f i) (if relative then .slotFromBase else .slot) (format.encoding = .fixed) data.isSome = true →
      l.address f i relative = .ok .null := by
    intro loaded
    cases relative with
    | true => simp [Records.loaded] at loaded
    | false =>
      rcases fixed with x | m | x
      · cases x
      · have dynamic : r.dynamic (r.at_ f i) = true := by
          have : r.pic = false := h.movable.trans m
          simpa [Records.loaded, this] using (Bool.and_eq_true_iff.mp loaded).2
        rcases rest with ⟨t, offset, ha, no, _⟩ | ⟨a, ha, _⟩ | ⟨_, ha, _⟩ | ⟨a, _⟩
        · rw [h.own f i false _ names ha m nofun (fun _ _ e => by cases e; exact no)] at dynamic; cases dynamic
        · exact absurd rfl ((Link.func_address hs kind ha).1 a)
        · rw [h.own f i false _ names ha m nofun nofun] at dynamic; cases dynamic
        · exact a
      · exact x
  have near_ : relative = true → r.loaded (r.at_ f i) (if relative then .slotFromBase else .slot) (format.encoding = .fixed) data.isSome = false := by
    rintro rfl; simp [Records.loaded]
  generalize r.loaded (r.at_ f i) _ _ _ = loaded at run unloaded near_
  rcases rest with ⟨t, offset, ha, no, _, -, rfl⟩ | ⟨a, ha, _⟩ | ⟨type, ha, _, rfl⟩ | ⟨ha, null⟩
  · obtain ⟨u, rfl⟩ := ((Link.func_address hs kind ha).2 _ _ rfl).resolve_left (by simp [no])
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (found _ rfl)
    split at run
    next loaded => cases ha.symm.trans (unloaded loaded)
    split at run
    next none_ =>
      split at run
      next x =>
        simp only [Bool.and_eq_true] at x
        have pic : r.pic = false := by
          rcases fixed with m | m | m
          · simp [m] at x
          · exact h.movable.trans m
          · cases ha.symm.trans m
        rw [h.numbered f i relative _ s uses hs kind ha nofun pic none_] at x
        cases x.2
      · cases run
    next n hn =>
      obtain ⟨rfl, stub, at_⟩ := h.slots f i relative u offset n uses ha hn
      simp only [stub, Bool.false_eq_true, ite_false] at run
      split at run
      · cases run
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp run
      cases hm.symm.trans (at_ e he)
      refine thing_holds _ hm ?_
      rw [entry, plain]
      simp [Link.threadLocal]
      omega
  · exact absurd rfl ((Link.func_address hs kind ha).1 a)
  · split at run
    next loaded => cases ha.symm.trans (unloaded loaded)
    split at run
    next none_ =>
      split at run
      next x =>
        simp only [Bool.and_eq_true] at x
        have pic : r.pic = false := by
          rcases fixed with m | m | m
          · simp [m] at x
          · exact h.movable.trans m
          · cases ha.symm.trans m
        rw [h.numbered f i relative _ s uses hs kind ha nofun pic none_] at x
        cases x.2
      · cases run
    next n hn =>
      have trap := h.trapSlots f i relative type n uses ha hn
      split at run
      · cases run
      split at run
      next stub =>
        rw [ite_eq_left stub, hs] at trap
        cases run
        exact .inl ⟨by simpa using trap, by rw [low, entry]; simp⟩
      next stub =>
        rw [ite_eq_right stub] at trap
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp run
        obtain ⟨pos, above, small, j, hj, traps⟩ := trap e he
        have small : (e : Int) < 2^format.bits := by omega
        have value : ((r.fromSlot relative e % 2^format.bits).toNat : Nat)+(if relative then im.tableBase else 0) = e := by
          rw [h.tableBase] at above
          have := low (r.fromSlot relative e) format.bits
          rw [entry] at this ⊢
          have above_ : (if relative = true then im.tableBase else 0) ≤ e := by split <;> omega
          clear this
          generalize (if relative = true then im.tableBase else 0) = b at above_ ⊢
          have : (0 : Int) ≤ (e : Int)-b ∧ (e : Int)-b < 2^format.bits := by omega
          rw [Int.emod_eq_of_lt this.1 this.2]
          generalize (2 : Int)^format.bits = q at this
          omega
        refine .inr ⟨j, ?_, ?_, traps⟩ <;> rw [value]
        · exact pos
        · exact hj
  · have zero : v = -(if relative then im.tableBase else 0 : Nat) := by
      split at run
      next here_ => cases relative with
        | false => cases run; rfl
        | true => cases (near_ rfl).symm.trans here_
      split at run
      · split at run
        next x => cases relative with
          | false => cases run; rfl
          | true => simp at x
        · cases run
      next n hn =>
        split at run
        · cases run
        split at run
        · cases run; rw [entry]; simp
        next stub =>
          rw [h.noSlot f i relative n s uses hs kind ha hn (by simpa using stub)] at run
          cases run
    rcases null with ⟨rfl, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
    · show ((_ : Nat) : Int) = _
      rw [low, zero, plain]; simp
    · rw [ite_eq_right other]
      show ((_ : Nat) : Int) = _
      rw [low, zero]

/-- Fields for addresses. -/
private theorem address_holds (h : r.Fits l out im fields) {f i fx data here c format role} {v : Int} {base : Nat} {near : Bool}
    (mine : fields f fx) (target : fx.target = .symbol i) (place : FieldIn l im f fx data here) (known : field? fx.kind = some (format, role)) (claim : l.claim im f here fx = .ok c)
    (is : Link.claim.pointer l im f here fx role i .data base near = .ok c)
    (far : near = false ↔ role = .address) (which : role ≠ .slot)
    (from_ : match role with
      | .fromThread => base = im.threadBase
      | .fromHere => ∃ a, here = some a ∧ base = a+fx.offset
      | _ => base = 0)
    (found : ∀ t, c.thing? = some t → (im.at t).isSome = true)
    (run : r.addressField (r.object f) (r.at_ f i) format role data fx.offset fx.addend = some v) :
    c.Fills out im format role (v % 2^format.bits).toNat := by
  have names : Records.Names fields f i := ⟨fx, mine, target⟩
  obtain ⟨s, hs, kind, cases_⟩ := pointer_cases is
  rcases cases_ with ⟨x, y⟩ | rest
  · refine ⟨stored_holds h place known claim x y, fun _ _ => ?_⟩
    cases c <;> first | trivial | cases x
  unfold Records.addressField at run
  simp only [] at run
  split at run
  · cases run
  next inData =>
  split at run
  · cases run
  next defined =>
  have base_ : ∀ {own b}, r.base role (r.object f) data fx.offset own = some b →
      (l.options.shared = true → role = .fromHere → own = false) →
      b = (if l.options.shared = true ∧ own = true then im.threadBase else base : Nat) := by
    intro own b hb here_
    unfold Records.base at hb
    split at hb
    · cases hb
      simp only [] at from_
      rw [h.tlsBase, from_]; split <;> rfl
    · obtain ⟨a, rfl, rfl⟩ := from_
      rcases place with ⟨_, x⟩ | ⟨s, n, info, bytes, fixups, rfl, e, placed, _⟩
      · cases x
      · cases e
        simp only [bind, Option.bind, h.places f s _ placed, Option.some.injEq] at hb
        subst hb
        rw [h.shared]
        cases shared : l.options.shared with
        | false => simp
        | true => simp [here_ shared rfl]
    next a b_ =>
      have zero : base = 0 := by
        cases role <;> first | exact from_ | exact absurd rfl a | exact absurd rfl b_
      cases hb
      rw [zero, h.shared, h.tlsBase]
      cases l.options.shared <;> cases own <;> simp
  have still : ∀ x, l.address f i near = .ok x → x ≠ .null → (near = false → l.options.movable = false ∨ here = none) →
      (∀ t offset, x = .thing t offset → t.isLoaderAddress = false) →
      r.loaded (r.at_ f i) role (format.encoding = .fixed) data.isSome = false := by
    intro x hx some_ m no
    cases loaded : r.loaded (r.at_ f i) role (format.encoding = .fixed) data.isSome with
    | false => rfl
    | true =>
      cases near with
      | true =>
        have : role ≠ .address := fun x => by cases far.mpr x
        simp [Records.loaded, this, which] at loaded
      | false =>
        rcases m rfl with m | rfl
        case inr =>
          rcases place with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, x, _⟩
          · simp [Records.loaded] at loaded
          · cases x
        have : r.pic = false := h.movable.trans m
        have dynamic : r.dynamic (r.at_ f i) = true := by
          simpa [Records.loaded, this] using (Bool.and_eq_true_iff.mp loaded).2
        rw [h.own f i false _ names hx m some_ no] at dynamic
        cases dynamic
  have number : ∀ {n a own}, (r.value (r.at_ f i)).bind (fun n =>
        if r.dynamic (r.at_ f i) = true ∧ ¬((format.encoding = .fixed ∧ role = .address) ∧ r.pic = true ∧ (r.symbol (r.at_ f i)).undefined = false) ∧
            ¬(role ≠ .address ∧ (r.symbol (r.at_ f i)).undefined = false) then none
        else if (r.symbol (r.at_ f i)).missing then some (n : Int)
        else if role ≠ .address ∧ r.pic = true ∧ (r.symbol (r.at_ f i)).absolute = true then none
        else if role = .fromThread ∧ r.threads = true ∧ (r.symbol (r.at_ f i)).placed = true ∧ (r.symbol (r.at_ f i)).threadLocal = false then none
        else (r.base role (r.object f) data fx.offset (r.symbol (r.at_ f i)).threadLocal).bind fun base =>
          if r.inRange format role (n+fx.addend-base) then some (n+fx.addend-base) else none) = some v →
      r.value (r.at_ f i) = some n → n = a → (r.symbol (r.at_ f i)).threadLocal = own → (r.symbol (r.at_ f i)).missing = false →
      (l.options.shared = true → role = .fromHere → own = false) →
      v = a+fx.addend-(if l.options.shared = true ∧ own = true then im.threadBase else base : Nat) ∧ r.inRange format role v = true := by
    intro n a own run hn same own_ there here_
    subst same own_
    simp only [hn, Option.bind_some, there, Bool.false_eq_true, ite_false] at run
    iterate 3
      split at run
      · cases run
    obtain ⟨b, hb, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · next inside => cases run; exact ⟨by rw [base_ hb here_], inside⟩
    · cases run
  have exact_ : format.encoding = .uleb → r.inRange format role v = true → (((v % 2^format.bits).toNat : Nat) : Int) = v := by
    intro unsigned inside
    have : 0 ≤ v ∧ v < 2^format.bits ∧ v ≤ r.limit := by simpa [Records.inRange, unsigned] using inside
    rw [low, Int.emod_eq_of_lt this.1 this.2.1]
  rcases rest with ⟨t, offset, ha, no, m, own, rfl⟩ | ⟨a, ha, _, m, rfl⟩ | ⟨_, ha, _⟩ | ⟨ha, null⟩
  · rw [still _ ha nofun (fun x => .inl (m x)) (fun _ _ e => by cases e; exact no)] at run
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨n, hn, _⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨at_, thread, there⟩ := h.addresses f i near t offset n s names hs kind ha no hn
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (found _ rfl)
    have value := number run hn (at_ p hp) thread there (fun x => (own x).2)
    have same : v = p+(offset+fx.addend-(if l.options.shared = true ∧ l.threadLocal t = true then im.threadBase else base : Nat)) := by
      rw [value.1]; omega
    exact ⟨thing_holds _ hp same, fun unsigned _ => ⟨p, hp, by rw [exact_ unsigned value.2]; exact same⟩⟩
  · have movable : l.options.movable = false ∨ here = none := by
      cases x : l.options.movable with
      | false => exact .inl rfl
      | true => exact .inr (m x)
    rw [still _ ha nofun (fun _ => movable) nofun] at run
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨n, hn, _⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨same, thread, there, _⟩ := h.numbers f i near a n names ha hn
    have value := number run hn same thread there (fun _ _ => rfl)
    have same : v = a+fx.addend-base := by rw [value.1]; simp
    refine ⟨?_, fun unsigned _ => ?_⟩
    · show ((_ : Nat) : Int) = _
      rw [low, same]
    · show ((_ : Nat) : Int) = _
      rw [exact_ unsigned value.2, same]
  · exact (data_address hs kind ha).elim
  · have zero : v = 0 ∧ (l.options.movable = true → here ≠ none) := by
      split at run
      next loaded =>
        cases run
        refine ⟨rfl, fun _ x => ?_⟩
        subst x
        rcases place with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, x, _⟩
        · simp [Records.loaded] at loaded
        · cases x
      rename_i still_
      obtain ⟨n, hn, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨rfl, missing, gone, whole⟩ := h.absent f i near n s fx format role mine target known hs kind ha hn
      have pic : r.pic = false := by
        cases pic : r.pic with
        | false => rfl
        | true =>
          obtain ⟨rfl, fixed⟩ := whole pic
          cases data with
          | none => exact absurd ⟨⟨fixed, rfl⟩, pic, rfl⟩ inData
          | some d => simp [Records.loaded, fixed, pic, gone] at still_
      refine ⟨?_, fun m => by rw [← h.movable, pic] at m; cases m⟩
      simp only [missing, ite_true] at run
      split at run
      · cases run
      · cases run; rfl
    obtain ⟨zero, there⟩ := zero
    rcases null with ⟨rfl, m, rfl⟩ | ⟨rfl, _, b, rfl⟩
    · have : l.options.movable = false := by
        cases x : l.options.movable with
        | false => rfl
        | true => exact absurd (m x) (there x)
      refine ⟨?_, fun _ _ => ?_⟩
      · show ((_ : Nat) : Int) = _
        rw [low, zero, this]; rfl
      · show ((_ : Nat) : Int) = _
        rw [low, zero, this]; simp
    · have : (if role = .fromHere then 0 else -(base : Int)) = 0 := by
        split
        · rfl
        · next other => rw [(b.resolve_left other).resolve_right nofun]; rfl
      rw [this]
      refine ⟨?_, fun _ _ => ?_⟩
      · show ((_ : Nat) : Int) = _
        rw [low, zero]
      · show ((_ : Nat) : Int) = _
        rw [low, zero]; simp

/-- The relocation record has an addend only for addresses. -/
def Plain (fx : Fixup) : Prop := ∀ format role, field? fx.kind = some (format, role) → role = .slot ∨ role = .slotFromBase → fx.addend = 0

/-- **Fields.** The number that Bald fills in is the one that the claim asks for. -/
theorem Records.Fits.field_holds (h : r.Fits l out im fields) {f fx data here c format role} {v : Int}
    (place : FieldIn l im f fx data here) (known : field? fx.kind = some (format, role)) (mine : fields f fx)
    (claim : l.claim im f here fx = .ok c) (plain : Plain fx) (found : ∀ t, c.thing? = some t → (im.at t).isSome = true)
    (run : r.field (r.object f) data fx = some v) : c.Fills out im format role (v % 2^format.bits).toNat := by
  have whole := claim
  have index : role ∈ [.func, .global, .table, .tag, .type] → format.bits = 32 := index_bits known
  have nat : ∀ {o : Option Nat}, o.map Int.ofNat = some v → ∃ n : Nat, o = some n ∧ v = n := by
    intro o e
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨n, hn, rfl⟩
  unfold Records.field at run
  rw [known] at run
  simp only [Option.bind_some] at run
  unfold Link.claim at claim
  obtain ⟨p, hp, claim⟩ := bind_ok.mp claim
  cases known.symm.trans (must_ok hp)
  simp only [] at claim
  cases target : fx.target with
  | type n =>
    simp only [target] at run claim
    split at run
    next is =>
      subst is
      obtain ⟨o, ho, claim⟩ := bind_ok.mp claim
      obtain ⟨t, ht, claim⟩ := bind_ok.mp claim
      cases claim
      obtain ⟨m, hm, rfl⟩ := nat run
      obtain ⟨small, same⟩ := h.types f fx n m o mine target hm (must_ok ho) (by simp [must_ok ht])
      exact ⟨by rw [index (by simp), nat_low small]; exact same.trans (must_ok ht), fun _ is => nomatch is⟩
    · cases run
  | symbol i =>
    simp only [target] at run claim
    cases role with
    | type => cases run
    | func =>
      obtain ⟨x, hx, claim⟩ := bind_ok.mp claim
      have both : ∃ n : Nat, v = n ∧ n < 2^32 ∧ Records.Reaches out im n x := by
        obtain ⟨n, hn, e⟩ := nat run
        exact ⟨n, e, h.calls f i x n ⟨fx, _, mine, target, known⟩ hx hn⟩
      obtain ⟨n, rfl, small, means⟩ := both
      split at claim
      · cases claim
        exact ⟨thing_holds _ means (by simp), fun _ is => nomatch is⟩
      · cases claim
        exact ⟨by rw [index (by simp), nat_low small]; exact means, fun _ is => nomatch is⟩
      · cases claim
    | global =>
      obtain ⟨n, hn, rfl⟩ := nat run
      have same : l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c := by
        unfold Link.claim
        simp only [field?, must, bind, Except.bind]
        exact claim
      obtain ⟨small, holds⟩ := h.globals f i c n ⟨fx, _, mine, target, known⟩ hn same
      exact ⟨by rw [index (by simp), nat_low small]; exact holds, fun _ is => nomatch is⟩
    | table =>
      obtain ⟨n, hn, rfl⟩ := nat run
      unfold Link.claim.named at claim
      obtain ⟨s, hs, claim⟩ := bind_ok.mp claim
      obtain ⟨_, kind, claim⟩ := bind_ok.mp claim
      obtain ⟨x, hx, claim⟩ := bind_ok.mp claim
      split at claim
      · cases claim
        exact ⟨thing_holds _ (h.tables f i _ _ s n ⟨fx, _, mine, target, known⟩ (must_ok hs) (by simpa using require_ok.mp kind) hx hn) (by simp), fun _ is => nomatch is⟩
      · cases claim
    | tag =>
      obtain ⟨t, ht, claim⟩ := bind_ok.mp claim
      cases claim
      simp only [] at run
      split at run
      · cases run
      next dynamic =>
        obtain ⟨n, hn, rfl⟩ := nat run
        exact ⟨thing_holds _ (h.tags f i t n ⟨fx, _, mine, target, known⟩ ht (by simpa using dynamic) hn) (by simp), fun _ is => nomatch is⟩
    | slot => exact ⟨slot_holds h false ⟨fx, mine, target⟩ ⟨fx, _, mine, target, known⟩ place known whole claim nofun (plain _ _ known (.inl rfl)) found run, fun _ is => nomatch is⟩
    | slotFromBase => exact ⟨slot_holds h true ⟨fx, mine, target⟩ ⟨fx, _, mine, target, known⟩ place known whole claim nofun (plain _ _ known (.inr rfl)) found run, fun _ is => nomatch is⟩
    | address => exact address_holds h mine target place known whole claim (by simp) nofun rfl found run
    | fromBase => exact address_holds h mine target place known whole claim (by simp) nofun rfl found run
    | fromThread => exact address_holds h mine target place known whole claim (by simp) nofun rfl found run
    | fromHere =>
      obtain ⟨a, ha, claim⟩ := bind_ok.mp claim
      exact address_holds h mine target place known whole claim (by simp) nofun ⟨a, must_ok ha, rfl⟩ found run

/-- **Contents.** A body or segment is what the claim asks for if an engine reads the numbers that Bald found in its fields, and all else is
as in the input. -/
theorem Records.Fits.contents_of (h : r.Fits l out im fields) {code : Bool} {f here : Nat} {data : Option Nat} {input output : Bytes}
    {filled : List (Fixup × Int)} (same : Same code 0 input (filled.map (·.1)) output (filled.map fun x => (x.1, stored x.1 x.2)))
    (place : ∀ x ∈ filled, FieldIn l im f x.1 data (if code then none else some here))
    (claims : ∀ x ∈ filled, ∃ c, l.claim im f (if code then none else some here) x.1 = .ok c ∧
      ∀ t, c.thing? = some t → (im.at t).isSome = true)
    (plain : ∀ x ∈ filled, Plain x.1) (mine : ∀ x ∈ filled, fields f x.1) (run : ∀ x ∈ filled, r.field (r.object f) data x.1 = some x.2) :
    l.Contents out im code f here input (filled.map (·.1)) output := by
  refine ⟨_, same, fun p mem => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  obtain ⟨c, claim, found⟩ := claims x hx
  have value := run x hx
  unfold Records.field at value
  obtain ⟨⟨format, role⟩, known, _⟩ := Option.bind_eq_some_iff.mp value
  refine ⟨c, format, role, known, claim, ?_⟩
  have := h.field_holds (place x hx) known (mine x hx) claim (plain x hx) found (run x hx)
  simpa [stored, known] using this

/-- That is so once Bald has written the number of each field over it. -/
theorem Records.Fits.contents (h : r.Fits l out im fields) {code : Bool} {f here : Nat} {data : Option Nat} {input : Bytes}
    {filled : List (Fixup × Int)} (whole : Whole input 0 (filled.map (·.1)))
    (place : ∀ x ∈ filled, FieldIn l im f x.1 data (if code then none else some here))
    (claims : ∀ x ∈ filled, ∃ c, l.claim im f (if code then none else some here) x.1 = .ok c ∧
      ∀ t, c.thing? = some t → (im.at t).isSome = true)
    (plain : ∀ x ∈ filled, Plain x.1) (mine : ∀ x ∈ filled, fields f x.1) (run : ∀ x ∈ filled, r.field (r.object f) data x.1 = some x.2) :
    l.Contents out im code f here input (filled.map (·.1)) (putAll input filled) :=
  h.contents_of (by simpa using (put_same code whole (Nat.zero_le _)).2.2) place claims plain mine run

#print axioms Records.Fits.contents

end WasmLink.Meaning
