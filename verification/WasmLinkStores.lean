import WasmLinkRecordsProofs
import WasmLinkPrepareLoad

/-! The addresses that code of the linker's own stores into data. `Records.target` is what Bald makes of its tables for a symbol
(verification/aeneas/WasmPatchStores.lean), and `target_claimed` says that the claim asks for that. -/
namespace WasmLink.Meaning
open CoreLink

/-- What such code needs besides `Records`. -/
structure Loader where
  /-- The imported global that holds a symbol's address. -/
  given : Row → Option Nat
  /-- The globals with the start of the module's data and of its table entries. -/
  memory : Nat
  table : Nat
  /-- Whether a data symbol moves with the module. -/
  moves : Row → Bool
  wide : Bool

/-- An address in the bits that the module has for one. -/
def Records.low (r : Records) (v : Int) : Nat := (v % (r.limit+1)).toNat

/-- The address of the symbol in row `t`, plus an addend. -/
def Records.target (r : Records) (d : Loader) (t : Row) (addend : Int) : Option Computed :=
  match d.given t with
  | some g => some (.given g (r.low addend))
  | none =>
    if (r.symbol t).func then
      match r.value t with
      | none => some (.absolute (r.low addend))
      | some n => if r.stub n then some (.absolute (r.low addend)) else (r.slot t n).map fun s : Nat => .plus d.table (r.low (s+addend))
    else (r.value t).map fun n : Nat => if d.moves t then .plus d.memory (r.low (n+addend)) else .absolute (r.low (n+addend))

/-- Whether a field for a whole address is not up to the patcher alone. -/
def Records.late (r : Records) (d : Loader) (t : Row) (kind : Nat) : Bool := [2, 5, 16, 19].contains kind && (r.pic || (d.given t).isSome)

/-- What the tables say about addresses. All of it is in `Records.Fits`. -/
structure Records.Leads (r : Records) (l : Link) (im : Image) (fields : Nat → Fixup → Prop) : Prop where
  movable : r.pic = l.options.movable
  slots : ∀ f i near t offset n, Records.Addressed fields f i near → l.address f i near = .ok (.thing (.slot t) offset) →
    r.value (r.at_ f i) = some n →
    offset = 0 ∧ r.stub n = false ∧ ∀ s, r.slot (r.at_ f i) n = some s → im.at (.slot t) = some s
  addresses : ∀ f i near t offset n s, Records.Names fields f i → l.symbol? (f, i) = some s → s.kind = .data →
    l.address f i near = .ok (.thing t offset) → t.isLoaderAddress = false → r.value (r.at_ f i) = some n → ∀ m, im.at t = some m → n = m+offset
  numbers : ∀ f i near a n, Records.Names fields f i → l.address f i near = .ok (.number a) → r.value (r.at_ f i) = some n → n = a
  absent : ∀ f i near n s fx, fields f fx → fx.target = .symbol i → (field? fx.kind).isSome = true → l.symbol? (f, i) = some s → s.kind = .data →
    l.address f i near = .ok .null → r.value (r.at_ f i) = some n → n = 0

theorem Records.Fits.leads {r : Records} {l : Link} {out : Module} {im : Image} {fields : Nat → Fixup → Prop} (h : r.Fits l out im fields) : r.Leads l im fields where
  movable := h.movable
  slots := h.slots
  addresses f i near t offset n s names hs kind a no v := (h.addresses f i near t offset n s names hs kind a no v).1
  numbers f i near a n names address v := (h.numbers f i near a n names address v).1
  absent f i near n s fx mine target known hs kind a v := by
    obtain ⟨⟨format, role⟩, is⟩ := Option.isSome_iff_exists.mp known
    exact (h.absent f i near n s fx format role mine target is hs kind a v).1

/-- What the tables have to mean. `fields` are those of kept data. -/
structure Loader.Fits (d : Loader) (r : Records) (l : Link) (out : Module) (im : Image) (look : Nat → Option Address) (fields : Nat → Fixup → Prop) : Prop where
  wide : d.wide = wideMemory out
  limit : r.limit+1 = 2^addressBits out
  movable : isMovable out = l.options.movable
  /-- A loader supplies an address exactly if there is a global for it. -/
  given : ∀ f i t offset, Records.Names fields f i → l.address f i = .ok (.thing t offset) →
    if (l.vacated im t).isLoaderAddress then offset = 0 ∧ ∃ g, d.given (r.at_ f i) = some g ∧ im.at (l.vacated im t) = some g ∧ look g = some ⟨.given g, 0⟩
    else d.given (r.at_ f i) = none ∧ l.vacated im t = t
  own : ∀ f i x, Records.Names fields f i → l.address f i = .ok x → (∀ t offset, x ≠ .thing t offset) → d.given (r.at_ f i) = none
  memory : r.pic = true → look d.memory = some ⟨.memory, 0⟩
  table : r.pic = true → look d.table = some ⟨.table, 0⟩
  /-- What has a place in the module moves with it. -/
  moves : ∀ f i s, Records.Names fields f i → l.symbol? (f, i) = some s → s.kind = .data →
    (∀ t offset, l.address f i = .ok (.thing t offset) → d.given (r.at_ f i) = none → d.moves (r.at_ f i) = true) ∧
    (∀ a, l.address f i = .ok (.number a) → d.moves (r.at_ f i) = false) ∧ (l.address f i = .ok .null → d.moves (r.at_ f i) = false)
  func : ∀ f i s, Records.Names fields f i → l.symbol? (f, i) = some s → d.given (r.at_ f i) = none → ((r.symbol (r.at_ f i)).func = true ↔ s.kind = .func)
  /-- A function with an address has a number. One without has none, or that of a function that traps. -/
  value : ∀ f i s, Records.Names fields f i → l.symbol? (f, i) = some s → s.kind = .func → d.given (r.at_ f i) = none →
    (∀ t offset, l.address f i = .ok (.thing t offset) → (r.value (r.at_ f i)).isSome = true) ∧
    (l.address f i = .ok .null → ∀ n, r.value (r.at_ f i) = some n → r.stub n = true)
  data : ∀ f i s, Records.Names fields f i → l.symbol? (f, i) = some s → s.kind = .data → ∀ t offset, l.address f i = .ok (.thing t offset) →
    ∀ n, r.value (r.at_ f i) = some n → (im.at t).isSome = true

/-- The address that a claim wants stored. -/
def Claim.address? (out : Module) (im : Image) : Claim → Option Address
  | .stored _ t offset => (im.at t).map fun n => addressOf out t n offset
  | .storable _ n => some (.from (addressBits out) .fixed n)
  | _ => none

theorem Records.low_from {r : Records} {bits : Nat} (limit : r.limit+1 = 2^bits) (b : Base) (v : Int) : (⟨b, r.low v⟩ : Address) = .from bits b v := by
  unfold Records.low Address.from
  rw [show ((r.limit : Int)+1) = 2^bits by exact_mod_cast limit]

theorem Records.low_small {r : Records} {bits : Nat} (limit : r.limit+1 = 2^bits) (v : Int) : r.low v < 2^bits := by
  unfold Records.low
  rw [show ((r.limit : Int)+1) = 2^bits by exact_mod_cast limit]
  have pos : (0 : Int) < 2^bits := by exact_mod_cast Nat.two_pow_pos bits
  have up := Int.emod_lt_of_pos v pos
  have down := Int.emod_nonneg v (Int.ne_of_gt pos)
  exact (Int.toNat_lt down).mpr (by exact_mod_cast up)

variable {r : Records} {d : Loader} {l : Link} {out : Module} {im : Image} {look : Nat → Option Address} {fields : Nat → Fixup → Prop}

private theorem definition_slot {f s u offset} (h : l.definition f s = .ok (.thing (.slot u) offset)) : False := by
  unfold Link.definition at h
  split at h
  case h_6 => obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h
  all_goals cases h

private theorem undefined_slot {f i s name u offset} (h : l.undefined f i s name = .ok (.thing (.slot u) offset)) : False := by
  unfold Link.undefined at h
  dsimp only at h
  repeat' first
    | (cases h; done)
    | obtain ⟨_, _, h⟩ := bind_ok.mp h
    | split at h

/-- The address of data isn't that of a function. -/
theorem Link.data_slot {f i near s u offset} (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data) (h : l.address f i near = .ok (.thing (.slot u) offset)) : False := by
  unfold Link.address at h
  obtain ⟨s', hs', h⟩ := bind_ok.mp h
  cases hs.symm.trans (must_ok hs')
  simp only [kind, reduceCtorEq, ite_false] at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  unfold Link.referent at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact definition_slot h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact definition_slot h
  · exact undefined_slot h

/-- When the claim leaves a field to such code. -/
private theorem pointer_late {f here : Nat} {fx : Fixup} {role i kind c p} (h : Link.claim.pointer l im f (some here) fx role i kind 0 false = .ok c) (at_ : c.at? = some p) :
    p = here+fx.offset ∧ ∃ s, l.symbol? (f, i) = some s ∧ s.kind = kind ∧ (
      (∃ t offset, l.address f i = .ok (.thing t offset) ∧ (l.options.movable = true ∨ t.isLoaderAddress = true) ∧ c = .stored p (l.vacated im t) (offset+fx.addend)) ∨
      (∃ a, l.address f i = .ok (.number a) ∧ l.options.movable = true ∧ c = .storable p (a+fx.addend)) ∨
      (l.address f i = .ok .null ∧ l.options.movable = true ∧ c = .storable p fx.addend)) := by
  unfold Link.claim.pointer at h
  obtain ⟨s, hs, h1⟩ := bind_ok.mp h
  obtain ⟨_, hk, h2⟩ := bind_ok.mp h1
  obtain ⟨x, hx, h3⟩ := bind_ok.mp h2
  clear h h1 h2
  suffices p = here+fx.offset ∧ _ from ⟨this.1, s, must_ok hs, by simpa using require_ok.mp hk, this.2⟩
  have fixed : ∀ n, Link.claim.constant l (some here) fx n = c → l.options.movable = true ∧ p = here+fx.offset ∧ c = .storable p n := by
    rintro n rfl
    unfold Link.claim.constant at at_ ⊢
    cases m : l.options.movable <;> simp [m, Claim.at?] at at_ ⊢
    exact ⟨at_.symm, at_⟩
  cases x with
  | thing t offset =>
    simp only [Bool.false_eq_true, ite_false] at h3
    split at h3
    · next which =>
      obtain ⟨a, there, h3⟩ := bind_ok.mp h3
      cases must_ok there
      cases h3
      cases at_
      exact ⟨rfl, .inl ⟨t, offset, hx, by simpa using which, rfl⟩⟩
    · split at h3
      · cases h3; cases at_
      · obtain ⟨_, _, h3⟩ := bind_ok.mp h3
        obtain ⟨_, _, h3⟩ := bind_ok.mp h3
        cases h3; cases at_
  | number a =>
    obtain ⟨_, _, h3⟩ := bind_ok.mp h3
    obtain ⟨m, is, e⟩ := fixed _ (Except.ok.inj h3)
    exact ⟨is, .inr (.inl ⟨a, hx, m, by simpa using e⟩)⟩
  | trap type =>
    obtain ⟨_, _, h3⟩ := bind_ok.mp h3
    cases h3; cases at_
  | null =>
    simp only [Bool.not_false, ite_true] at h3
    obtain ⟨m, is, e⟩ := fixed _ (Except.ok.inj h3)
    rw [m] at e
    exact ⟨is, .inr (.inr ⟨hx, m, by simpa using e⟩)⟩

/-- **What start-up code stores for a field is what the claim asks for.** The field is in data, at address `here+fx.offset`. -/
theorem Loader.Fits.claimed (fits : d.Fits r l out im look fields) (tables : r.Leads l im fields) {f here : Nat} {fx : Fixup} {c : Claim} {p : Nat}
    (mine : fields f fx) (kind : [2, 5, 16, 19].contains fx.kind = true) (claim : l.claim im f (some here) fx = .ok c) (at_ : c.at? = some p) :
    p = here+fx.offset ∧ ∃ i, fx.target = .symbol i ∧ r.late d (r.at_ f i) fx.kind = true ∧ ∀ v, r.target d (r.at_ f i) fx.addend = some v →
      ∃ a, c.address? out im = some a ∧ v.Fits d.wide look a := by
  obtain ⟨format, role, known, which⟩ : ∃ format role, field? fx.kind = some (format, role) ∧ (role = .slot ∨ role = .address) := by
    have : fx.kind = 2 ∨ fx.kind = 5 ∨ fx.kind = 16 ∨ fx.kind = 19 := by simpa using kind
    rcases this with e | e | e | e <;> rw [e] <;> exact ⟨_, _, rfl, by simp⟩
  unfold Link.claim at claim
  obtain ⟨⟨_, role'⟩, known', claim⟩ := bind_ok.mp claim
  cases known.symm.trans (must_ok known')
  cases target : fx.target with
  | type n => rcases which with rfl | rfl <;> rw [target] at claim <;> cases claim
  | symbol i =>
  have names : Records.Names fields f i := ⟨fx, mine, target⟩
  obtain ⟨want, asked, wants⟩ : ∃ kind, Link.claim.pointer l im f (some here) fx role i kind 0 false = .ok c ∧
      (role = .slot ∧ kind = .func ∨ role = .address ∧ kind = .data) := by
    rcases which with rfl | rfl <;> rw [target] at claim
    · exact ⟨.func, claim, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨.data, claim, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨is, s, hs, sk, cases_⟩ := pointer_late asked at_
  clear claim known' at_
  have bits : addressBits out = if d.wide then 64 else 32 := by rw [fits.wide]; rfl
  have small : ∀ v, r.low v < 2^(if d.wide then 64 else 32) := fun v => bits ▸ Records.low_small fits.limit v
  have low := @Records.low_from r _ fits.limit
  have pic : l.options.movable = true → r.pic = true := fun m => tables.movable.trans m
  refine ⟨is, i, rfl, ?_, fun v stored => ?_⟩
  · unfold Records.late
    rw [kind, Bool.true_and, Bool.or_eq_true]
    rcases cases_ with ⟨t, offset, address, movable, _⟩ | ⟨_, _, m, _⟩ | ⟨_, m, _⟩
    · rcases movable with m | loader
      · exact .inl (pic m)
      · have := fits.given f i t offset names address
        rw [(show l.vacated im t = t by cases t <;> first | rfl | cases loader), ite_eq_left loader] at this
        obtain ⟨_, g, is, _⟩ := this
        exact .inr (by rw [is]; rfl)
    · exact .inl (pic m)
    · exact .inl (pic m)
  -- An address without a global of the loader's.
  have plain : ∀ {x}, l.address f i = .ok x → d.given (r.at_ f i) = none → ∀ v, r.target d (r.at_ f i) fx.addend = some v →
      if s.kind = .func then
        match r.value (r.at_ f i) with
        | none => v = .absolute (r.low fx.addend)
        | some n => if r.stub n then v = .absolute (r.low fx.addend) else ∃ e : Nat, r.slot (r.at_ f i) n = some e ∧ v = .plus d.table (r.low (e+fx.addend))
      else ∃ n : Nat, r.value (r.at_ f i) = some n ∧ v = if d.moves (r.at_ f i) then .plus d.memory (r.low (n+fx.addend)) else .absolute (r.low (n+fx.addend)) := by
    intro x _ none_ v stored
    unfold Records.target at stored
    rw [none_] at stored
    have func := fits.func f i s names hs none_
    by_cases k : s.kind = .func
    · rw [ite_eq_left k]
      rw [ite_eq_left (func.mpr k)] at stored
      dsimp only at stored
      split at stored
      · exact (Option.some.inj stored).symm
      · split at stored
        · next yes => rw [ite_eq_left yes]; exact (Option.some.inj stored).symm
        · next no =>
          rw [ite_eq_right no]
          obtain ⟨e, h, rfl⟩ := Option.map_eq_some_iff.mp stored
          exact ⟨e, h, rfl⟩
    · rw [ite_eq_right k]
      rw [ite_eq_right (mt func.mp k)] at stored
      obtain ⟨n, h, rfl⟩ := Option.map_eq_some_iff.mp stored
      exact ⟨n, h, rfl⟩
  have fixed : ∀ n : Int, (Computed.absolute (r.low n)).Fits d.wide look (.from (addressBits out) .fixed n) := fun n => by
    rw [← low .fixed n]
    exact ⟨rfl, small n⟩
  have based : ∀ {g : Nat} {b : Base} (n : Int), look g = some ⟨b, 0⟩ → (Computed.plus g (r.low n)).Fits d.wide look (.from (addressBits out) b n) := fun {g b} n h => by
    rw [← low b n]
    exact ⟨by simp [Computed.value, h], small n⟩
  rcases cases_ with ⟨t, offset, address, movable, rfl⟩ | ⟨a, address, m, rfl⟩ | ⟨address, m, rfl⟩
  · have given := fits.given f i t offset names address
    split at given
    · next loader =>
      obtain ⟨rfl, g, is, there, held⟩ := given
      unfold Records.target at stored
      rw [is] at stored
      cases stored
      refine ⟨_, by simp only [Claim.address?, there]; rfl, ?_⟩
      unfold addressOf Thing.address
      dsimp only
      rw [ite_eq_left loader, show ((0 : Nat) : Int)+fx.addend = fx.addend by omega, ← low]
      exact ⟨by simp [Computed.value, held], small _⟩
    · next own =>
      obtain ⟨none_, same⟩ := given
      rw [same] at own ⊢
      have m : l.options.movable = true := movable.resolve_right own
      have moving : isMovable out = true := fits.movable.trans m
      have own : t.isLoaderAddress = false := by simpa using own
      have := plain address none_ v stored
      split at this
      · next func =>
        obtain ⟨n, is⟩ := Option.isSome_iff_exists.mp ((fits.value f i s names hs func none_).1 t offset address)
        rw [is] at this
        dsimp only at this
        have uses : Records.Addressed fields f i false := by
          rcases wants with ⟨rfl, _⟩ | ⟨_, k⟩
          · exact ⟨fx, format, mine, target, known⟩
          · rw [k] at sk; rw [func] at sk; cases sk
        obtain ⟨u, rfl⟩ : ∃ u, t = .slot u := ((Link.func_address hs func address).2 t offset rfl).resolve_left (by simp [own])
        obtain ⟨zero, stub, slot⟩ := tables.slots f i false u offset n uses address is
        subst zero
        rw [stub] at this
        simp only [Bool.false_eq_true, ite_false] at this
        obtain ⟨e, he, rfl⟩ := this
        refine ⟨_, by simp only [Claim.address?, slot e he]; rfl, ?_⟩
        unfold addressOf Thing.address
        dsimp only
        rw [own, moving]
        simp only [Bool.false_eq_true, ite_false]
        rw [show ((0 : Nat) : Int)+fx.addend = fx.addend by omega]
        exact based _ (fits.table (pic m))
      · next notFunc =>
        have data : s.kind = .data := by
          rcases wants with ⟨_, k⟩ | ⟨_, k⟩
          · exact absurd (sk.trans k) notFunc
          · exact sk.trans k
        obtain ⟨n, is, rfl⟩ := this
        rw [(fits.moves f i s names hs data).1 t offset address none_]
        obtain ⟨k, there⟩ := Option.isSome_iff_exists.mp (fits.data f i s names hs data t offset address n is)
        have value := tables.addresses f i false t offset n s names hs data address own is k there
        refine ⟨_, by simp only [Claim.address?, there]; rfl, ?_⟩
        have notSlot : ∀ u, t ≠ .slot u := by
          rintro u rfl
          exact Link.data_slot hs data address
        unfold addressOf Thing.address
        dsimp only
        rw [own, moving]
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [show ((n : Nat) : Int)+fx.addend = (k : Int)+((offset : Nat)+fx.addend) by rw [value]; push_cast; omega]
        cases t <;> first | exact based _ (fits.memory (pic m)) | exact absurd rfl (notSlot _)
  · have none_ := fits.own f i _ names address nofun
    have := plain address none_ v stored
    have data : s.kind = .data := by
      rcases wants with ⟨_, k⟩ | ⟨_, k⟩
      · exact absurd rfl ((Link.func_address hs (sk.trans k) address).1 a)
      · exact sk.trans k
    rw [ite_eq_right (by rw [data]; nofun)] at this
    obtain ⟨n, is, rfl⟩ := this
    rw [((fits.moves f i s names hs data).2.1 a address)]
    obtain rfl := tables.numbers f i false a n names address is
    exact ⟨_, rfl, fixed _⟩
  · have none_ := fits.own f i _ names address nofun
    have := plain address none_ v stored
    refine ⟨_, rfl, ?_⟩
    split at this
    · next func =>
      split at this
      · rw [this]; exact fixed _
      · next n is =>
        rw [ite_eq_left ((fits.value f i s names hs func none_).2 address n is)] at this
        rw [this]; exact fixed _
    · next notFunc =>
      have data : s.kind = .data := by
        rcases wants with ⟨_, k⟩ | ⟨_, k⟩
        · exact absurd (sk.trans k) notFunc
        · exact sk.trans k
      obtain ⟨n, is, rfl⟩ := this
      rw [(fits.moves f i s names hs data).2.2 address]
      have zero := tables.absent f i false n s fx mine target (by rw [known]; rfl) hs data address is
      subst zero
      have := fixed fx.addend
      simpa using this

/-- **Nothing else is stored.** If the tables leave a field to start-up code, so does the claim. -/
theorem Loader.Fits.late (fits : d.Fits r l out im look fields) (tables : r.Fits l out im fields) {f here i : Nat} {fx : Fixup} {c : Claim}
    (mine : fields f fx) (target : fx.target = .symbol i) (late : r.late d (r.at_ f i) fx.kind = true) (claim : l.claim im f (some here) fx = .ok c) :
    c.at? = some (here+fx.offset) := by
  unfold Records.late at late
  obtain ⟨kind, late⟩ := Bool.and_eq_true_iff.mp late
  obtain ⟨role, which, asked⟩ : ∃ role kind, Link.claim.pointer l im f (some here) fx role i kind 0 false = .ok c := by
    have : fx.kind = 2 ∨ fx.kind = 5 ∨ fx.kind = 16 ∨ fx.kind = 19 := by simpa using kind
    unfold Link.claim at claim
    obtain ⟨⟨_, role'⟩, known, claim⟩ := bind_ok.mp claim
    have known := must_ok known
    rcases this with e | e | e | e <;> rw [e] at known <;> cases known <;> rw [target] at claim <;> exact ⟨_, _, claim⟩
  have names : Records.Names fields f i := ⟨fx, mine, target⟩
  unfold Link.claim.pointer at asked
  obtain ⟨s, hs, h1⟩ := bind_ok.mp asked
  obtain ⟨_, hk, h2⟩ := bind_ok.mp h1
  obtain ⟨x, hx, h3⟩ := bind_ok.mp h2
  clear asked h1 h2
  have movable : (∀ t offset, x ≠ .thing t offset) → l.options.movable = true := fun no => by
    rcases Bool.or_eq_true_iff.mp late with m | given
    · exact tables.movable.symm.trans m
    · rw [fits.own f i x names hx no] at given; cases given
  have fixed : ∀ n, l.options.movable = true → Link.claim.constant l (some here) fx n = c → c.at? = some (here+fx.offset) := by
    rintro n m rfl
    unfold Link.claim.constant
    rw [m]; rfl
  cases x with
  | thing t offset =>
    simp only [Bool.false_eq_true, ite_false] at h3
    split at h3
    · obtain ⟨a, there, h3⟩ := bind_ok.mp h3
      cases must_ok there
      cases h3; rfl
    · next no =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at no
      exfalso
      rcases Bool.or_eq_true_iff.mp late with m | given
      · rw [show l.options.movable = true from tables.movable.symm.trans m] at no; cases no.1
      · have := fits.given f i t offset names hx
        have usual : l.vacated im t = t := by
          unfold Link.vacated
          split
          · simp [no.1]
          · rfl
        rw [usual, ite_eq_right (by simp [no.2])] at this
        rw [this.1] at given; cases given
  | number a =>
    obtain ⟨_, _, h3⟩ := bind_ok.mp h3
    exact fixed _ (movable nofun) (Except.ok.inj h3)
  | trap type =>
    obtain ⟨_, b, h3⟩ := bind_ok.mp h3
    have b := require_ok.mp b
    rw [movable nofun] at b; cases b
  | null =>
    simp only [Bool.not_false, ite_true] at h3
    exact fixed _ (movable nofun) (Except.ok.inj h3)

/-! ## That they are stored -/

/-- `late` fields are listed with their addresses: thread-locals of shared memory by their place in the block, all others by their address. -/
def Listed (r : Records) (d : Loader) (l : Link) (im : Image) (stores threads : List (Nat × Computed)) : Prop :=
  ∀ f s n info bytes fixups fx i, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups → fx.target = .symbol i →
    r.late d (r.at_ f i) fx.kind = true → ([16, 19].contains fx.kind = d.wide) ∧ ∃ v, r.target d (r.at_ f i) fx.addend = some v ∧
      if l.options.shared = true ∧ l.threadLocal (.data f s 0) = true then (n+fx.offset-im.threadBase, v) ∈ threads else (n+fx.offset, v) ∈ stores

private theorem lookup_once {key : Address} {v : Address} : ∀ {l : List (Address × Address)}, (key, v) ∈ l → l.Pairwise (fun a b => a.1 ≠ b.1) → l.lookup key = some v
  | [], h, _ => nomatch h
  | (k, w)::l, h, apart => by
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with e | m
    · cases e; simp
    · rw [show (key == k) = false by simpa using fun e : key = k => first _ m e.symm]
      exact lookup_once m apart

/-- **Each address that no segment can hold is stored before the program needs it.** This is what `Records.Fits` asks for in `stores`. `look` has the globals as
the relocator sees them, and `look'` as they are in a new thread. -/
theorem stores_hold {h : Home} {look' : Nat → Option Address} {stores threads : List (Nat × Computed)} {start : Effects}
    (fits : d.Fits r l out im look fields) (fits' : l.options.shared = true → d.Fits r l out im look' fields) (tables : r.Fits l out im fields) (wide : h.wide = d.wide)
    (mine : ∀ f s n info bytes fixups fx, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups → fields f fx)
    -- Compilers use only these types for addresses in data.
    (kinds : ∀ f s n info bytes fixups fx c, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups →
      l.claim im f (some n) fx = .ok c → c.at?.isSome = true → [2, 5, 16, 19].contains fx.kind = true)
    (listed : Listed r d l im stores threads)
    (began : (startup out).start = some start) (is : look = start.global? out) (relocated : Relocates l im out h stores start)
    (shared : sharedMemory out = l.options.shared)
    (inside : ∀ f s n info bytes fixups fx, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups → l.options.shared = true →
      (l.threadLocal (.data f s 0) = true ↔ im.threadBase ≤ n+fx.offset ∧ n+fx.offset < im.threadBase+im.threadSize))
    (thread : l.options.shared = true → threads ≠ [] → ∃ e, setup out im = some e ∧ e.fields = (fieldsOf look' threads).reverse)
    (apart : threads.Pairwise (·.1 ≠ ·.1)) :
    ∀ f s n info bytes fixups fx c, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups →
      l.claim im f (some n) fx = .ok c → c.at?.isSome = true → ∀ bits v, (field? fx.kind).map (·.1.bits) = some bits → c.Holds out im bits v := by
  intro f s n info bytes fixups fx c at_ seg mem claim late bits v size
  have kind := kinds f s n info bytes fixups fx c at_ seg mem claim late
  have used := mine f s n info bytes fixups fx at_ seg mem
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp late
  obtain ⟨rfl, i, target, isLate, fine⟩ := fits.claimed tables.leads used kind claim hp
  obtain ⟨width, w, stored, there⟩ := listed f s n info bytes fixups fx i at_ seg mem target isLate
  obtain ⟨a, wants, good⟩ := fine w stored
  have eight : bits/8 = bytesOf d.wide := by
    rw [← width]
    have : fx.kind = 2 ∨ fx.kind = 5 ∨ fx.kind = 16 ∨ fx.kind = 19 := by simpa using kind
    rcases this with e | e | e | e <;> rw [e] at size ⊢ <;> cases size <;> rfl
  suffices storedAt? out im (n+fx.offset) = some (bits/8, a) by
    cases c with
    | stored q t offset =>
      cases hp
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp wants
      exact ⟨m, hm, this⟩
    | storable q k =>
      cases hp
      cases wants
      simp only [Claim.Holds, this]
    | _ => cases hp
  unfold storedAt? Preparation.storedAt?
  rw [eight]
  have split_ : (sharedMemory out = true ∧ im.threadBase ≤ n+fx.offset ∧ n+fx.offset < im.threadBase+im.threadSize) ↔
      l.options.shared = true ∧ l.threadLocal (.data f s 0) = true := by
    rw [shared]
    exact ⟨fun x => ⟨x.1, (inside f s n info bytes fixups fx at_ seg mem x.1).mpr x.2⟩, fun x => ⟨x.1, (inside f s n info bytes fixups fx at_ seg mem x.1).mp x.2⟩⟩
  by_cases own : l.options.shared = true ∧ l.threadLocal (.data f s 0) = true
  · rw [ite_eq_left (split_.mpr own)]
    rw [ite_eq_left own] at there
    obtain ⟨_, j, target', _, fine'⟩ := (fits' own.1).claimed tables.leads used kind claim hp
    cases target.symm.trans target'
    obtain ⟨a', wants', good'⟩ := fine' w stored
    cases wants.symm.trans wants'
    obtain ⟨e, set, has⟩ := thread own.1 (List.ne_nil_of_mem there)
    have : e.fields.lookup ⟨.argument, n+fx.offset-im.threadBase⟩ = some a := by
      rw [has]
      refine lookup_once (List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨_, there, by simp [good'.1]⟩)) (List.pairwise_reverse.mpr ?_)
      unfold fieldsOf
      refine List.Pairwise.filterMap _ (fun x y ne b hb c hc => ?_) apart
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact fun e => ne (by injection e with _ e; exact e.symm)
    simp only [preparation, set, Option.bind_some, this, Option.map_some]
    unfold addressSize bytesOf
    rw [fits.wide]
  · rw [ite_eq_right (mt split_.mp own)]
    rw [ite_eq_right own] at there
    subst is
    have done : ∃ e, relocate? out start = some e ∧ e.stores[n+fx.offset]? = some (bytesOf d.wide, a) := by
      rcases relocated.code with ⟨_, none_⟩ | ⟨x, body, found, at_', code⟩
      · rw [none_] at there; cases there
      · obtain ⟨e, he, all⟩ := relocates found at_' code (wide.trans fits.wide) relocated.base relocated.fits relocated.apart
        exact ⟨e, he, (all _ _ _).mpr ⟨by rw [wide], _, there, rfl, good.1⟩⟩
    obtain ⟨e, he, held⟩ := done
    have : (startup out).loaded = some e := by
      have : (startup out).loaded = (startup out).start.bind (relocate? out) := rfl
      rw [this, began]
      exact he
    simp only [preparation, Startup.stored?, this, Option.bind_some, held]

#print axioms Loader.Fits.claimed
#print axioms stores_hold
end WasmLink.Meaning
