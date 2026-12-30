import WasmLinkStores

/-! Globals of the module that hold the addresses of symbols, as position-independent code asks for. In a movable module the start
function gives them their values, in any other their initial values are right. If threads share memory, each one sets those of its
thread-locals. `pointers_hold` is what `Records.Fits` asks for in `globals`, from the lists that Bald makes
(verification/aeneas/WasmPatchAddresses.lean). -/
namespace WasmLink.Meaning
open CoreLink

/-- A field of data for the whole address of symbol `i`. A global that holds the address says the same. -/
def wholeField (kind : SymbolKind) (i : Nat) : Fixup := ⟨0, if kind = .func then 2 else 5, .symbol i, 0⟩

/-- A missing function has address zero. -/
def Records.null (r : Records) (t : Row) : Bool := (r.symbol t).func && (r.value t).all r.stub

/-- What the global of symbol `t` starts with, if that is its address. -/
def Records.initial (r : Records) (t : Row) : Option Nat :=
  if r.null t then some 0 else if (r.symbol t).func then (r.value t).bind (r.slot t) else r.value t

/-- Whether each thread has an address of its own for the symbol. -/
def Records.apart (r : Records) (t : Row) : Bool := r.threads && (r.symbol t).marked

variable {r : Records} {d : Loader} {l : Link} {out : Module} {im : Image} {look : Nat → Option Address} {fields : Nat → Fixup → Prop}

/-- What the claim for a global makes of an address. -/
theorem Link.claim_global {f i : Nat} {c : Claim} {s : Symbol} (hs : l.symbol? (f, i) = some s) (which : s.kind = .func ∨ s.kind = .data)
    (claim : l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c) : ∃ x, l.address f i = .ok x ∧ match x with
      | .thing t offset => c = if (l.vacated im t).isLoaderAddress then .thing (l.vacated im t) 0
          else if l.options.shared = true ∧ l.threadLocal (l.vacated im t) = true then .threadPointer (l.vacated im t) offset else .loaded (l.vacated im t) offset
      | .number a => c = .fixedPointer a
      | .null => c = .fixedPointer 0
      | .trap _ => c = .fixedPointer 0 := by
  unfold Link.claim at claim
  obtain ⟨⟨_, role⟩, known, claim⟩ := bind_ok.mp claim
  cases must_ok known
  obtain ⟨s', hs', claim⟩ := bind_ok.mp claim
  cases hs.symm.trans (must_ok hs')
  rw [ite_eq_right (by rcases which with k | k <;> simp [k])] at claim
  obtain ⟨x, hx, claim⟩ := bind_ok.mp claim
  refine ⟨x, hx, ?_⟩
  cases x with
  | trap =>
    obtain ⟨_, _, claim⟩ := bind_ok.mp claim
    cases claim; rfl
  | _ => cases claim; rfl

/-- **What the start function puts into such a global is the symbol's address.** -/
theorem Loader.Fits.pointed (fits : d.Fits r l out im look fields) (tables : r.Leads l im fields) {f i : Nat} {s : Symbol} {c : Claim} {v : Computed}
    (hs : l.symbol? (f, i) = some s) (which : s.kind = .func ∨ s.kind = .data) (mine : fields f (wholeField s.kind i)) (movable : l.options.movable = true)
    -- A weak function that is wanted with two types has no address either.
    (typed : ∀ type, l.address f i = .ok (.trap type) → r.null (r.at_ f i) = true)
    (claim : l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c) (target : r.target d (r.at_ f i) 0 = some v) :
    match c with
    | .loaded t offset => ∃ n, im.at t = some n ∧ v.Fits d.wide look (addressOf out t n offset)
    | .fixedPointer a => v.Fits d.wide look (.from (addressBits out) .fixed a)
    | _ => True := by
  obtain ⟨x, hx, is⟩ := Link.claim_global hs which claim
  -- The claim for the field that says the same.
  have whole : ∀ {c'}, Link.claim.pointer l im f (some 0) (wholeField s.kind i) (if s.kind = .func then .slot else .address) i s.kind 0 false = .ok c' →
      l.claim im f (some 0) (wholeField s.kind i) = .ok c' := by
    intro c' h
    unfold Link.claim
    rcases which with k | k <;> rw [k] at h ⊢ <;> exact h
  have asks : ∀ {c'}, Link.claim.pointer l im f (some 0) (wholeField s.kind i) (if s.kind = .func then .slot else .address) i s.kind 0 false = .ok c' →
      ∀ {p}, c'.at? = some p → ∃ a, c'.address? out im = some a ∧ v.Fits d.wide look a := by
    intro c' h p at_
    obtain ⟨_, j, e, _, fine⟩ := fits.claimed tables mine (by rcases which with k | k <;> rw [k] <;> rfl) (whole h) at_
    cases e
    exact fine v target
  have zero : (wholeField s.kind i).addend = 0 := rfl
  have pointer : ∀ {c'}, (match x with
      | .thing t offset => c' = .stored 0 (l.vacated im t) (offset+0)
      | .number a => c' = .storable 0 (a+0-0)
      | .null => c' = .storable 0 0
      | .trap _ => False) → Link.claim.pointer l im f (some 0) (wholeField s.kind i) (if s.kind = .func then .slot else .address) i s.kind 0 false = .ok c' := by
    intro c' h
    unfold Link.claim.pointer
    refine bind_ok.mpr ⟨s, by rw [hs]; rfl, bind_ok.mpr ⟨(), require_ok.mpr (by simp), bind_ok.mpr ⟨x, hx, ?_⟩⟩⟩
    cases x with
    | thing t offset => subst h; simp only [movable]; rfl
    | number a =>
      subst h
      refine bind_ok.mpr ⟨(), require_ok.mpr (by simp), ?_⟩
      unfold Link.claim.constant
      simp only [movable]; rfl
    | trap => cases h
    | null =>
      subst h
      unfold Link.claim.constant
      simp only [movable]; rfl
  cases x with
  | trap type =>
    subst is
    have none_ := typed type hx
    unfold Records.target at target
    rw [fits.own f i _ ⟨_, mine, rfl⟩ hx nofun] at target
    unfold Records.null at none_
    obtain ⟨func, stub⟩ := Bool.and_eq_true_iff.mp none_
    dsimp only at target
    rw [ite_eq_left func] at target
    have : v = .absolute (r.low 0) := by
      cases e : r.value (r.at_ f i) with
      | none => rw [e] at target; exact (Option.some.inj target).symm
      | some n =>
        rw [e] at target stub
        dsimp only at target
        rw [ite_eq_left (show r.stub n = true from stub)] at target
        exact (Option.some.inj target).symm
    subst this
    dsimp only
    rw [← Records.low_from fits.limit]
    refine ⟨rfl, ?_⟩
    have := Records.low_small fits.limit 0
    rw [fits.wide]
    exact this
  | thing t offset =>
    dsimp only at is
    split at is
    · subst is; trivial
    split at is
    · subst is; trivial
    subst is
    obtain ⟨a, there, good⟩ := asks (pointer rfl) rfl
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp there
    exact ⟨n, hn, by simpa using good⟩
  | number a =>
    subst is
    obtain ⟨_, there, good⟩ := asks (pointer rfl) rfl
    cases there
    simpa using good
  | null =>
    subst is
    obtain ⟨_, there, good⟩ := asks (pointer rfl) rfl
    cases there
    exact good

/-- **In a module at a fixed address, the initial value is the symbol's address.** -/
theorem Records.Leads.starts (tables : r.Leads l im fields) {f i n : Nat} {s : Symbol} {c : Claim} (hs : l.symbol? (f, i) = some s) (which : s.kind = .func ∨ s.kind = .data)
    (mine : fields f (wholeField s.kind i)) (func : (r.symbol (r.at_ f i)).func = true ↔ s.kind = .func)
    -- As in `Loader.Fits`.
    (value : s.kind = .func → (∀ t offset, l.address f i = .ok (.thing t offset) → (r.value (r.at_ f i)).isSome = true) ∧
      (l.address f i = .ok .null → ∀ n, r.value (r.at_ f i) = some n → r.stub n = true))
    (data : s.kind = .data → ∀ t offset, l.address f i = .ok (.thing t offset) → ∀ n, r.value (r.at_ f i) = some n → (im.at t).isSome = true)
    -- A weak function that is wanted with two types has no address either.
    (typed : ∀ type, l.address f i = .ok (.trap type) → r.null (r.at_ f i) = true)
    (fixed : ∀ t offset, l.address f i = .ok (.thing t offset) → l.options.movable = false) (claim : l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c) (starts : r.initial (r.at_ f i) = some n) :
    match c with
    | .loaded t offset => ∃ m, im.at t = some m ∧ n = m+offset
    | .fixedPointer a => n = a
    | _ => True := by
  obtain ⟨x, hx, is⟩ := Link.claim_global hs which claim
  have usual : ∀ t offset, x = .thing t offset → l.vacated im t = t := by
    rintro t offset rfl
    have fixed := fixed t offset hx
    unfold Link.vacated
    split
    · simp [fixed]
    · rfl
  have names : Records.Names fields f i := ⟨_, mine, rfl⟩
  unfold Records.initial at starts
  rcases which with k | k
  · have addressed : Records.Addressed fields f i false := ⟨_, _, mine, rfl, by rw [k]; rfl⟩
    have yes := func.mpr k
    cases x with
    | trap type =>
      subst is
      rw [ite_eq_left (typed type hx)] at starts
      exact (Option.some.inj starts).symm
    | number a => exact absurd rfl ((Link.func_address hs k hx).1 a)
    | null =>
      subst is
      have : r.null (r.at_ f i) = true := by
        unfold Records.null
        rw [yes, Bool.true_and]
        cases v : r.value (r.at_ f i) with
        | none => rfl
        | some n => exact (value k).2 hx n v
      rw [ite_eq_left this] at starts
      exact (Option.some.inj starts).symm
    | thing t offset =>
      dsimp only at is
      rw [usual t offset rfl] at is
      split at is
      · subst is; trivial
      next own =>
      obtain ⟨u, rfl⟩ : ∃ u, t = .slot u := ((Link.func_address hs k hx).2 t offset rfl).resolve_left own
      split at is
      · subst is; trivial
      subst is
      obtain ⟨n', hn⟩ := Option.isSome_iff_exists.mp ((value k).1 _ _ hx)
      obtain ⟨rfl, stub, slot⟩ := tables.slots f i false u offset n' addressed hx hn
      have : r.null (r.at_ f i) = false := by simp [Records.null, hn, stub]
      simp only [this, yes, hn, Bool.false_eq_true, ite_false, ite_true, Option.bind_some] at starts
      exact ⟨n, slot n starts, rfl⟩
  · have no : (r.symbol (r.at_ f i)).func = false := by simpa [k] using func
    have : r.null (r.at_ f i) = false := by simp [Records.null, no]
    simp only [this, no, Bool.false_eq_true, ite_false] at starts
    cases x with
    | trap type =>
      subst is
      rw [typed type hx] at this; cases this
    | number a => subst is; exact tables.numbers f i false a n names hx starts
    | null => subst is; exact tables.absent f i false n s _ mine rfl (by rw [k]; rfl) hs k hx starts
    | thing t offset =>
      dsimp only at is
      rw [usual t offset rfl] at is
      split at is
      · subst is; trivial
      next own =>
      split at is
      · subst is; trivial
      subst is
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (data k t offset hx n starts)
      exact ⟨m, hm, tables.addresses f i false t offset n s names hs k hx (by simpa using own) starts m hm⟩

/-- What Bald's lists have for the symbols in `named`. The start function gives each global in `sets` its value, and each thread those in
`threads`, by the place in its block. A global that a loader supplies is in neither. -/
structure Records.Sets (r : Records) (d : Loader) (named : Row → Prop) (sets : List (Nat × Computed)) (threads : List (Nat × Nat)) : Prop where
  late : ∀ t g, named t → r.got t = some g → r.dynamic t = false → r.apart t = false → r.pic = true → r.null t = false → ∃ v, r.target d t 0 = some v ∧ (g, v) ∈ sets
  null : ∀ t g v, named t → r.got t = some g → r.dynamic t = false → r.apart t = false → r.null t = true → (g, v) ∈ sets → v = .absolute (r.low 0)
  rest : ∀ t g v, named t → r.got t = some g → r.dynamic t = false → r.pic = false ∨ r.apart t = true → (g, v) ∉ sets
  thread : ∀ t g, named t → r.got t = some g → r.dynamic t = false → r.apart t = true → (r.symbol t).undefined = false →
    ∃ n, r.value t = some n ∧ r.tlsBase ≤ n ∧ (g, n-r.tlsBase) ∈ threads

/-- What the globals have to be, and what the tables say about them. -/
structure Pointers (r : Records) (d : Loader) (l : Link) (out : Module) (im : Image) (look : Nat → Option Address) (sets : List (Nat × Computed))
    (threads : List (Nat × Nat)) (fields : Nat → Fixup → Prop) : Prop where
  lists : r.Sets d (fun t => ∃ f i, Records.Names fields f i ∧ t = r.at_ f i) sets threads
  -- The start function and the threads do what their lists say.
  set : ∀ s ∈ sets, ∀ v, s.2.Fits d.wide look v → HoldsAddress out s.1 v
  initial : ∀ f i t g, Records.Names fields f i → t = r.at_ f i → r.got t = some g → r.dynamic t = false → (∀ v, (g, v) ∉ sets) → r.apart t = false ∨ (r.symbol t).undefined = true →
    ∃ v, r.initial t = some v ∧ v < 2^addressBits out ∧ HoldsAddress out g ⟨.fixed, v⟩
  thread : ∀ p ∈ threads, Changes out p.1 ∧
    (firstValue? out p.1 = some ⟨homeBase out, im.threadBase+p.2⟩ ∨ (dylink? out).isSome = true ∧ (im.at (.made threadName)).isSome = true) ∧
    ((im.at (.made threadName)).isSome = true → (setup out im).bind (·.sets.lookup p.1) = some ⟨.argument, p.2⟩)
  -- The tables.
  small : ∀ t g, r.got t = some g → g < 2^32
  imported : ∀ t, r.dynamic t = (d.given t).isSome ∧ ∀ g, d.given t = some g → r.got t = some g
  /-- Cooperative threading, which gives each thread its own block in memory that is not shared, is left out. -/
  threads : r.threads = l.options.shared
  tlsBase : r.tlsBase = im.threadBase
  whole : ∀ f i s, Records.Uses fields f i .global → l.symbol? (f, i) = some s → s.kind = .func ∨ s.kind = .data → fields f (wholeField s.kind i)
  typed : ∀ f i type, Records.Names fields f i → l.address f i = .ok (.trap type) → r.null (r.at_ f i) = true
  /-- A symbol is marked as thread-local if it is. -/
  marks : ∀ f i, Records.Names fields f i → (∀ t offset, l.address f i = .ok (.thing t offset) → d.given (r.at_ f i) = none →
      (r.symbol (r.at_ f i)).marked = l.threadLocal t ∧ (l.threadLocal t = true → (r.symbol (r.at_ f i)).undefined = false)) ∧
    ((∀ t offset, l.address f i ≠ .ok (.thing t offset)) → (r.symbol (r.at_ f i)).marked = true → (r.symbol (r.at_ f i)).undefined = true)
  fixed : ∀ f i a, Records.Names fields f i → l.address f i = .ok (.number a) → a < 2^addressBits out

/-- **Each such global holds the address of its symbol.** -/
theorem Pointers.hold {sets : List (Nat × Computed)} {threads : List (Nat × Nat)} (p : Pointers r d l out im look sets threads fields)
    (fits : d.Fits r l out im look fields) (tables : r.Leads l im fields) {f i g : Nat} {c : Claim} {s : Symbol} (uses : Records.Uses fields f i .global)
    (hs : l.symbol? (f, i) = some s) (which : s.kind = .func ∨ s.kind = .data) (got : r.got (r.at_ f i) = some g)
    (claim : l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c) : c.Holds out im 32 g := by
  obtain ⟨x, hx, is⟩ := Link.claim_global hs which claim
  have mine := p.whole f i s uses hs which
  have names : Records.Names fields f i := ⟨_, mine, rfl⟩
  have small := p.small _ _ got
  have low : ∀ n : Int, (.from (addressBits out) .fixed n : Address) = ⟨.fixed, r.low n⟩ := fun n => (Records.low_from fits.limit _ _).symm
  -- Whatever has a global of its own.
  have own : r.dynamic (r.at_ f i) = false → (∀ t offset, c = .threadPointer t offset → False) →
      (∀ t offset, x = .thing t offset → (r.symbol (r.at_ f i)).marked = true → l.options.shared = false) → c.Holds out im 32 g := by
    intro dynamic no plain
    have none_ : d.given (r.at_ f i) = none := by have := (p.imported (r.at_ f i)).1; rw [dynamic] at this; simpa using this.symm
    have shape : (∃ t offset, c = .loaded t offset ∧ ∃ t', x = .thing t' offset) ∨ (∃ a, c = .fixedPointer a ∧ (a < 2^addressBits out) ∧ ∀ t offset, x ≠ .thing t offset) := by
      cases x with
      | thing t offset =>
        have := fits.given f i t offset names hx
        split at this
        · obtain ⟨_, g', is', _⟩ := this
          rw [none_] at is'; cases is'
        next loader =>
        dsimp only at is
        rw [ite_eq_right loader] at is
        split at is
        · exact (no _ _ is).elim
        · exact .inl ⟨_, _, is, _, rfl⟩
      | number a => exact .inr ⟨a, is, p.fixed f i a names hx, nofun⟩
      | null | trap => exact .inr ⟨0, is, Nat.two_pow_pos _, nofun⟩
    by_cases set : ∃ v, (g, v) ∈ sets
    · obtain ⟨v, mem⟩ := set
      have pic : r.pic = true ∧ r.apart (r.at_ f i) = false := by
        have := mt (fun h => p.lists.rest _ g v ⟨f, i, names, rfl⟩ got dynamic h) (not_not_intro mem)
        simpa [not_or] using this
      have movable : l.options.movable = true := tables.movable.symm.trans pic.1
      -- What the list has is the symbol's address.
      obtain ⟨w, target, there⟩ : ∃ w, r.target d (r.at_ f i) 0 = some w ∧ (g, w) ∈ sets := by
        cases null : r.null (r.at_ f i) with
        | false => exact p.lists.late _ g ⟨f, i, names, rfl⟩ got dynamic pic.2 pic.1 null
        | true =>
          refine ⟨v, ?_, mem⟩
          rw [p.lists.null _ g v ⟨f, i, names, rfl⟩ got dynamic pic.2 null mem]
          unfold Records.target
          rw [none_]
          obtain ⟨func, stub⟩ := Bool.and_eq_true_iff.mp null
          dsimp only
          rw [ite_eq_left func]
          cases e : r.value (r.at_ f i) with
          | none => rfl
          | some n =>
            rw [e] at stub
            dsimp only
            rw [ite_eq_left (show r.stub n = true from stub)]
      have good := fits.pointed tables hs which mine movable (p.typed f i · names) claim target
      rcases shape with ⟨t, offset, rfl, _⟩ | ⟨a, rfl, small, _⟩
      · obtain ⟨n, at_, good⟩ := good
        exact ⟨n, at_, p.set _ there _ good⟩
      · have := p.set _ there _ good
        rw [low, show r.low a = a by unfold Records.low; rw [show ((r.limit : Int)+1) = 2^addressBits out by exact_mod_cast fits.limit]; rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast small)]; rfl] at this
        exact this
    · have set : ∀ v, (g, v) ∉ sets := fun v m => set ⟨v, m⟩
      have still : r.apart (r.at_ f i) = false ∨ (r.symbol (r.at_ f i)).undefined = true := by
        cases a : r.apart (r.at_ f i) with
        | false => exact .inl rfl
        | true =>
          obtain ⟨threads, marked⟩ := Bool.and_eq_true_iff.mp a
          rcases shape with ⟨_, _, _, t', e⟩ | ⟨_, _, _, e⟩
          · rw [p.threads, plain _ _ e marked] at threads; cases threads
          · exact .inr ((p.marks f i names).2 (fun t offset h => e t offset (Except.ok.inj (hx.symm.trans h))) marked)
      obtain ⟨v, start, bound, holds⟩ := p.initial f i _ g names rfl got dynamic set still
      have fixed : ∀ t offset, l.address f i = .ok (.thing t offset) → l.options.movable = false := by
        intro t offset h
        cases m : l.options.movable with
        | false => rfl
        | true =>
          exfalso
          cases hx.symm.trans h
          have pic : r.pic = true := tables.movable.trans m
          have apart : r.apart (r.at_ f i) = false := by
            cases a : r.apart (r.at_ f i) with
            | false => rfl
            | true =>
              obtain ⟨threads, marked⟩ := Bool.and_eq_true_iff.mp a
              rw [p.threads, plain _ _ rfl marked] at threads; cases threads
          have null : r.null (r.at_ f i) = false := by
            rcases which with k | k
            · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ((fits.value f i s names hs k none_).1 t offset hx)
              have := fits.given f i t offset names hx
              split at this
              · obtain ⟨_, g', is', _⟩ := this
                rw [none_] at is'; cases is'
              next own =>
              rw [this.2] at own
              obtain ⟨u, rfl⟩ := ((Link.func_address hs k hx).2 t offset rfl).resolve_left own
              have := (tables.slots f i false u offset n ⟨_, _, mine, rfl, by rw [k]; rfl⟩ hx hn).2.1
              simp [Records.null, hn, this]
            · have := fits.func f i s names hs none_
              have : (r.symbol (r.at_ f i)).func = false := by simpa [k] using this
              simp [Records.null, this]
          obtain ⟨w, _, there⟩ := p.lists.late _ g ⟨f, i, names, rfl⟩ got dynamic apart pic null
          exact set w there
      have good := tables.starts hs which mine (fits.func f i s names hs none_) (fun k => fits.value f i s names hs k none_)
        (fun k => fits.data f i s names hs k) (p.typed f i · names) fixed claim start
      rcases shape with ⟨t, offset, rfl, t', e⟩ | ⟨a, rfl, _, _⟩
      · obtain ⟨m, at_, rfl⟩ := good
        refine ⟨m, at_, ?_⟩
        subst e
        have loader : t.isLoaderAddress = false := by
          have := fits.given f i _ _ names hx
          split at this
          · obtain ⟨_, g', is', _⟩ := this
            rw [none_] at is'; cases is'
          next own =>
            dsimp only at is
            rw [ite_eq_right own] at is
            split at is <;> cases is
            simpa using own
        have still : isMovable out = false := fits.movable.trans (fixed _ _ hx)
        have : addressOf out t m offset = ⟨.fixed, m+offset⟩ := by
          unfold addressOf Thing.address
          rw [loader, still]
          simp only [Bool.false_eq_true, ite_false]
          unfold Address.from
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast bound)]
          rfl
        rw [this]
        exact holds
      · cases show v = a from good
        exact holds
  cases x with
  | thing t offset =>
    have given := fits.given f i t offset names hx
    dsimp only at is
    split at given
    · next loader =>
      obtain ⟨_, g', is', there, _⟩ := given
      cases got.symm.trans ((p.imported _).2 g' is')
      rw [ite_eq_left loader] at is
      subst is
      exact ⟨g, there, by have : (g : Int) < 2^32 := by exact_mod_cast small
                          simpa using (Int.emod_eq_of_lt (by omega) this).symm⟩
    · next loader =>
      rw [ite_eq_right loader] at is
      obtain ⟨none_, same⟩ := given
      have dynamic : r.dynamic (r.at_ f i) = false := by rw [(p.imported _).1, none_]; rfl
      rw [same] at is
      obtain ⟨marked, defined⟩ := (p.marks f i names).1 t offset hx none_
      split at is
      · next own_ =>
        subst is
        have apart : r.apart (r.at_ f i) = true := by unfold Records.apart; rw [p.threads, own_.1, marked, own_.2]; rfl
        obtain ⟨n, value, above, mem⟩ := p.lists.thread _ g ⟨f, i, names, rfl⟩ got dynamic apart (defined own_.2)
        rw [p.tlsBase] at above mem
        have data : s.kind = .data := by
          rcases which with k | k
          · obtain ⟨u, rfl⟩ := ((Link.func_address hs k hx).2 t offset rfl).resolve_left (by rwa [same] at loader)
            cases own_.2
          · exact k
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (fits.data f i s names hs data t offset hx n value)
        have e := tables.addresses f i false t offset n s names hs data hx (by simpa [same] using loader) value m hm
        subst e
        obtain ⟨changes, first, thread⟩ := p.thread _ mem
        refine ⟨m, hm, above, changes, first.imp_left fun h => ?_, thread⟩
        rw [h]; dsimp only; congr 2; omega
      · next plain =>
        refine own dynamic (by rintro _ _ rfl; cases is) fun t' offset' e m => ?_
        cases e
        rw [marked] at m
        cases shared : l.options.shared with
        | false => rfl
        | true => exact absurd ⟨shared, m⟩ plain
  | number | null | trap =>
    have none_ := fits.own f i _ names hx nofun
    refine own (by rw [(p.imported _).1, none_]; rfl) (by rintro _ _ rfl; cases is) (fun _ _ e => by cases e)

/-! ## What the start function and the threads do -/

private theorem lookup_once {α : Type} {key : Nat} {v : α} : ∀ {l : List (Nat × α)}, (key, v) ∈ l → l.Pairwise (fun a b => a.1 ≠ b.1) → l.lookup key = some v
  | [], h, _ => nomatch h
  | (k, w)::l, h, apart => by
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with e | m
    · cases e; simp
    · rw [show (key == k) = false by simpa using fun e : key = k => first _ m e.symm]
      exact lookup_once m apart

/-- `Pointers.set`, if threads don't share memory. -/
theorem Home.Loaded.sets_hold {h : Home} {sets : List (Nat × Computed)} {pieces : List Chunk} {n : Nat} (ready : h.Loaded out sets pieces)
    (start : out.start = some n) (own : sharedMemory out = false) (begun : Begun out n (setOps h.wide sets++h.clearOps pieces))
    (types : ∀ s ∈ sets, ∃ g, defined? out isGlobal out.globals s.1 = some g ∧ g.type.type = pointerType out) :
    ∀ s ∈ sets, ∀ v, s.2.Fits h.wide (ownBases out) v → HoldsAddress out s.1 v :=
  fun s m _ good => ready.holds start own begun m good.1 (types s m)

/-- `Pointers.set`, if they do. -/
theorem Block.Ready.sets_hold {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes} {pre : List Op} {sets : List (Nat × Computed)}
    (ready : b.Ready out h flag pieces) (opens : Opens out h pre (valuesOf out sets).reverse) (start : out.start = some n)
    (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre++b.startOps h flag pieces)) (shared : sharedMemory out = true)
    (once : sets.Pairwise (·.1 ≠ ·.1)) (types : ∀ s ∈ sets, ∃ g, defined? out isGlobal out.globals s.1 = some g ∧ g.type.type = pointerType out) :
    ∀ s ∈ sets, ∀ v, s.2.Fits h.wide (Work.global? {} out (bootFrame out)) v → HoldsAddress out s.1 v := by
  intro s m v good
  obtain ⟨_, _, boot⟩ := ready.boot_after opens start there code
  have he : startEffects? out = some {globals := .ofList (valuesOf out sets)} := by
    unfold startEffects?
    simp only [shared, ite_true, boot, Option.map_some, List.reverse_reverse]
  refine ⟨?_, types s m⟩
  have started : (startup out).start = some _ := he
  unfold Startup.global?
  rw [started, Option.bind_some]
  unfold Effects.global?
  have found : (Std.HashMap.ofList (valuesOf out sets))[s.1]? = some v := by
    refine Std.HashMap.getElem?_ofList_of_mem (k := s.1) (by simp) ?_ (List.mem_map.mpr ⟨s, m, by rw [good.1]; rfl⟩)
    exact List.pairwise_map.mpr (once.imp fun h => by simpa using h)
  simp only [found]

/-- `Pointers.thread`. -/
theorem Block.Ready.pointers_hold {h : Home} {flag : Nat} {b : Block} {pieces : List Chunk} {n : Nat} {body : Bytes} {pre : List Op} {sets : List (Nat × Address)}
    (ready : b.Ready out h flag pieces) (laid : Laid out b pieces) (opens : Opens out h pre sets) (start : out.start = some n)
    (there : functionAt out n = some (⟨[], []⟩, body)) (code : inlined? out body = some (pre++b.startOps h flag pieces))
    (thread : ∀ k, im.at (.made threadName) = some k → b.Copies l out im h pieces k) (base : im.threadBase = b.base)
    (once : b.pointers.Pairwise (·.1 ≠ ·.1)) (types : ∀ p ∈ b.pointers, Changes out p.1)
    -- There are thread-locals if there are addresses of any.
    (some_ : b.pointers ≠ [] → b.size ≠ 0 ∧ pieces.any (·.local_) = true) :
    ∀ p ∈ b.pointers, Changes out p.1 ∧
      (firstValue? out p.1 = some ⟨homeBase out, im.threadBase+p.2⟩ ∨ (dylink? out).isSome = true ∧ (im.at (.made threadName)).isSome = true) ∧
      ((im.at (.made threadName)).isSome = true → (setup out im).bind (·.sets.lookup p.1) = some ⟨.argument, p.2⟩) := by
  intro p m
  obtain ⟨large, any⟩ := some_ (List.ne_nil_of_mem m)
  obtain ⟨_, _, boot⟩ := ready.boot_after opens start there code
  have found : ∀ (value : Nat → Address) (own : Address),
      ((b.pointers.map fun p => (p.1, value p.2)).reverse++[(b.global, own)]).lookup p.1 = some (value p.2) := by
    intro value own
    refine lookup_once (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨p, m, rfl⟩))) ?_
    refine List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr (List.pairwise_map.mpr (once.imp fun h => h.symm)), List.pairwise_singleton _ _, ?_⟩
    intro a ma c mc
    cases List.mem_singleton.mp mc
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ma)
    exact (ready.pointers q mq).1
  refine ⟨types p m, .inl ?_, fun is => ?_⟩
  · unfold firstValue?
    rw [boot]
    simp only [Option.bind_some, Block.firstSets, any, ite_true]
    rw [List.lookup_append, found fun k => ⟨homeBase out, b.base+k⟩, base]
    rfl
  · obtain ⟨k, at_⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨_, e, he, sets⟩ := ready.setsUp laid opens start there code (thread k at_)
    unfold setup
    rw [at_, Option.bind_some, he, Option.bind_some, sets]
    unfold Block.sets
    rw [ite_eq_right large]
    exact found (fun k => ⟨.argument, k⟩) _

#print axioms Home.Loaded.sets_hold
#print axioms Block.Ready.sets_hold
#print axioms Block.Ready.pointers_hold
#print axioms Pointers.hold
#print axioms Loader.Fits.pointed
#print axioms Records.Leads.starts
end WasmLink.Meaning
