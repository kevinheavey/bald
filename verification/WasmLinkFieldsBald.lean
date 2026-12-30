import WasmLinkBald
import WasmLinkRecordsProofs

/-! `Records.Fits` from the records that all steps share. What a symbol leads to comes from `Selected`, and its number from `Assigned`.
See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning
open CoreLink

/-- **A reference leads to the symbol that it means.** Either that is a definition `d` in row `c` of a file, or no file defines the name. -/
theorem Selected.Fits.leads {x : Selected} {l : Link} (h : x.Fits l) (right : Chosen l) {f i : Nat} {s : Symbol} {r : Referent}
    (hs : l.symbol? (f, i) = some s) (kind : s.kind ≠ .section_) (means : l.referent f i = .ok r) :
    (∃ c d o, l.files[c.1]? = some o ∧ l.symbol? c = some d ∧ d.kind = s.kind ∧ l.definition c.1 d = .ok r ∧
      (x.to f i).1 = x.object c.1 ∧ x.symbol (x.to f i) = o.held d) ∨
    (Symbol.isLocal s = false ∧ l.chosen[l.options.means s.name]? = none ∧ l.undefined f i s (l.options.means s.name) = .ok r) := by
  have held : ∀ {c : Row} {d : Symbol}, l.symbol? c = some d → d.kind ≠ .section_ → l.defines c = true →
      ∃ o, l.files[c.1]? = some o ∧ x.symbol (x.object c.1, c.2) = o.held d := by
    intro c d hd k defs
    obtain ⟨o, file, sym⟩ := Option.bind_eq_some_iff.mp hd
    exact ⟨o, file, h.defined c.1 c.2 o d file sym k defs⟩
  unfold Link.referent at means
  obtain ⟨o, file, means⟩ := bind_ok.mp means
  obtain ⟨s', sym, means⟩ := bind_ok.mp means
  have : s' = s := by simpa [Link.symbol?, must_ok file, must_ok sym] using hs
  subst this
  dsimp only at means
  split at means
  · next own =>
    obtain ⟨_, defs, means⟩ := bind_ok.mp means
    have to_ := h.own f i s' hs kind own
    obtain ⟨o, file, is⟩ := held hs kind (require_ok.mp defs)
    exact .inl ⟨(f, i), s', o, file, hs, rfl, means, by rw [to_], by rw [to_]; exact is⟩
  · next shared =>
    have shared : Symbol.isLocal s' = false := by simpa using shared
    split at means
    · next c chosen =>
      obtain ⟨d, at_, means⟩ := bind_ok.mp means
      obtain ⟨_, same, means⟩ := bind_ok.mp means
      have same : d.kind = s'.kind := by simpa using require_ok.mp same
      have offered := right.offered _ _ chosen
      unfold Link.offers at offered
      have defs := (Bool.and_eq_true_iff.mp offered).1
      obtain ⟨one, two, -⟩ := h.chosen f i s' c hs kind shared chosen
      obtain ⟨o, file, is⟩ := held (must_ok at_) (by rw [same]; exact kind) defs
      exact .inl ⟨c, d, o, file, must_ok at_, same, means, one, two.trans is⟩
    · next none_ => exact .inr ⟨shared, none_, means⟩

/-- What no file defines has no offset, and is no number. It is missing only if the linker makes nothing by that name. -/
theorem Link.undefined_plain {l : Link} {f i s name r} (h : l.undefined f i s name = .ok r) :
    (∃ t, r = .thing t 0 ∧ t.file? = none) ∨ r = .null ∧ (l.makes s.kind name = true → name = "__wasm_init_memory") := by
  unfold Link.undefined at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    cases h; exact .inl ⟨_, rfl, rfl⟩
  next made =>
  have none_ : l.makes s.kind name = true → name = "__wasm_init_memory" := fun m =>
    Decidable.byContradiction fun ne => made ⟨m, ne⟩
  repeat' first
    | (cases h; done)
    | (cases h; exact .inl ⟨_, rfl, rfl⟩)
    | (cases h; exact .inr ⟨rfl, none_⟩)
    | obtain ⟨_, _, h⟩ := bind_ok.mp h
    | split at h

theorem Link.address_data {l : Link} {f i near s x} (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data) (h : l.address f i near = .ok x) :
    (∃ t, x = .thing t 0 ∧ t.isLoaderAddress = true) ∨ l.referent f i = .ok x := by
  unfold Link.address at h
  obtain ⟨s', hs', h⟩ := bind_ok.mp h
  cases hs.symm.trans (must_ok hs')
  dsimp only at h
  split at h
  · cases h
    exact .inl ⟨_, rfl, by simp [Options.loaderAddress, Thing.isLoaderAddress, kind]⟩
  rw [ite_eq_right (by rw [kind]; decide)] at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  exact .inr h

/-! ## The tables of the patcher -/

/-- **How the patcher's tables are those of the shared records.** `Resolved` has what a symbol's kind and flags say. -/
structure Records.Reads (r : Records) (x : Selected) (a : Assigned) (l : Link) : Prop where
  object : r.object = x.object
  resolve : r.resolve = x.resolve
  value : r.value = a.value
  address : ∀ t, r.address t.1 t.2 = a.data t
  missing : ∀ t, x.symbol t = some (.missing .data) → (r.symbol t).missing = true ∧ (r.symbol t).undefined = true
  defined : ∀ t h, x.symbol t = some h → (∀ k, h ≠ .missing k) → (r.symbol t).missing = false
  own : ∀ t g s offset, t.1 = x.object g → x.symbol t = some (.data s offset) → (r.symbol t).threadLocal = l.threadLocal (.data g s 0)
  fixed : ∀ t n, x.symbol t = some (.number n) → (r.symbol t).threadLocal = false ∧ (r.symbol t).absolute = true

theorem pieceStart_le (strings : Bool) (b : ByteArray) (offset : Nat) : pieceStart strings b offset ≤ offset := by
  unfold pieceStart
  split
  · exact Nat.zero_le _
  cases found : (List.range (min offset (b.size-1))).reverse.find? fun i => b.get! i == 0 with
  | none => exact Nat.zero_le _
  | some i =>
    have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
    show i+1 ≤ offset
    omega

/-- What a symbol that some file defines stands for. -/
theorem Link.definition_data {l : Link} {f : Nat} {d : Symbol} {o : ObjectFile} {r : Referent} (h : l.definition f d = .ok r) (kind : d.kind = .data) :
    (∃ s p off, r = .thing (.data f s p) off ∧ o.held d = some (.data s (p+off))) ∨ ∃ n, r = .number n ∧ o.held d = some (.number n) := by
  unfold Link.definition at h
  split at h
  case h_5 a _ k def_ => cases h; exact .inr ⟨_, rfl, by simp [ObjectFile.held, def_]⟩
  case h_6 seg offset _ k def_ =>
    obtain ⟨⟨info, bytes, _⟩, _, h⟩ := bind_ok.mp h
    cases h
    refine .inl ⟨seg, _, _, rfl, ?_⟩
    simp only [ObjectFile.held, def_]
    rw [Nat.add_sub_cancel' (pieceStart_le _ _ _)]
  all_goals first | (cases h; done) | simp_all

theorem Link.threadLocal_piece (l : Link) (f s p q : Nat) : l.threadLocal (.data f s p) = l.threadLocal (.data f s q) := rfl

/-- What the shared records leave open about data: that Bald gives its own definitions and names of other modules like any other data that
isn't thread-local, and that a string's segment starts where its first string does. -/
structure OwedData (r : Records) (x : Selected) (a : Assigned) (l : Link) (im : Image) (fields : Nat → Fixup → Prop) : Prop where
  other : ∀ f i s t n, Records.Names fields f i → l.symbol? (f, i) = some s → s.kind = .data → l.referent f i = .ok (.thing t 0) →
    l.undefined f i s (l.options.means s.name) = .ok (.thing t 0) → t.isLoaderAddress = false → r.value (r.at_ f i) = some n →
    (r.symbol (r.at_ f i)).threadLocal = l.threadLocal t ∧ (r.symbol (r.at_ f i)).missing = false
  /-- A movable module only refers to missing data by whole addresses in data. -/
  whole : ∀ f i fx format role, fields f fx → fx.target = .symbol i → field? fx.kind = some (format, role) → l.referent f i = .ok .null →
    r.pic = true → role = .address ∧ format.encoding = .fixed
  strings : ∀ o s n, a.string o s 0 = some n → a.data (o, s) = some n
  /-- What a loader supplies has no number, or is in the list of imports by address. -/
  outside : ∀ f i t offset n s, Records.Names fields f i → l.symbol? (f, i) = some s → s.kind = .data → l.address f i true = .ok (.thing t offset) →
    t.isLoaderAddress = true → r.value (r.at_ f i) = some n → r.dynamic (r.at_ f i) = true ∧ (r.symbol (r.at_ f i)).undefined = true

variable {r : Records} {x : Selected} {a : Assigned} {l : Link} {im : Image} {fields : Nat → Fixup → Prop}

/-- **The address of data.** -/
theorem Records.Reads.addresses (reads : r.Reads x a l) (sel : x.Fits l) (num : a.Fits x l im) (right : Chosen l) (owed : OwedData r x a l im fields)
    {f i near t offset n s} (names : Names fields f i) (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data)
    (at_ : l.address f i near = .ok (.thing t offset)) (no : t.isLoaderAddress = false) (value : r.value (r.at_ f i) = some n) :
    (∀ m, im.at t = some m → n = m+offset) ∧ (r.symbol (r.at_ f i)).threadLocal = l.threadLocal t ∧ (r.symbol (r.at_ f i)).missing = false := by
  have row : r.at_ f i = x.to f i := by unfold Records.at_ Selected.to; rw [reads.resolve, reads.object]
  rcases Link.address_data hs kind at_ with ⟨t', e, yes⟩ | means
  · cases e; rw [no] at yes; cases yes
  refine ⟨fun m hm => ?_, ?_⟩
  · have usual : l.vacated im t = t := by
      unfold Link.vacated
      split
      · dsimp only
        split
        · next v => rw [hm] at v; exact absurd v.2.2.1 nofun
        · rfl
      · rfl
    rw [row, reads.value] at value
    exact num.means f i t offset n m means (by rw [usual]; exact no) value hm
  · rcases sel.leads right hs (by rw [kind]; decide) means with ⟨c, d, o, file, hd, same, def_, one, two⟩ | ⟨_, _, none_⟩
    · rcases Link.definition_data (o := o) def_ (same.trans kind) with ⟨seg, p, off, e, held⟩ | ⟨_, e, _⟩
      · cases e
        rw [← row] at one two
        rw [held] at two
        exact ⟨(reads.own _ _ _ _ one two).trans rfl, reads.defined _ _ two nofun⟩
      · cases e
    · rcases Link.undefined_plain none_ with ⟨t', e, _⟩ | ⟨e, _⟩
      · cases e; exact owed.other f i s t n names hs kind means none_ no value
      · cases e

/-- **A fixed address.** -/
theorem Records.Reads.numbers (reads : r.Reads x a l) (sel : x.Fits l) (num : a.Fits x l im) (right : Chosen l)
    {f i near m n s} (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data)
    (at_ : l.address f i near = .ok (.number m)) (value : r.value (r.at_ f i) = some n) :
    n = m ∧ (r.symbol (r.at_ f i)).threadLocal = false ∧ (r.symbol (r.at_ f i)).missing = false ∧ (r.symbol (r.at_ f i)).absolute = true := by
  have row : r.at_ f i = x.to f i := by unfold Records.at_ Selected.to; rw [reads.resolve, reads.object]
  rcases Link.address_data hs kind at_ with ⟨_, e, _⟩ | means
  · cases e
  refine ⟨num.fixed f i m n means (by rw [← row, ← reads.value]; exact value), ?_⟩
  rcases sel.leads right hs (by rw [kind]; decide) means with ⟨c, d, o, file, hd, same, def_, one, two⟩ | ⟨_, _, none_⟩
  · rcases Link.definition_data (o := o) def_ (same.trans kind) with ⟨_, _, _, e, _⟩ | ⟨_, e, held⟩
    · cases e
    · cases e
      rw [← row, held] at two
      exact ⟨(reads.fixed _ _ two).1, reads.defined _ _ two nofun, (reads.fixed _ _ two).2⟩
  · rcases Link.undefined_plain none_ with ⟨_, e, _⟩ | ⟨e, _⟩ <;> cases e

/-- **Missing data.** -/
theorem Records.Reads.absent (reads : r.Reads x a l) (sel : x.Fits l) (num : a.Fits x l im) (right : Chosen l) (owed : OwedData r x a l im fields)
    {f i near n s fx format role} (mine : fields f fx) (target : fx.target = .symbol i) (known : field? fx.kind = some (format, role))
    (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data) (at_ : l.address f i near = .ok .null) (value : r.value (r.at_ f i) = some n) :
    n = 0 ∧ (r.symbol (r.at_ f i)).missing = true ∧ (r.symbol (r.at_ f i)).undefined = true ∧
      (r.pic = true → role = .address ∧ format.encoding = .fixed) := by
  have row : r.at_ f i = x.to f i := by unfold Records.at_ Selected.to; rw [reads.resolve, reads.object]
  rcases Link.address_data hs kind at_ with ⟨_, e, _⟩ | means
  · cases e
  have zero := num.null f i s n hs kind means (by rw [← row, ← reads.value]; exact value)
  have gone : x.symbol (x.to f i) = some (.missing .data) := by
    rcases sel.leads right hs (by rw [kind]; decide) means with ⟨c, d, o, file, hd, same, def_, one, two⟩ | ⟨shared, unchosen, none_⟩
    · rcases Link.definition_data (o := o) def_ (same.trans kind) with ⟨_, _, _, e, _⟩ | ⟨_, e, held⟩ <;> cases e
    · rcases Link.undefined_plain none_ with ⟨_, e, _⟩ | ⟨_, only⟩
      · cases e
      rcases sel.rest f i s hs (by rw [kind]; decide) shared unchosen with ⟨a, _⟩ | ⟨_, makes⟩
      · rw [a, kind]
      · have name := only makes
        rw [name, kind] at makes
        have : isMade l.options .data "__wasm_init_memory" = false := by
          have none_ : ∀ o : Output, ((match o with
              | .program => madeData
              | .pie => ["__dso_handle", "__wasm_first_page_end", "__data_end", "__rodata_start", "__rodata_end", flagName]
              | .library => ["__dso_handle", "__wasm_first_page_end", flagName]).contains "__wasm_init_memory" ||
              "__wasm_init_memory".startsWith "__start_" || "__wasm_init_memory".startsWith "__stop_") = false := by
            intro o; cases o <;> decide +kernel
          exact none_ _
        simp [Link.makes, this] at makes
  rw [← row] at gone
  obtain ⟨b, c⟩ := reads.missing _ gone
  exact ⟨zero, b, c, owed.whole f i fx format role mine target known means⟩

/-- **The place of a segment.** -/
theorem Records.Reads.places (reads : r.Reads x a l) (num : a.Fits x l im) (owed : OwedData r x a l im fields) {f s n}
    (at_ : im.at (.data f s 0) = some n) : r.address (r.object f) s = some n := by
  rw [reads.object, reads.address (x.object f, s)]
  rw [num.number] at at_
  obtain ⟨⟨info, _, _⟩, _, at_⟩ := Option.bind_eq_some_iff.mp at_
  dsimp only at at_
  by_cases strings : Segment.strings info = true
  · rw [ite_eq_left strings] at at_
    exact owed.strings _ _ _ at_
  · rw [ite_eq_right strings] at at_
    simpa using at_

/-! ### Functions, tables and tags -/

theorem Link.definition_index {l : Link} {f : Nat} {d : Symbol} {r : Referent} (h : l.definition f d = .ok r) (kind : d.kind ≠ .data) : ∃ t, r = .thing t 0 := by
  unfold Link.definition at h
  split at h
  case h_5 k _ => exact absurd k kind
  case h_6 k _ => exact absurd k kind
  all_goals first | (cases h; exact ⟨_, rfl⟩) | (cases h; done)

theorem Link.definition_elsewhere {l : Link} {f : Nat} {d : Symbol} {t : Thing} {offset : Nat} (h : l.definition f d = .ok (.thing t offset)) (kind : d.kind ≠ .data) :
    ∀ g s p, t ≠ .data g s p := by
  unfold Link.definition at h
  split at h
  case h_5 k _ => exact absurd k kind
  case h_6 k _ => exact absurd k kind
  all_goals first | (cases h; nofun) | (cases h; done)

/-- What isn't data has no offset, and its number is the value of its symbol. -/
theorem Records.Reads.number (reads : r.Reads x a l) (sel : x.Fits l) (num : a.Fits x l im) (right : Chosen l) {f i t offset n s}
    (hs : l.symbol? (f, i) = some s) (kind : s.kind ≠ .data) (other : s.kind ≠ .section_) (means : l.referent f i = .ok (.thing t offset))
    (no : t.isLoaderAddress = false) (value : r.value (r.at_ f i) = some n) : im.at t = some n ∨ ∃ name, t = .made name := by
  have row : r.at_ f i = x.to f i := by unfold Records.at_ Selected.to; rw [reads.resolve, reads.object]
  have zero : offset = 0 := by
    rcases sel.leads right hs other means with ⟨c, d, o, file, hd, same, def_, one, two⟩ | ⟨_, _, none_⟩
    · obtain ⟨_, e⟩ := Link.definition_index def_ (by rw [same]; exact kind)
      cases e; rfl
    · rcases Link.undefined_plain none_ with ⟨_, e, _⟩ | ⟨e, _⟩ <;> cases e
      rfl
  cases t with
  | made name => exact .inr ⟨name, rfl⟩
  | _ =>
    have value : a.value (x.to f i) = some n := by rw [← row, ← reads.value]; exact value
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (num.there f i _ offset means no (by simp [value]) (by
      rcases sel.leads right hs other means with ⟨c, d, o, file, hd, same, def_, one, two⟩ | ⟨_, _, none_⟩
      · exact Link.definition_elsewhere def_ (by rw [same]; exact kind)
      · rcases Link.undefined_plain none_ with ⟨_, e, no⟩ | ⟨e, _⟩ <;> cases e
        intro g p q data
        rw [data] at no
        cases no))
    exact .inl (by rw [hm, num.means f i _ offset n m means no value hm, zero]; rfl)

/-- What the shared records leave open about the rest: imports that calls go through, GOT globals, entries of the table, functions that
trap, types, the options, and what the module stores before the program runs. -/
structure Owed (r : Records) (x : Selected) (a : Assigned) (l : Link) (out : Module) (im : Image) (fields : Nat → Fixup → Prop) : Prop
    extends OwedData r x a l im fields where
  movable : r.pic = l.options.movable
  shared : r.shared = l.options.shared
  threads : r.shared = true → r.threads = true
  tlsBase : r.tlsBase = a.threadBase
  tableBase : r.tableBase = a.tableBase
  types : ∀ f fx n t o, fields f fx → fx.target = .type n → r.type (r.object f) n = some t → l.files[f]? = some o →
    typeAt o.module n ≠ none → t < 2^32 ∧ typeAt out t = typeAt o.module n
  small : ∀ f i n, Records.Uses fields f i .func → ((r.call (r.at_ f i)).or (r.value (r.at_ f i))) = some n → n < 2^32
  /-- Calls of a function that a loader may replace go through its import. -/
  through : ∀ f i t n, Records.Uses fields f i .func → l.callee f i = .ok (.thing t 0) → r.call (r.at_ f i) = some n → im.at t = some n
  direct : ∀ f i t offset, Records.Uses fields f i .func → l.referent f i = .ok (.thing t offset) → r.call (r.at_ f i) = none → l.used f i t = t
  /-- A call of the wrong type, or of a missing weak function. -/
  traps : ∀ f i type n, Records.Uses fields f i .func → l.callee f i = .ok (.trap type) →
    ((r.call (r.at_ f i)).or (r.value (r.at_ f i))) = some n → Traps out n type
  /-- Definitions of the linker's own that are called or named. -/
  made : ∀ f i name offset n, l.referent f i = .ok (.thing (.made name) offset) → r.value (r.at_ f i) = some n →
    im.at (.made name) = some n ∨ ∃ s, l.symbol? (f, i) = some s ∧ s.kind = .data
  kinds : ∀ f i, Records.Uses fields f i .func → ∃ s, l.symbol? (f, i) = some s ∧ s.kind = .func
  globals : ∀ f i c n, Records.Uses fields f i .global → ((r.got (r.at_ f i)).or (r.value (r.at_ f i))) = some n →
    l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c → n < 2^32 ∧ c.Holds out im 32 n
  /-- No loader supplies a table. -/
  table : ∀ f i t offset, Records.Uses fields f i .table → l.referent f i = .ok (.thing t offset) → t.isLoaderAddress = false
  /-- Tags that a loader may replace are imported. -/
  tag : ∀ f i t offset, Records.Uses fields f i .tag → l.referent f i = .ok (.thing t offset) → r.dynamic (r.at_ f i) = false → l.used f i t = t
  slots : ∀ f i near t offset n, Records.Addressed fields f i near → l.address f i near = .ok (.thing (.slot t) offset) →
    r.value (r.at_ f i) = some n → offset = 0 ∧ r.stub n = false ∧ ∀ s, r.slot (r.at_ f i) n = some s → im.at (.slot t) = some s
  numbered : ∀ f i near x s, Records.Addressed fields f i near → l.symbol? (f, i) = some s → s.kind = .func → l.address f i near = .ok x →
    x ≠ .null → r.pic = false → r.value (r.at_ f i) = none → (r.symbol (r.at_ f i)).undefined = false
  noSlot : ∀ f i near n s, Records.Addressed fields f i near → l.symbol? (f, i) = some s → s.kind = .func → l.address f i near = .ok .null →
    r.value (r.at_ f i) = some n → r.stub n = false → r.slot (r.at_ f i) n = none
  trapSlots : ∀ f i near type n, Records.Addressed fields f i near → l.address f i near = .ok (.trap type) → r.value (r.at_ f i) = some n →
    if r.stub n then (l.symbol? (f, i)).any Symbol.weak = true
    else ∀ s, r.slot (r.at_ f i) n = some s → 0 < s ∧ r.tableBase ≤ s ∧ s < 2^32 ∧ ∃ j, entryAt out im.table s = some j ∧ Traps out j type
  own : ∀ f i near x, Records.Names fields f i → l.address f i near = .ok x → l.options.movable = false → x ≠ .null →
    (∀ t offset, x = .thing t offset → t.isLoaderAddress = false) → r.dynamic (r.at_ f i) = false
  stores : ∀ f s n info bytes fixups fx c, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups →
    l.claim im f (some n) fx = .ok c → c.at?.isSome = true → ∀ bits v, (field? fx.kind).map (·.1.bits) = some bits → c.Holds out im bits v

variable {out : Module}

/-- **The patcher's tables fit the link** if selection and layout do, and the rest holds. -/
theorem Records.Reads.fits (reads : r.Reads x a l) (sel : x.Fits l) (num : a.Fits x l im) (right : Chosen l) (owed : Owed r x a l out im fields) :
    r.Fits l out im fields where
  movable := owed.movable
  shared := owed.shared
  threads := owed.threads
  tlsBase := owed.tlsBase.trans num.threadBase.symm
  tableBase := owed.tableBase.trans num.tableBase.symm
  types := owed.types
  calls := by
    intro f i c n uses callee run
    refine ⟨owed.small f i n uses run, ?_⟩
    obtain ⟨s, hs, kind⟩ := owed.kinds f i uses
    have full := callee
    unfold Link.callee at callee
    obtain ⟨type, _, callee⟩ := bind_ok.mp callee
    obtain ⟨m, means, callee⟩ := bind_ok.mp callee
    have trap : ∀ type, c = .trap type → Records.Reaches out im n c := fun type e => by
      subst e; exact owed.traps f i type n uses full run
    split at callee
    · next t offset =>
      cases callee
      split
      · next same =>
        rw [ite_eq_left same] at full
        cases call : r.call (r.at_ f i) with
        | some k =>
          rw [call] at run
          cases run
          exact owed.through f i _ _ uses full call
        | none =>
          rw [call] at run
          have value : r.value (r.at_ f i) = some n := run
          rw [owed.direct f i t offset uses means call]
          have no : t.isLoaderAddress = false := by
            cases t with
            | outside module name shape => cases shape <;> first | rfl | simp [Link.typeOf] at same
            | _ => rfl
          rcases reads.number sel num right hs (by rw [kind]; decide) (by rw [kind]; decide) means no value with h | ⟨name, rfl⟩
          · exact h
          · rcases owed.made f i name offset n means value with h | ⟨s', hs', kind'⟩
            · exact h
            · cases hs.symm.trans hs'; rw [kind] at kind'; cases kind'
      · next other => simpa [other] using trap type (by simp [other])
    · cases callee; exact trap type rfl
  globals := owed.globals
  tables := by
    intro f i t offset s n uses hs kind means value
    have same : l.used f i t = t := by
      rcases sel.leads right hs (by rw [kind]; decide) means with ⟨c, d, o, file, hd, k, def_, one, two⟩ | ⟨_, _, none_⟩
      · rw [kind] at k
        unfold Link.definition at def_
        split at def_
        case h_3 => cases def_; simp [Link.used]
        all_goals simp_all
      · rcases Link.undefined_plain none_ with ⟨t', e, out⟩ | ⟨e, _⟩
        · cases e
          cases t <;> first | (simp [Link.used]; done) | cases out
        · cases e
    rw [same]
    rcases reads.number sel num right hs (by rw [kind]; decide) (by rw [kind]; decide) means (owed.table f i t offset uses means) value with h | ⟨name, rfl⟩
    · exact h
    · rcases owed.made f i name offset n means value with h | ⟨s', hs', kind'⟩
      · exact h
      · cases hs.symm.trans hs'; rw [kind] at kind'; cases kind'
  tags := by
    intro f i t n uses tag dynamic value
    unfold Link.tag at tag
    obtain ⟨s, hs, tag⟩ := bind_ok.mp tag
    obtain ⟨_, kind, tag⟩ := bind_ok.mp tag
    obtain ⟨type, _, tag⟩ := bind_ok.mp tag
    obtain ⟨m, means, tag⟩ := bind_ok.mp tag
    have kind : s.kind = .tag := by simpa using require_ok.mp kind
    split at tag
    · next t' offset =>
      obtain ⟨_, same, tag⟩ := bind_ok.mp tag
      cases tag
      have is := owed.tag f i t' offset uses means dynamic
      rw [is] at same ⊢
      have same := require_ok.mp same
      have no : t'.isLoaderAddress = false := by
        cases t' with
        | outside module name shape => cases shape <;> first | rfl | simp [Link.tagType] at same
        | _ => rfl
      rcases reads.number sel num right (must_ok hs) (by rw [kind]; decide) (by rw [kind]; decide) means no value with h | ⟨name, rfl⟩
      · exact h
      · simp [Link.tagType] at same
    · cases tag
  slots := owed.slots
  numbered := owed.numbered
  noSlot := owed.noSlot
  trapSlots := owed.trapSlots
  addresses := fun _ _ _ _ _ _ _ names hs kind at_ no value => reads.addresses sel num right owed.toOwedData names hs kind at_ no value
  numbers := by
    intro f i near m n names at_ value
    obtain ⟨s, hs, rest⟩ := bind_ok.mp (show _ = Except.ok _ from at_)
    have hs := must_ok hs
    refine reads.numbers sel num right hs ?_ at_ value
    dsimp only at rest
    split at rest
    · cases rest
    split at rest
    · next func =>
      obtain ⟨x', means, rest⟩ := bind_ok.mp rest
      have thing : (∃ t, x' = .thing t 0) ∨ x' = .null := by
        rcases sel.leads right hs (by rw [func]; decide) means with ⟨c, d, o, file, hd, k, def_, one, two⟩ | ⟨_, _, none_⟩
        · obtain ⟨t, e⟩ := Link.definition_index def_ (by rw [k, func]; decide)
          exact .inl ⟨t, e⟩
        · rcases Link.undefined_plain none_ with ⟨t', e, _⟩ | ⟨e, _⟩
          · exact .inl ⟨t', e⟩
          · exact .inr e
      rcases thing with ⟨t, rfl⟩ | rfl
      · cases t
        case outside => cases rest
        all_goals
          obtain ⟨c, _, rest⟩ := bind_ok.mp rest
          cases c <;> dsimp only at rest <;> (try split at rest) <;> cases rest
      · cases rest
    · obtain ⟨_, kind, _⟩ := bind_ok.mp rest
      simpa using require_ok.mp kind
  absent := fun _ _ _ _ _ _ _ _ mine target known hs kind at_ value => reads.absent sel num right owed.toOwedData mine target known hs kind at_ value
  outside := owed.outside
  own := owed.own
  places := fun _ _ _ at_ => reads.places num owed.toOwedData at_
  stores := owed.stores

#print axioms Records.Reads.fits

end WasmLink.Meaning
