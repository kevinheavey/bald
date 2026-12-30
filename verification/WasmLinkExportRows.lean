import WasmLinkExported
import WasmLinkBald

/-! Exports of symbols, from the value that Bald has for each symbol. The numbers are `Assigned`, so this needs nothing of how
layout gives them out. -/
namespace WasmLink.Meaning
open CoreLink

variable {l : Link} {m : Module} {im : Image} {name : String} {a : Assigned} {x : Selected}

/-- A referent that a symbol of this kind can have. -/
def Suits (o : Options) (k : SymbolKind) : Referent → Prop
  | .thing (.func ..) offset => k = .func ∧ offset = 0
  | .thing (.global ..) offset => k = .global ∧ offset = 0
  | .thing (.table ..) offset => k = .table ∧ offset = 0
  | .thing (.tag ..) offset => k = .tag ∧ offset = 0
  | .thing (.data ..) _ => k = .data
  | .number _ => k = .data
  | .thing (.made n) offset => isMade o k n = true ∧ offset = 0
  | _ => True

private theorem definition_suits {f : Nat} {s : Symbol} {r : Referent} (h : l.definition f s = .ok r) : Suits l.options s.kind r := by
  unfold Link.definition at h
  split at h
  case h_1 k _ => cases h; exact ⟨k, rfl⟩
  case h_2 k _ => cases h; exact ⟨k, rfl⟩
  case h_3 k _ => cases h; exact ⟨k, rfl⟩
  case h_4 k _ => cases h; exact ⟨k, rfl⟩
  case h_5 k _ => cases h; exact k
  case h_6 k _ => obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h; exact k
  all_goals cases h

private theorem loaded_suits {f i : Nat} {s : Symbol} {r : Referent} (h : (do
      if s.kind = .func then
        return .thing (.outside "env" name (.func (← must (l.missingType f i name) s!"unsupported type of {s.name}"))) 0
      return .thing (l.options.loaderAddress s.kind name) 0 : Result Referent) = .ok r) : Suits l.options s.kind r := by
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    cases h; trivial
  · cases h
    unfold Options.loaderAddress
    trivial

private theorem undefined_suits {f i : Nat} {s : Symbol} {r : Referent} (h : l.undefined f i s name = .ok r) : Suits l.options s.kind r := by
  unfold Link.undefined at h
  dsimp only at h
  split at h
  · rename_i made
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    cases h
    have := made.1
    simp only [Link.makes, Bool.and_eq_true] at this
    exact ⟨this.1.1, rfl⟩
  repeat' split at h
  all_goals first
    | exact loaded_suits h
    | (cases h; done)
    | (cases h; trivial)
    | (obtain ⟨_, _, h⟩ := bind_ok.mp h; first | exact loaded_suits h | (cases h; trivial) | skip)
  all_goals first
  | (cases h; trivial)
  | obtain ⟨_, _, h⟩ := bind_ok.mp h
    repeat' split at h
    all_goals first
      | exact loaded_suits h
      | (cases h; trivial)
      | (obtain ⟨_, _, h⟩ := bind_ok.mp h
         first
         | (cases h; done)
         | (cases h; trivial)
         | (obtain ⟨_, _, h⟩ := bind_ok.mp h; cases h; trivial))

theorem referent_suits {f i : Nat} {s : Symbol} {r : Referent} (hs : l.symbol? (f, i) = some s) (h : l.referent f i = .ok r) :
    Suits l.options s.kind r := by
  unfold Link.referent at h
  obtain ⟨o, file, h⟩ := bind_ok.mp h
  obtain ⟨s', sym, h⟩ := bind_ok.mp h
  have : s' = s := by simpa [Link.symbol?, must_ok file, must_ok sym] using hs
  subst this
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok.mp h
    exact definition_suits h
  split at h
  · obtain ⟨d, _, h⟩ := bind_ok.mp h
    obtain ⟨_, same, h⟩ := bind_ok.mp h
    exact (require_iff same) ▸ definition_suits h
  · exact undefined_suits h

/-- Names are exported for what files or the linker define. -/
theorem exported_form {r : Referent} (h : r ∈ l.exported name) : match r with
    | .thing (.outside ..) _ | .thing (.slot _) _ | .thing (.command _) _ | .null | .trap _ => False
    | .thing (.made n) _ => n = name
    | _ => True := by
  simp only [Link.exported, List.mem_append, List.mem_flatMap, List.mem_filterMap, Option.mem_toList] at h
  rcases h with (⟨f, _, e, _, h⟩ | h) | h
  · split at h
    · cases h; trivial
    · cases h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases d : l.definition q.1 s with
    | error => rw [d] at h; cases h
    | ok r' =>
      rw [d] at h
      cases h
      unfold Link.definition at d
      split at d
      case h_6 => obtain ⟨_, _, d⟩ := bind_ok.mp d; cases d; trivial
      all_goals cases d; try trivial
  · split at h
    · cases h
    · obtain ⟨k, _, h⟩ := List.mem_filterMap.mp h
      split at h
      · cases h; rfl
      · cases h

/-- What a row of the export section says of a symbol with this kind and value. `wrapper` runs constructors around a function. -/
inductive Refers (m : Module) (base : Nat) (thread : Bool) (value : Nat) (wrapper : Option Nat) : SymbolKind → Space → Nat → Prop
  | func : Refers m base thread value wrapper .func .func (wrapper.getD value)
  | global : Refers m base thread value wrapper .global .global value
  | table : Refers m base thread value wrapper .table .table value
  | tag : Refers m base thread value wrapper .tag .tag value
  | data {n} : StartsAt m n (if thread then (value+(2^64-base))%2^64 else value) false → Refers m base thread value wrapper .data .global n

/-- No name of the linker's own is both an address and a global. -/
theorem made_apart {o : Options} {n : String} (h : isMade o .data n = true) : isMade o .global n = false := by
  cases g : isMade o .global n with
  | false => rfl
  | true =>
    exfalso
    have mem : n ∈ Meaning.madeGlobals := by
      simp only [isMade, Options.madeGlobals] at g
      split at g
      · simp at g
        rcases g with rfl | rfl | rfl <;> decide
      · simpa using g
    simp only [isMade, Options.madeData] at h
    simp only [Meaning.madeGlobals, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases e : o.output <;> rw [e] at h <;> revert h <;> decide +kernel

/-- **The export of a symbol is what the inputs mean by its name.** `value` is what Bald has for the symbol that stands for
`(f, i)`, and `wrapper` the function that runs constructors around it. -/
theorem refers_meant (fits : a.Fits x l im) {f i value n : Nat} {s : Symbol} {r : Referent} {wrapper : Option Nat} {thread wraps : Bool}
    {space : Space} (hs : l.symbol? (f, i) = some s) (means : l.referent f i = .ok r) (named : r ∈ l.exported name)
    (hv : a.value (x.to f i) = some value) (row : Refers m im.threadBase thread value wrapper s.kind space n) (small : n < 2^32)
    (commands : ∀ g j, r = .thing (.func g j) 0 → wrapper = if wraps then im.at (.command (.func g j)) else none)
    (wrapped : ∀ g j, r = .thing (.func g j) 0 → wraps = true → (im.at (.command (.func g j))).isSome = true)
    (ownFunction : ∀ n, r = .thing (.made n) 0 → wrapper = none)
    (threads : ∀ t offset, r = .thing t offset → s.kind = .data → thread = l.threadLocal t) (fixed : ∀ n, r = .number n → thread = false)
    (above : thread = true → im.threadBase ≤ value ∧ value < 2^64) (runs : ∀ n v, StartsAt m n v false → HoldsAddress m n ⟨.fixed, v⟩)
    (placed : ∀ g s p offset, r = .thing (.data g s p) offset → (im.at (.data g s p)).isSome = true)
    (home : ∀ n, r = .thing (.made n) 0 → (l.vacated im (.made n)).isLoaderAddress = false) : Meant l m im wraps ⟨name, space, n⟩ := by
  have suits := referent_suits hs means
  have at_ : ∀ {t offset}, r = .thing t offset → (l.vacated im t).isLoaderAddress = false → ∃ n, im.at t = some n ∧ value = n+offset := by
    rintro t offset rfl there
    have some_ : (im.at t).isSome = true := by
      by_cases data : ∃ g s p, t = .data g s p
      · obtain ⟨g, s, p, rfl⟩ := data; exact placed g s p offset rfl
      · exact fits.there f i t offset means there (by simp [hv]) fun g s p e => data ⟨g, s, p, e⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp some_
    exact ⟨n, hn, fits.means f i t offset value n means there hv hn⟩
  generalize kind : s.kind = k at row suits
  match r, suits with
  | .thing (.func g j) offset, ⟨e, z⟩ =>
    subst e z
    cases row
    obtain ⟨n, hn, e⟩ := at_ rfl rfl
    refine meant_func named ?_ small
    rw [commands g j rfl]
    cases wraps with
    | false => simpa [e] using hn
    | true =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (wrapped g j rfl rfl)
      simp [hc]
  | .thing (.global g j) offset, ⟨e, z⟩ =>
    subst e z
    cases row
    obtain ⟨n, hn, e⟩ := at_ rfl rfl
    exact meant_global named (by simpa [e] using hn) small
  | .thing (.table g j) offset, ⟨e, z⟩ =>
    subst e z
    cases row
    obtain ⟨n, hn, e⟩ := at_ rfl rfl
    exact meant_table named (by simpa [e] using hn) small
  | .thing (.tag g j) offset, ⟨e, z⟩ =>
    subst e z
    cases row
    obtain ⟨n, hn, e⟩ := at_ rfl rfl
    exact meant_tag named (by simpa [e] using hn) small
  | .thing (.data g j p) offset, e =>
    subst e
    cases row with
    | data starts =>
      obtain ⟨n, hn, e⟩ := at_ rfl rfl
      have is := threads _ _ rfl kind
      cases own : l.threadLocal (.data g j p) with
      | false =>
        rw [is, own] at starts
        exact meant_data named hn own (by simpa [e] using starts)
      | true =>
        obtain ⟨low, high⟩ := above (is.trans own)
        rw [is, own] at starts
        have : (value+(2^64-im.threadBase))%2^64 = n+offset-im.threadBase := by omega
        exact meant_thread named hn own (by omega) (by simpa [this] using starts)
  | .number v, e =>
    subst e
    cases row with
    | data starts =>
      cases fits.fixed f i v value means hv
      rw [fixed _ rfl] at starts
      exact meant_number named (runs _ _ (by simpa using starts))
  | .thing (.made n) offset, ⟨is, z⟩ =>
    subst z
    obtain rfl : n = name := exported_form named
    obtain ⟨v, hv, e⟩ := at_ rfl (home n rfl)
    have own : l.threadLocal (.made n) = false := rfl
    cases row with
    | func =>
      rw [ownFunction n rfl] at small ⊢
      exact meant_made_func named is (by simpa [e] using hv) small
    | global => exact meant_made_global named is (by simpa [e] using hv) small
    | table => exact meant_made_table named is (by simpa [e] using hv) small
    | tag => simp [isMade] at is
    | data starts =>
      rw [threads _ _ rfl kind, own] at starts
      exact meant_of (c := .pointer (.made n) 0) named (by simp [Link.exportClaim, made_apart is, is]) ⟨v, hv, by simpa [e] using starts⟩
  | .thing (.outside ..) _, _ | .thing (.slot _) _, _ | .thing (.command _) _, _ | .null, _ | .trap _, _ =>
    exact absurd (exported_form named) id

#print axioms refers_meant

end WasmLink.Meaning
