import WasmLinkMeaningCheck

/-! What `Preserves` says about the ways that a program reaches a function:
an export, a direct call and a call through a table. In each case it is
the definition that symbol resolution chose. The same goes for the tags by
which an exception finds the code that catches it. -/
namespace WasmLink.Meaning
open CoreLink

/-- The parts of a placed function that later results refer to. -/
theorem Preserves.function {l : Link} {out im f i n} (h : Preserves l out im)
    (hn : im.at (.func f i) = some n) : ∃ o g type fixups m body values, l.files[f]? = some o ∧
      defined? o.module isFunc o.module.functions i = some g ∧
      defined? o.module isFunc o.code i = some fixups ∧
      typeAt o.module g.type = some type ∧ Runs out type n m ∧ functionAt out m = some (type, body) ∧
      Same true 0 g.body.toList fixups.toList body values ∧
      ∀ p ∈ values, ∃ c format role, field? p.1.kind = some (format, role) ∧
        l.claim im f none p.1 = .ok c ∧ c.Holds out im format.bits p.2 := by
  obtain ⟨o, g, type, fixups, m, body, ho, _, hg, hx, ht, hr, hb, values, hs, hv⟩ := h.placed _ _ hn
  exact ⟨o, g, type, fixups, m, body, values, ho, hg, hx, ht, hr, hb, hs, fun p hp =>
    have ⟨c, format, role, known, claim, fills⟩ := hv p hp
    ⟨c, format, role, known, claim, fills.1⟩⟩

/-- A claim about a symbol's own number, such as that of a direct call's
callee, gives the number at which its definition is. -/
theorem Preserves.reaches {l : Link} {out im bits value t} (h : Preserves l out im)
    (hc : (Claim.thing t 0).Holds out im bits value) :
    ∃ n, value = n % 2^bits ∧ im.at t = some n ∧ l.Placed out im n t := by
  obtain ⟨n, hn, hv⟩ := hc
  exact ⟨n, by simp only [Int.add_zero] at hv; exact_mod_cast hv, hn, h.placed _ _ hn⟩

/-- A direct call reaches the definition that was chosen for its symbol, so
an equal type is not enough. -/
theorem call_exact {l : Link} {out im f i n t s} {fx : Fixup} (h : Preserves l out im)
    (hn : im.at (.func f i) = some n) (hk : field? fx.kind = some (format, .func))
    (hs : fx.target = .symbol s) (ht : l.callee f s = .ok (.thing t 0)) :
    ∃ input fixups type k body values, Same true 0 input fixups body values ∧
      Runs out type n k ∧ functionAt out k = some (type, body) ∧
      ∀ value, (fx, value) ∈ values →
        ∃ m, value = m % 2^format.bits ∧ im.at t = some m ∧ l.Placed out im m t := by
  obtain ⟨o, g, type, fixups, k, body, values, _, _, _, _, hr, hb, hsame, hv⟩ := h.function hn
  refine ⟨_, _, type, k, body, values, hsame, hr, hb, fun value hm => ?_⟩
  obtain ⟨c, format', role, hf, hc, hh⟩ := hv _ hm
  simp only [hk, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  simp only [Link.claim, hk, must, hs, ht, bind, Except.bind] at hc
  cases hc
  exact h.reaches hh

/-- Code that throws or catches names the tag that was chosen for its symbol,
which has the type that the code expects. -/
theorem tag_exact {l : Link} {out im f i n t s} {fx : Fixup} (h : Preserves l out im)
    (hn : im.at (.func f i) = some n) (hk : field? fx.kind = some (format, .tag))
    (hs : fx.target = .symbol s) (ht : l.tag f s = .ok t) :
    ∃ input fixups type k body values, Same true 0 input fixups body values ∧
      Runs out type n k ∧ functionAt out k = some (type, body) ∧
      ∀ value, (fx, value) ∈ values →
        ∃ m, value = m % 2^format.bits ∧ im.at t = some m ∧ l.Placed out im m t := by
  obtain ⟨o, g, type, fixups, k, body, values, _, _, _, _, hr, hb, hsame, hv⟩ := h.function hn
  refine ⟨_, _, type, k, body, values, hsame, hr, hb, fun value hm => ?_⟩
  obtain ⟨c, format', role, hf, hc, hh⟩ := hv _ hm
  simp only [hk, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  simp only [Link.claim, hk, must, hs, ht, bind, Except.bind, pure, Except.pure] at hc
  cases hc
  exact h.reaches hh

/-- A resolved tag has the type that the file declares for it. -/
theorem tag_type {l : Link} {f i t} (h : l.tag f i = .ok t) :
    ∃ type, l.tagDeclared f i = some type ∧ l.tagType t = some type := by
  unfold Link.tag at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨type, hd, h⟩ := bind_ok.mp h
  obtain ⟨r, _, h⟩ := bind_ok.mp h
  cases r with
  | thing u _ =>
    obtain ⟨_, hu, h⟩ := bind_ok.mp h
    cases h
    exact ⟨type, must_ok hd, require_iff hu⟩
  | _ => cases h

/-- Different tags have different numbers, whether they are defined or
imported. So an exception is caught only by code that means the tag with
which it was thrown. -/
theorem tag_injective {l : Link} {out im t u n} (h : Preserves l out im)
    (ht : im.at t = some n) (hu : im.at u = some n)
    (hx : (l.tagType t).isSome = true) (hy : (l.tagType u).isSome = true) : t = u := by
  have inside : ∀ {f i}, im.at (.tag f i) = some n → (importsOf out isTag)[n]? = none := by
    intro f i hn
    obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := h.placed _ _ hn
    simp only [defined?] at hd
    split at hd
    · cases hd
    · exact Array.getElem?_eq_none (by omega)
  cases t <;> simp only [Link.tagType, Option.isSome_none, Bool.false_eq_true] at hx
  all_goals cases u <;> simp only [Link.tagType, Option.isSome_none, Bool.false_eq_true] at hy
  · exact h.distinct _ _ n .tag ht hu rfl rfl
  · rename_i shape
    cases shape <;> simp only [Option.isSome_none, Bool.false_eq_true] at hy
    obtain ⟨_, hi, _⟩ := h.placed _ _ hu
    simp only [inside ht, reduceCtorEq] at hi
  · rename_i shape _ _
    cases shape <;> simp only [Option.isSome_none, Bool.false_eq_true] at hx
    obtain ⟨_, hi, _⟩ := h.placed _ _ ht
    simp only [inside hu, reduceCtorEq] at hi
  · rename_i a _ _ b
    cases a <;> simp only [Option.isSome_none, Bool.false_eq_true] at hx
    cases b <;> simp only [Option.isSome_none, Bool.false_eq_true] at hy
    obtain ⟨_, hi, rfl, rfl, hs⟩ := h.placed _ _ ht
    obtain ⟨_, hj, rfl, rfl, hs'⟩ := h.placed _ _ hu
    cases hi.symm.trans hj
    cases hs.symm.trans hs'
    rfl

/-- The table entry at a function's address holds that function. The address counts from
`__table_base` if a loader places the module. -/
theorem pointer_exact {l : Link} {out im t p} (h : Preserves l out im)
    (hp : im.at (.slot t) = some p) :
    (0 < p ∨ isMovable out = true) ∧ ∃ n, entryAt out im.table p = some n ∧ im.at t = some n ∧ l.Placed out im n t := by
  obtain ⟨h0, n, hn, he⟩ := h.placed _ _ hp
  exact ⟨h0, n, he, hn, h.placed _ _ hn⟩

/-- The first instruction of code that uses an address through a global gets the address
of the definition that was chosen, or the global that the loader fills in with it. A thread-local in shared
memory has an address in each thread instead, and a loader supplies the bounds of a section with nothing in it (`vacated`). -/
theorem global_exact {l : Link} {out im f i n t s offset} {fx : Fixup} (h : Preserves l out im)
    (hn : im.at (.func f i) = some n) (hk : field? fx.kind = some (format, .global))
    (hs : fx.target = .symbol s) (hd : (l.symbol? (f, s)).any (·.kind != .global) = true)
    (ht : l.address f s = .ok (.thing t offset)) (own : t.isLoaderAddress = false)
    (kept : l.vacated im t = t) (common : ¬ (l.options.shared = true ∧ l.threadLocal t = true)) :
    ∃ input fixups type k body values, Same true 0 input fixups body values ∧
      Runs out type n k ∧ functionAt out k = some (type, body) ∧
      ∀ value, (fx, value) ∈ values →
        ∃ m, im.at t = some m ∧ HoldsAddress out value (addressOf out t m offset) := by
  obtain ⟨o, g, type, fixups, k, body, values, _, _, _, _, hr, hb, hsame, hv⟩ := h.function hn
  refine ⟨_, _, type, k, body, values, hsame, hr, hb, fun value hm => ?_⟩
  obtain ⟨c, format', role, hf, hc, hh⟩ := hv _ hm
  simp only [hk, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨sym, hy, hd⟩ := (Option.any_eq_true _ _).mp hd
  simp only [bne_iff_ne, ne_eq] at hd
  simp only [Link.claim, hk, must, hs, hy, hd, ht, kept, own, common, bind, Except.bind, ite_false, Bool.false_eq_true] at hc
  cases hc
  exact hh

/-- Pointers to different functions differ. -/
theorem pointer_injective {l : Link} {out im t u p} (h : Preserves l out im)
    (ht : im.at (.slot t) = some p) (hu : im.at (.slot u) = some p) : t = u :=
  Thing.slot.inj (h.distinct _ _ p .func ht hu rfl rfl)

/-- Different segments that are not strings share no byte of memory. -/
theorem storage_disjoint {l : Link} {out im t u a b x y} (h : Preserves l out im)
    (ht : im.at t = some a) (hu : im.at u = some b) (htu : t ≠ u)
    (hx : l.span? t a = some x) (hy : l.span? u b = some y) (hs : x.shared = false) (p : Nat) :
    ¬ (x.start ≤ p ∧ p < x.start+x.size ∧ y.start ≤ p ∧ p < y.start+y.size) := by
  have := h.apart t u a b x y ht hu htu hx hy
  simp only [Apart, hs, Bool.false_eq_true, false_and, or_false] at this
  omega

end WasmLink.Meaning
