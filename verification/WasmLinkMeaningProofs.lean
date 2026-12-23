import WasmLinkMeaningCheck

/-! What `Preserves` says about the ways that a program reaches a function:
an export, a direct call and a call through a table. In each case it is
the definition that symbol resolution chose. -/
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
        l.claim im f 0 p.1 = .ok c ∧ c.Holds out im format.bits p.2 := by
  obtain ⟨o, g, type, fixups, m, body, ho, _, hg, hx, ht, hr, hb, values, hs, hv⟩ := h.placed _ _ hn
  exact ⟨o, g, type, fixups, m, body, values, ho, hg, hx, ht, hr, hb, hs, hv⟩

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

/-- The table entry at a function's address holds that function. -/
theorem pointer_exact {l : Link} {out im t p} (h : Preserves l out im)
    (hp : im.at (.slot t) = some p) :
    0 < p ∧ ∃ n, entryAt out im.table p = some n ∧ im.at t = some n ∧ l.Placed out im n t := by
  obtain ⟨h0, n, hn, he⟩ := h.placed _ _ hp
  exact ⟨h0, n, he, hn, h.placed _ _ hn⟩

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
