import WasmLinkClaim
import WasmLinkMeaningProofs

/-! What the claim about whole links implies, for any linker that meets it. `Right` lets a linker choose the numbers of
things, so it might seem that a choice without numbers could make it say nothing. It cannot: `reached_placed` shows that
everything which the required exports lead to has a number in every right module, and so its own body or bytes.
Hence no module is right if the program uses a name that nothing defines (`undefined_refused`). -/
namespace WasmLink.Meaning
open CoreLink

/-- The file and the relocated fields of a function or data segment. -/
def Link.fields? (l : Link) : Thing → Option (Nat × List Fixup)
  | .func f i => do return (f, (← defined? (← l.files[f]?).module isFunc (← l.files[f]?).code i).toList)
  | .data f s _ => do return (f, (← l.segment? f s).2.2)
  | _ => none

/-- Whatever a field is found to claim, it is about `u`. -/
def Link.LeadsTo (l : Link) (f : Nat) (fx : Fixup) (u : Thing) : Prop :=
  ∀ im here c, l.claim im f here fx = .ok c → c.thing? = some u

/-- What a program needs, starting from the exports that the command and the inputs ask for. It says nothing of numbers
or of an output. -/
inductive Link.Needs (l : Link) : Thing → Prop
  | exported {name : String} {t : Thing} {offset : Nat} : name ∈ l.required → l.exported name = [.thing t offset] →
      name ∉ l.options.memoryNames → name ≠ relocator → t.file?.isSome = true → l.Needs t
  | field {t u : Thing} {f : Nat} {fixups : List Fixup} {fx : Fixup} : l.Needs t → l.fields? t = some (f, fixups) → fx ∈ fixups →
      l.LeadsTo f fx u → l.Needs u
  /-- A function whose address is needed. -/
  | slot {t : Thing} : l.Needs (.slot t) → l.Needs t

theorem Same.fields {code start input fixups output values} (h : Same code start input fixups output values) :
    values.map (·.1) = fixups := by
  induction h with
  | rest | room => rfl
  | field _ _ _ _ _ _ ih => simp [ih]

theorem Claim.Holds.placed {out im bits value} {c : Claim} {t : Thing} (h : c.Holds out im bits value) (ht : c.thing? = some t) :
    ∃ n, im.at t = some n := by
  cases c <;> cases ht <;> exact ⟨h.choose, h.choose_spec.1⟩

/-- Each field of a placed thing makes a claim that holds. -/
theorem Preserves.field {l : Link} {out im t n f fixups fx} (h : Preserves l out im) (hn : im.at t = some n)
    (hf : l.fields? t = some (f, fixups)) (hx : fx ∈ fixups) :
    ∃ here c bits value, l.claim im f here fx = .ok c ∧ c.Holds out im bits value := by
  have found : ∀ {code start here input output values}, Same code start input fixups output values →
      (∀ p ∈ values, ∃ c format role, field? p.1.kind = some (format, role) ∧
        l.claim im f (if code then none else some here) p.1 = .ok c ∧ c.Holds out im format.bits p.2) →
      ∃ here c bits value, l.claim im f here fx = .ok c ∧ c.Holds out im bits value := by
    intro _ _ _ _ _ values same claims
    rw [← same.fields] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, format, _, _, hc, hh⟩ := claims p hp
    exact ⟨_, c, format.bits, p.2, hc, hh⟩
  cases t with
  | func g i =>
    obtain ⟨o, _, _, fixups', _, _, values, ho, _, hx', _, _, _, hs, hv⟩ := h.function hn
    simp only [Link.fields?, ho, hx', Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact found (here := 0) hs hv
  | data g s p =>
    obtain ⟨info, bytes, fixups', hs, _, _, _, _, _, values, hsame, hv⟩ := h.placed _ _ hn
    simp only [Link.fields?, hs, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact found hsame fun p hp =>
      have ⟨c, format, role, known, claim, fills⟩ := hv p hp
      ⟨c, format, role, known, claim, fills.1⟩
  | _ => cases hf

/-- A required export leads to its definition. -/
theorem Preserves.export_placed {l : Link} {out im name t offset} (h : Preserves l out im) (hr : name ∈ l.required)
    (he : l.exported name = [.thing t offset]) (hm : name ∉ l.options.memoryNames) (hx : name ≠ relocator)
    (own : t.file?.isSome = true) : ∃ n, im.at t = some n := by
  obtain ⟨e, mem, rfl⟩ := h.required _ hr
  rcases h.exports e mem with ⟨_, _, hn⟩ | ⟨_, hn, _⟩ | ⟨_, _, hn, _⟩ | ⟨c, hc, holds⟩
  · exact absurd hn hm
  · exact absurd hn hx
  · rw [he] at hn; cases hn
  · simp only [Link.exportClaims, he, List.mem_filterMap, List.mem_singleton, exists_eq_left] at hc
    have wrapped : ∀ {u}, c = .thing (.command u) 0 → u = t → ∃ n, im.at t = some n := by
      rintro u rfl rfl
      obtain ⟨n, hn, _⟩ := holds
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨m, hm, _⟩, _⟩ := h.placed _ _ hn
      exact ⟨m, hm⟩
    unfold Link.exportClaim at hc
    cases t <;> simp only [Thing.file?, Option.isSome_none, Bool.false_eq_true] at own
    all_goals
      cases hs : e.space <;> simp only [hs, Option.some.injEq, reduceCtorEq] at hc
      try split at hc
      all_goals first
        | exact wrapped hc.symm rfl
        | (subst hc; exact holds.placed rfl)

/-- Everything that the program needs has a number in a right module, and is there (`Preserves.placed`). -/
theorem Preserves.needs {l : Link} {out im t} (h : Preserves l out im) (need : l.Needs t) : ∃ n, im.at t = some n := by
  induction need with
  | exported hr he hm hx own => exact h.export_placed hr he hm hx own
  | field _ hf hx leads ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨_, _, _, _, hc, hh⟩ := h.field hn hf hx
    exact hh.placed (leads _ _ _ hc)
  | slot _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨_, m, hm, _⟩ := h.placed _ _ hn
    exact ⟨m, hm⟩

/-! ## Undefined names -/

/-- The program needs something with a field that can have no value. -/
def Link.Lacks (l : Link) : Prop :=
  ∃ t f fixups fx, l.Needs t ∧ l.fields? t = some (f, fixups) ∧ fx ∈ fixups ∧ ∀ im here c, l.claim im f here fx ≠ .ok c

theorem Preserves.complete {l : Link} {out im} (h : Preserves l out im) : ¬ l.Lacks := by
  rintro ⟨t, f, fixups, fx, need, hf, hx, none_⟩
  obtain ⟨n, hn⟩ := h.needs need
  obtain ⟨_, _, _, _, hc, _⟩ := h.field hn hf hx
  exact none_ _ _ _ hc

/-- A linker that meets the claim refuses a program that needs what nothing supplies. -/
theorem EquivalentIf.undefined_refused {on excused bald files args j} (h : EquivalentIf on excused bald) (here : on files args)
    (asks : Asks files args j) (lacks : ∀ l, j.Selects l → l.Lacks) : bald files args = none := by
  cases made : bald files args with
  | none => rfl
  | some b =>
    obtain ⟨l, selected, right⟩ := h.right _ _ _ _ here asks made
    obtain ⟨_, _, _, _, kept, _⟩ := right.preserves
    exact absurd (lacks l selected) kept.complete

/-- Nothing defines the name of symbol `i` in file `f`, and nobody is asked to supply it. -/
structure Link.Undefined (l : Link) (f i : Nat) : Prop where
  symbol : ∃ s, l.symbol? (f, i) = some s ∧ s.definition = .undefined ∧ Symbol.weak s = false ∧ Symbol.isLocal s = false ∧
    Symbol.explicit s = false ∧ s.kind = .func ∧ l.chosen[l.options.means s.name]? = none ∧
    l.makes .func (l.options.means s.name) = false ∧ l.supplied[l.options.means s.name]? = none ∧
    l.options.stubs.contains (l.options.means s.name) = false
  fixed : l.options.movable = false ∧ l.options.allowUndefined = false ∧ l.options.dynamic = false

theorem Link.Undefined.referent {l : Link} {f i r} (h : l.Undefined f i) : l.referent f i ≠ .ok r := by
  obtain ⟨⟨s, hs, hd, weak, notLocal, implicit, kind, chosen, made, supplied, stubs⟩, fixed, strict, static⟩ := h
  intro ok
  obtain ⟨o, ho, ok⟩ := bind_ok.mp ok
  obtain ⟨s', hs', ok⟩ := bind_ok.mp ok
  have ho := must_ok ho
  have hs' := must_ok hs'
  have same : s' = s := by simpa [Link.symbol?, ho, hs'] using hs
  subst same
  simp only [notLocal, Bool.false_eq_true, ite_false, chosen] at ok
  unfold Link.undefined at ok
  simp only [kind, made, fixed, supplied, weak, strict, static, stubs, Bool.false_eq_true, false_and, ite_false,
    Bool.false_and, hs, ho] at ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  cases Option.some.inj (must_ok ‹must (some o) _ = _›)
  cases Option.some.inj (must_ok ‹must (some s') _ = _›)
  split at ok
  · obtain ⟨_, refused, _⟩ := bind_ok.mp ok
    simp [require, implicit] at refused
  · simp only [hd] at ok
    obtain ⟨_, refused, _⟩ := bind_ok.mp ok
    cases refused

/-- A call of such a function has no value. -/
theorem Link.Undefined.call {l : Link} {f i} (h : l.Undefined f i) {fx : Fixup} {format} (hk : field? fx.kind = some (format, .func))
    (hs : fx.target = .symbol i) (im here c) : l.claim im f here fx ≠ .ok c := by
  intro hc
  simp only [Link.claim, hk, must, hs, bind, Except.bind] at hc
  cases ho : l.callee f i with
  | error => simp [ho] at hc
  | ok r =>
    obtain ⟨_, _, ho⟩ := bind_ok.mp ho
    obtain ⟨_, hr, _⟩ := bind_ok.mp ho
    exact h.referent hr

/-! ## A call of the wrong function -/

/-- In every right module, the code of each function that the program needs calls the definition that was chosen: at the number
in the field is that function's own body, `callee`, with its fields filled in. A module with another number there, or
another body, is not right. -/
theorem Right.call {s : Settings} {l : Link} {b : ByteArray} (h : Right s l b) {f i g j k : Nat} {fx : Fixup} {format}
    (need : l.Needs (.func f i)) (hk : field? fx.kind = some (format, .func)) (hs : fx.target = .symbol k)
    (ht : l.callee f k = .ok (.thing (.func g j) 0)) :
    ∃ m n input fixups type at_ body values, Tables.decode b = .ok m ∧
      Same true 0 input fixups body values ∧ Runs m type n at_ ∧ functionAt m at_ = some (type, body) ∧
      ∀ value, (fx, value) ∈ values → ∃ c o x type at_ body values fixups, value = c % 2^format.bits ∧ l.files[g]? = some o ∧
        defined? o.module isFunc o.module.functions j = some x ∧ typeAt o.module x.type = some type ∧
        Runs m type c at_ ∧ functionAt m at_ = some (type, body) ∧ Same true 0 x.body.toList fixups body values := by
  obtain ⟨m, im, _, decoded, kept, _⟩ := h.preserves
  obtain ⟨n, hn⟩ := kept.needs need
  obtain ⟨input, fixups, type, at_, body, values, same, runs, there, calls⟩ := call_exact kept hn hk hs ht
  refine ⟨m, n, input, fixups, type, at_, body, values, decoded, same, runs, there, fun value mem => ?_⟩
  obtain ⟨c, hv, hc, _⟩ := calls value mem
  obtain ⟨o, x, type, _, at_, body, values, ho, hx, _, ht, hr, hb, hs, _⟩ := kept.function hc
  exact ⟨c, o, x, type, at_, body, values, _, hv, ho, hx, ht, hr, hb, hs⟩

end WasmLink.Meaning
