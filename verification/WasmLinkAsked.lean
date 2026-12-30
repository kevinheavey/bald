import WasmLinkCounted

/-! The numbers of what stays. A linker can give a number to more than the claim keeps, such as a string that nothing uses, whose symbol has an address in
Bald without `--gc-sections`. `Assigned.only` leaves those out. Then what is left to show is that all that stays has a number. See
clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning

open Classical in
/-- The numbers of what `k` keeps. Those of functions, globals, tables, tags and segments stay, as a linker gives them to exactly what it marked. -/
noncomputable def Assigned.only (a : Assigned) (x : Selected) (l : Link) (k : Kept) : Assigned := { a with
  string := fun o s p => if ∃ f, f < l.files.size ∧ x.object f = o ∧ k.things (.data f s p) then a.string o s p else none
  made := fun n => if k.things (.made n) then a.made n else none
  outside := fun m n t => if k.things (.outside m n t) then a.outside m n t else none
  slot := fun t => if k.things (.slot t) then a.slot t else none
  command := fun t => if k.things (.command t) then a.command t else none }

variable {a : Assigned} {w : Walked} {x : Selected} {l : Link} {live : List Nat} {k : Kept}

theorem Link.segment_file {f s : Nat} {y} (h : l.segment? f s = some y) : f < l.files.size := by
  obtain ⟨o, file, _⟩ := Option.bind_eq_some_iff.mp h
  exact (Array.getElem?_eq_some_iff.mp file).1

/-- No number changes. -/
theorem Assigned.only_some {t : Thing} {n : Nat} (h : (a.only x l k).number x l t = some n) : a.number x l t = some n := by
  cases t with
  | data f s p =>
    obtain ⟨⟨info, bytes, fixups⟩, seg, h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨_, seg, ?_⟩
    dsimp only [only] at h ⊢
    by_cases strings : Segment.strings info = true
    · rw [ite_eq_left strings] at h ⊢
      split at h
      · exact h
      · cases h
    · rw [ite_eq_right strings] at h ⊢
      exact h
  | made _ | outside _ _ _ | slot _ | command _ =>
    simp only [number, only] at h ⊢
    split at h
    · exact h
    · cases h
  | _ => exact h

/-- What stays keeps its number. -/
theorem Assigned.only_of {t : Thing} (h : k.things t) :
    (a.only x l k).number x l t = a.number x l t := by
  cases t with
  | data f s p =>
    simp only [number]
    cases seg : l.segment? f s with
    | none => rfl
    | some y =>
      have : ∃ g, g < l.files.size ∧ x.object g = x.object f ∧ k.things (.data g s p) := ⟨f, l.segment_file seg, rfl, h⟩
      simp [only, this]
  | made _ | outside _ _ _ | slot _ | command _ => simp [number, only, h]
  | _ => rfl

/-- **What a linker owes for the numbers of what stays.** -/
structure Assigned.Covers (a : Assigned) (w : Walked) (x : Selected) (l : Link) (k : Kept) : Prop where
  /-- A segment has an address if and only if it is marked, and only those of the link are. -/
  data : ∀ f s, f < l.files.size → ((a.data (x.object f, s)).isSome = true ↔ w.data (x.object f, s))
  there : ∀ f s, w.data (x.object f, s) → (l.segment? f s).isSome = true
  string : ∀ f s p info bytes fixups, l.segment? f s = some (info, bytes, fixups) → Segment.strings info = true → k.things (.data f s p) →
    (a.string (x.object f) s p).isSome = true
  made : ∀ n, k.things (.made n) → (a.made n).isSome = true
  outside : ∀ m n t, k.things (.outside m n t) → (a.outside m n t).isSome = true
  slot : ∀ t, k.things (.slot t) → (a.slot t).isSome = true
  command : ∀ t, k.things (.command t) → (a.command t).isSome = true

/-! ## Places inside a segment -/

/-- A thing is not a place inside a segment, unless that consists of strings. -/
def Link.Starts (l : Link) (t : Thing) : Prop := ∀ f s p, t = .data f s p → ∀ info bytes fixups, l.segment? f s = some (info, bytes, fixups) →
  Segment.strings info = false → p = 0

theorem Link.starts_of_none {t : Thing} (h : t.file? = none) : l.Starts t := by rintro f s p rfl; cases h

theorem Link.definition_starts {f : Nat} {s : Symbol} {t : Thing} {offset : Nat} (h : l.definition f s = .ok (.thing t offset)) : l.Starts t := by
  unfold Link.definition at h
  split at h
  case h_6 seg _ _ _ _ =>
    obtain ⟨⟨info, bytes, fixups⟩, there, h⟩ := bind_ok h
    cases h
    intro f' s' p e info' bytes' fixups' there' plain
    cases e
    have there : l.segment? f seg = some (info, bytes, fixups) := by
      cases e : l.segment? f seg <;> rw [e] at there <;> cases there; rfl
    cases there.symm.trans there'
    simp [pieceStart, plain]
  all_goals first | (cases h; nofun) | (cases h; done)

theorem Link.referent_starts {f i : Nat} {t : Thing} {offset : Nat} (h : l.referent f i = .ok (.thing t offset)) : l.Starts t := by
  unfold Link.referent at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h; exact definition_starts h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact definition_starts h
  · exact starts_of_none (undefined_nowhere h).2

theorem Link.exported_starts {n : String} {t : Thing} {offset : Nat} (h : .thing t offset ∈ l.exported n) : l.Starts t := by
  simp only [Link.exported, List.mem_append, List.mem_flatMap, List.mem_filterMap, Option.mem_toList] at h
  rcases h with (⟨f, _, e, _, h⟩ | h) | h
  · split at h
    · cases h; nofun
    · cases h
  · obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases d : l.definition q.1 s with
    | error => rw [d] at h; cases h
    | ok r => rw [d] at h; cases h; exact definition_starts d
  · split at h
    · cases h
    · obtain ⟨k, _, h⟩ := List.mem_filterMap.mp h
      split at h
      · cases h; nofun
      · cases h

theorem Marks.Asks.starts {k : Marks} {u : Thing} (ask : k.Asks l u) : l.Starts u ∧ ∀ t, u = .slot t ∨ u = .command t → l.Starts t := by
  cases ask with
  | field _ _ _ claim about =>
    obtain ⟨i, _, way⟩ := claim_follows claim about
    rcases way with ⟨none_, slot, command⟩ | ⟨offset, r⟩
    · refine ⟨Link.starts_of_none none_, fun t e => ?_⟩
      rcases e with e | e
      · rcases slot t e with ⟨_, _, _, rfl⟩ | ⟨_, r⟩
        · exact Link.starts_of_none rfl
        · exact Link.referent_starts r
      · exact absurd e (command t)
    · refine ⟨Link.referent_starts r, fun t e => ?_⟩
      have := referent_plain r
      rcases e with rfl | rfl <;> cases this
  | exported _ named _ claim about =>
    have plain := exported_plain named
    rcases exportClaim_thing claim about with rfl | rfl
    · refine ⟨Link.exported_starts named, fun t e => ?_⟩
      rcases e with rfl | rfl <;> cases plain
    · exact ⟨Link.starts_of_none rfl, fun t e => by rcases e with e | e <;> cases e; exact Link.exported_starts named⟩

/-- **Only strings are asked for by a place inside a segment.** -/
theorem Marks.Wants.starts {k : Marks} {t : Thing} (want : k.Wants l t) : l.Starts t := by
  rcases want with h | h | h
  · exact h.starts.1
  · exact h.starts.2 t (.inl rfl)
  · exact h.starts.2 t (.inr rfl)

variable {globals tags : List Row} {globalBase tagBase : Nat} {made : String → Prop}

/-- **Exactly what stays has a number.** This is `Given.kept` of stage `Numbers`. -/
theorem Assigned.Covers.kept (h : a.Covers w x l ((w.marks x l live).kept l made)) (lists : a.Lists w x live globals tags globalBase tagBase)
    (apart : ∀ f g, f < l.files.size → g < l.files.size → x.object f = x.object g → f = g) (t : Thing) :
    ((w.marks x l live).kept l made).things t ↔ ((a.only x l ((w.marks x l live).kept l made)).number x l t).isSome = true := by
  have items : (match t with | .func .. | .global .. | .table .. | .tag .. => True | _ => False) →
      (((w.marks x l live).kept l made).things t ↔ ((a.only x l ((w.marks x l live).kept l made)).number x l t).isSome = true) := by
    intro item
    rw [lists.kept made t item]
    cases t with
    | func | global | table | tag => rfl
    | _ => cases item
  -- A thing that is not of a file: whoever has no number doesn't stay.
  constructor
  · intro stays
    rw [Assigned.only_of stays]
    cases t with
    | data f s p =>
      have ⟨marked, which⟩ := stays
      obtain ⟨⟨info, bytes, fixups⟩, seg⟩ := Option.isSome_iff_exists.mp (h.there f s marked)
      simp only [number, seg, Option.bind_eq_bind, Option.bind_some]
      by_cases strings : Segment.strings info = true
      · rw [ite_eq_left strings]; exact h.string f s p _ _ _ seg strings stays
      · have zero : p = 0 := which.elim id fun want => want.starts f s p rfl _ _ _ seg (by simpa using strings)
        rw [ite_eq_right strings, ite_eq_left zero]
        exact (h.data f s (l.segment_file seg)).mpr marked
    | made n => exact h.made n stays
    | outside m n t => exact h.outside m n t stays
    | slot t => exact h.slot t stays
    | command t => exact h.command t stays
    | _ => exact (lists.kept made _ trivial).mp stays
  · intro some_
    cases t with
    | func | global | table | tag => exact (items trivial).mpr some_
    | data f s p =>
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp some_
      obtain ⟨⟨info, bytes, fixups⟩, seg, hn⟩ := Option.bind_eq_some_iff.mp hn
      dsimp only [only] at hn
      by_cases strings : Segment.strings info = true
      · rw [ite_eq_left strings] at hn
        split at hn
        next yes =>
          obtain ⟨g, lt, same, stays⟩ := yes
          exact apart g f lt (l.segment_file seg) same ▸ stays
        · cases hn
      · rw [ite_eq_right strings] at hn
        split at hn
        next zero => exact ⟨(h.data f s (l.segment_file seg)).mp (by rw [hn]; rfl), .inl zero⟩
        · cases hn
    | made n | outside m n t | slot t | command t =>
      simp only [number, only] at some_
      split at some_
      next yes => exact yes
      · cases some_

#print axioms Assigned.only_some
#print axioms Assigned.Covers.kept
end WasmLink.Meaning
