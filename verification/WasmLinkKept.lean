import WasmLinkStages

/-! What it takes that a linker keeps everything a module needs (`Keeps`), in terms of what its garbage collector marks. See
clanker-docs/wasm-link-claim.md.

A collector marks functions, globals, tables, tags and data segments of files. `Marks` has just that. The claim also gives numbers to
things that come from no file, such as the table entry of a function or an import. `Marks.kept` adds those that a field or an export asks
for. `Marks.Closed` says what the marks owe: a marked thing's fields lead only to marked things, and so do the required exports. It
mentions no type of relocation, only the definition that each symbol has (`Link.referent`). `Closed.keeps` proves the stage from it. -/
namespace WasmLink.Meaning
open CoreLink

/-- What the collector of a linker has marked, by file of the link. Indices count imports, as those of `Thing` do. -/
structure Marks where
  func : Nat → Nat → Prop
  global : Nat → Nat → Prop
  table : Nat → Nat → Prop
  tag : Nat → Nat → Prop
  segment : Nat → Nat → Prop
  /-- The files whose constructors stay. -/
  live : List Nat

/-- Whether the marks say that a thing stays. They only speak of definitions in files. -/
def Marks.has (k : Marks) : Thing → Prop
  | .func f i => k.func f i
  | .global f i => k.global f i
  | .table f i => k.table f i
  | .tag f i => k.tag f i
  | .data f s _ => k.segment f s
  | _ => True

open Classical in
/-- `has`, as a value. -/
noncomputable def Marks.holds (k : Marks) (t : Thing) : Bool := decide (k.has t)

/-- A field of a marked thing, or a required export, asks for `u`. -/
inductive Marks.Asks (l : Link) (k : Marks) (u : Thing) : Prop
  | field {t f fixups fx im here c} : k.has t → l.fields? t = some (f, fixups) → fx ∈ fixups → l.claim im f here fx = .ok c →
      c.thing? = some u → Asks l k u
  | exported {name space t offset c} : name ∈ l.required → .thing t offset ∈ l.exported name → k.has t →
      l.exportClaim (l.wrapsCommands k.live k.holds) space (.thing t offset) = some c → c.thing? = some u → Asks l k u

/-- Whether something asks for a thing, its address, or the wrapper that a host calls it through. -/
def Marks.Wants (l : Link) (k : Marks) (t : Thing) : Prop := k.Asks l t ∨ k.Asks l (.slot t) ∨ k.Asks l (.command t)

/-- What stays in the module: all that is marked, and what this asks for besides. A segment of strings is placed string by string, so
of those the strings that something asks for stay, and the first. `made` has names of the linker's own that only startup needs. -/
def Marks.kept (l : Link) (k : Marks) (made : String → Prop) : Kept where
  things t := k.has t ∧ match t with
    | .func .. | .global .. | .table .. | .tag .. => True
    | .data _ _ p => p = 0 ∨ k.Wants l t
    | .made name => made name ∨ k.Wants l t
    | .outside .. => k.Wants l t
    | .slot _ | .command _ => k.Asks l t
  live := k.live

/-- **What a collector owes.** -/
structure Marks.Closed (l : Link) (k : Marks) : Prop where
  direct : ∀ f ∈ l.direct, f ∈ k.live
  /-- A file with anything marked runs its constructors. -/
  live : ∀ t f, k.has t → t.file? = some f → f ∈ k.live
  /-- Each symbol that a marked function or segment uses is defined by something marked, or by no file. A call with the wrong type
  uses nothing, since it traps. -/
  leads : ∀ t f fixups fx i u offset im here c, k.has t → l.fields? t = some (f, fixups) → fx ∈ fixups → fx.target = .symbol i →
    l.referent f i = .ok (.thing u offset) → l.claim im f here fx = .ok c → c.thing? = some u ∨ c.thing? = some (.slot u) → k.has u
  /-- And has a meaning. This is about undefined names and names used in two ways, for which linkers have errors. -/
  means : ∀ t f fixups fx, k.has t → l.fields? t = some (f, fixups) → fx ∈ fixups → ∃ im here c, l.claim im f here fx = .ok c
  exports : ∀ name ∈ l.required, name ∈ l.options.memoryNames ∨ name = relocator ∨ l.exported name = [] ∨
    ∃ space, ∃ r ∈ l.exported name, ∃ c, l.exportClaim (l.wrapsCommands k.live k.holds) space r = some c ∧
      ∀ u offset, r = .thing u offset → k.has u

/-- What a claim about a symbol is about: its definition, the table entry of that, or something that no file defines. -/
def Follows (l : Link) (f i : Nat) (u : Thing) : Prop :=
  u.file? = none ∧ (∀ t, u = .slot t → (∃ m n s, t = .outside m n s) ∨ ∃ offset, l.referent f i = .ok (.thing t offset)) ∧
      (∀ t, u ≠ .command t) ∨
    ∃ offset, l.referent f i = .ok (.thing u offset)

theorem Link.used_cases (l : Link) (f i : Nat) (t : Thing) : l.used f i t = t ∨ ∃ m n s, l.used f i t = .outside m n s := by
  unfold Link.used
  dsimp only
  split
  · split
    · exact .inr ⟨_, _, _, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem Follows.outside {l : Link} {f i m n s} : Follows l f i (.outside m n s) := .inl ⟨rfl, nofun, nofun⟩

theorem Follows.used {l : Link} {f i t offset} (h : l.referent f i = .ok (.thing t offset)) : Follows l f i (l.used f i t) := by
  rcases l.used_cases f i t with e | ⟨_, _, _, e⟩ <;> rw [e]
  · exact .inr ⟨_, h⟩
  · exact .outside

theorem Follows.slot {l : Link} {f i t offset} (h : l.referent f i = .ok (.thing t offset)) :
    Follows l f i (.slot (l.used f i t)) := by
  refine .inl ⟨rfl, fun u e => ?_, nofun⟩
  cases e
  rcases l.used_cases f i t with e | ⟨_, _, _, e⟩ <;> rw [e]
  · exact .inr ⟨_, h⟩
  · exact .inl ⟨_, _, _, rfl⟩

theorem bind_ok {α β : Type} {x : Result α} {g : α → Result β} {y : β} (h : (x >>= g) = .ok y) : ∃ a, x = .ok a ∧ g a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem callee_follows {l : Link} {f i t offset} (h : l.callee f i = .ok (.thing t offset)) : Follows l f i t := by
  unfold Link.callee at h
  obtain ⟨type, _, h⟩ := bind_ok h
  obtain ⟨r, hr, h⟩ := bind_ok h
  split at h
  · split at h <;> cases h
    exact .used hr
  · cases h

theorem address_follows {l : Link} {f i near t offset} (h : l.address f i near = .ok (.thing t offset)) : Follows l f i t := by
  unfold Link.address at h
  obtain ⟨s, _, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h; exact .outside
  split at h
  · obtain ⟨r, hr, h⟩ := bind_ok h
    split at h
    · cases h
      split
      · exact .outside
      · exact .inl ⟨rfl, fun _ e => by cases e; exact .inl ⟨_, _, _, rfl⟩, nofun⟩
    · obtain ⟨c, _, h⟩ := bind_ok h
      split at h
      · split at h <;> cases h
        exact .slot hr
      · cases h; exact .slot hr
    · cases h; exact .inr ⟨_, hr⟩
  · obtain ⟨_, _, h⟩ := bind_ok h
    exact .inr ⟨_, h⟩

theorem Follows.vacated {l : Link} {f i t} {im : Image} (h : Follows l f i t) : Follows l f i (l.vacated im t) := by
  unfold Link.vacated
  split
  · dsimp only
    split
    · exact .outside
    · exact h
  · exact h

/-- Whatever a field claims, it is about what its symbol means. -/
theorem claim_follows {l : Link} {im f here fx c u} (h : l.claim im f here fx = .ok c) (hu : c.thing? = some u) :
    ∃ i, fx.target = .symbol i ∧ Follows l f i u := by
  unfold Link.claim at h
  obtain ⟨⟨format, role⟩, _, h⟩ := bind_ok h
  have named : ∀ {i kind}, Link.claim.named l f i kind = .ok c → Follows l f i u := by
    intro i kind h
    unfold Link.claim.named at h
    obtain ⟨s, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨r, hr, h⟩ := bind_ok h
    split at h <;> cases h
    cases hu; exact .used hr
  have pointer : ∀ {role i kind base near}, Link.claim.pointer l im f here fx role i kind base near = .ok c → Follows l f i u := by
    intro role i kind base near h
    unfold Link.claim.pointer at h
    obtain ⟨s, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨r, hr, h⟩ := bind_ok h
    have constant : ∀ n, (Link.claim.constant l here fx n).thing? = none := by
      intro n; unfold Link.claim.constant; split
      · split <;> rfl
      · rfl
    split at h
    · have way := address_follows hr
      rename_i t offset
      have rest : ∀ {b : Bool} {m₁ m₂ : String} {n₁ n₂ : Int}, (if b then pure (Claim.thing t n₁) else do
          require (l.threadLocal t || role != .fromThread) m₁
          require (!l.threadLocal t || role != .fromHere) m₂
          pure (Claim.thing t n₂) : Result Claim) = .ok c → Follows l f i u := by
        intro b m₁ m₂ n₁ n₂ h
        split at h
        · cases h; cases hu; exact way
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          cases h; cases hu; exact way
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok h
        exact rest h
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok h
          cases h; cases hu; exact way.vacated
        · exact rest h
    · obtain ⟨_, _, h⟩ := bind_ok h
      cases h; rw [constant] at hu; cases hu
    · obtain ⟨_, _, h⟩ := bind_ok h
      cases h; cases hu
    · split at h
      · cases h; rw [constant] at hu; cases hu
      · obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        cases h; cases hu
  dsimp only at h
  split at h
  · obtain ⟨o, _, h⟩ := bind_ok h
    obtain ⟨t, _, h⟩ := bind_ok h
    cases h; cases hu
  · cases h
  · cases h
  · rename_i i target _
    refine ⟨i, target, ?_⟩
    obtain ⟨r, hr, h⟩ := bind_ok h
    split at h <;> cases h <;> cases hu
    exact callee_follows hr
  · rename_i i target _
    refine ⟨i, target, ?_⟩
    obtain ⟨s, _, h⟩ := bind_ok h
    split at h
    · exact named h
    obtain ⟨r, hr, h⟩ := bind_ok h
    split at h
    · have way := (address_follows hr).vacated (im := im)
      cases h
      split at hu
      · cases hu; exact way
      · split at hu <;> cases hu <;> exact way
    · cases h; cases hu
    · cases h; cases hu
    · obtain ⟨_, _, h⟩ := bind_ok h
      cases h; cases hu
  · rename_i i target _; exact ⟨i, target, named h⟩
  · rename_i i target _
    refine ⟨i, target, ?_⟩
    obtain ⟨t, ht, h⟩ := bind_ok h
    cases h; cases hu
    unfold Link.tag at ht
    obtain ⟨_, _, ht⟩ := bind_ok ht
    obtain ⟨_, _, ht⟩ := bind_ok ht
    obtain ⟨_, _, ht⟩ := bind_ok ht
    obtain ⟨r, hr, ht⟩ := bind_ok ht
    split at ht
    · obtain ⟨_, _, ht⟩ := bind_ok ht
      cases ht; exact .used hr
    · cases ht
  · rename_i i target _; exact ⟨i, target, pointer h⟩
  · rename_i i target _; exact ⟨i, target, pointer h⟩
  · rename_i i target _; exact ⟨i, target, pointer h⟩
  · rename_i i target _; exact ⟨i, target, pointer h⟩
  · rename_i i target _; exact ⟨i, target, pointer h⟩
  · rename_i i target _
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨i, target, pointer h⟩

/-- Neither a table entry nor a wrapper, which only stand for other things. -/
def Thing.plain : Thing → Prop
  | .slot _ | .command _ => False
  | _ => True

theorem definition_file {l : Link} {f s t offset} (h : l.definition f s = .ok (.thing t offset)) : t.file?.isSome = true := by
  unfold Link.definition at h
  split at h
  case h_6 =>
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h; rfl
  all_goals cases h
  all_goals rfl

theorem Thing.plain_of_file {t : Thing} (h : t.file?.isSome = true) : t.plain := by cases t <;> first | trivial | cases h

theorem loader_plain {o : Options} {kind name} : (o.loaderAddress kind name).plain := trivial

/-- What no input defines comes from no file. -/
theorem undefined_nowhere {l : Link} {f i s name t offset} (h : l.undefined f i s name = .ok (.thing t offset)) : t.plain ∧ t.file? = none := by
  have load : ∀ {t offset}, (do
      if s.kind = .func then
        return .thing (.outside "env" name (.func (← must (l.missingType f i name) s!"unsupported type of {s.name}"))) 0
      return .thing (l.options.loaderAddress s.kind name) 0 : Result Referent) = .ok (.thing t offset) → t.plain ∧ t.file? = none := by
    intro t offset h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok h
      cases h; exact ⟨trivial, rfl⟩
    · cases h; exact ⟨trivial, rfl⟩
  unfold Link.undefined at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    cases h; exact ⟨trivial, rfl⟩
  split at h
  · cases h; exact ⟨trivial, rfl⟩
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    exact load h
  split at h
  · split at h
    · exact load h
    · cases h
  obtain ⟨o, _, h⟩ := bind_ok h
  obtain ⟨s', _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h; exact ⟨trivial, rfl⟩
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h; exact ⟨trivial, rfl⟩
  split at h
  · exact load h
  · obtain ⟨_, _, h⟩ := bind_ok h
    cases h

theorem referent_plain {l : Link} {f i t offset} (h : l.referent f i = .ok (.thing t offset)) : t.plain := by
  unfold Link.referent at h
  obtain ⟨o, _, h⟩ := bind_ok h
  obtain ⟨s, _, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    exact Thing.plain_of_file (definition_file h)
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact Thing.plain_of_file (definition_file h)
  · exact (undefined_nowhere h).1

theorem exported_plain {l : Link} {name t offset} (h : .thing t offset ∈ l.exported name) : t.plain := by
  unfold Link.exported at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
    split at h <;> cases h
    trivial
  · rw [Option.mem_toList, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases e : l.definition _ s with
    | error => rw [e] at h; cases h
    | ok r => rw [e] at h; cases h; exact Thing.plain_of_file (definition_file e)
  · split at h
    · cases h
    · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
      split at h <;> cases h
      trivial

theorem exportClaim_thing {l : Link} {wraps space t offset c u} (h : l.exportClaim wraps space (.thing t offset) = some c)
    (hu : c.thing? = some u) : u = t ∨ u = .command t := by
  unfold Link.exportClaim at h
  dsimp only at h
  split at h
  · cases h; cases hu; split <;> simp
  all_goals first
    | cases h; cases hu; exact .inl rfl
    | cases h; split at hu <;> cases hu <;> exact .inl rfl
    | (repeat' split at h) <;> cases h <;> cases hu <;> exact .inl rfl
    | cases h

variable {l : Link} {k : Marks}

theorem Marks.has_of_none {t : Thing} (h : t.file? = none) : k.has t := by cases t <;> first | trivial | cases h

/-- What something asks for is marked, and so is a function whose address it asks for. -/
theorem Marks.Closed.asked (h : k.Closed l) {u : Thing} (ask : k.Asks l u) :
    k.has u ∧ ∀ t, u = .slot t ∨ u = .command t → k.has t ∧ t.plain := by
  cases ask with
  | field marked fields mem claim about =>
    obtain ⟨i, target, way⟩ := claim_follows claim about
    rcases way with ⟨none, slot, command⟩ | ⟨offset, r⟩
    · refine ⟨has_of_none none, fun t e => ?_⟩
      rcases e with e | e
      · rcases slot t e with ⟨_, _, _, rfl⟩ | ⟨_, r⟩
        · exact ⟨trivial, trivial⟩
        · exact ⟨h.leads _ _ _ _ _ _ _ _ _ _ marked fields mem target r claim (.inr (e ▸ about)), referent_plain r⟩
      · exact absurd e (command t)
    · refine ⟨h.leads _ _ _ _ _ _ _ _ _ _ marked fields mem target r claim (.inl about), fun t e => ?_⟩
      have := referent_plain r
      rcases e with rfl | rfl <;> cases this
  | exported _ named marked claim about =>
    have plain := exported_plain named
    rcases exportClaim_thing claim about with rfl | rfl
    · refine ⟨marked, fun t e => ?_⟩
      rcases e with rfl | rfl <;> cases plain
    · exact ⟨trivial, fun t e => by rcases e with e | e <;> cases e; exact ⟨marked, plain⟩⟩

/-- Anything marked that something wants stays. -/
theorem Marks.stays {made : String → Prop} {t : Thing} (marked : k.has t) (plain : t.plain) (want : k.Wants l t) :
    (k.kept l made).things t := by
  refine ⟨marked, ?_⟩
  cases t with
  | data | made => exact .inr want
  | outside => exact want
  | slot | command => cases plain
  | _ => trivial

theorem Marks.Closed.stays (h : k.Closed l) {made : String → Prop} {u : Thing} (ask : k.Asks l u) : (k.kept l made).things u := by
  cases u with
  | slot | command => exact ⟨trivial, ask⟩
  | _ => exact Marks.stays (h.asked ask).1 trivial (.inl ask)

/-- What `Marks.kept` adds changes nothing about constructors. -/
theorem Marks.wraps (l : Link) (k : Marks) (made : String → Prop) :
    l.wrapsCommands (k.kept l made).live (k.kept l made).has = l.wrapsCommands k.live k.holds := by
  have : l.runs k.live (k.kept l made).has = l.runs k.live k.holds := by
    funext r
    unfold Link.runs
    split
    · congr 1
      simp only [Kept.has, Marks.holds, decide_eq_decide]
      exact and_iff_left trivial
    · rfl
  unfold Link.wrapsCommands Link.running
  rw [show (k.kept l made).live = k.live from rfl, this]

/-- **The stage of liveness**, for a collector whose marks are closed. -/
theorem Marks.Closed.keeps (h : k.Closed l) (made : String → Prop) : Keeps l (k.kept l made) where
  direct := h.direct
  live t f ht hf := h.live t f ht.1 hf
  fields t f fixups fx ht hf hx := by
    obtain ⟨im, here, c, claim⟩ := h.means t f fixups fx ht.1 hf hx
    exact ⟨im, here, c, claim, fun u hu => h.stays (.field ht.1 hf hx claim hu)⟩
  inner t ht := by
    rcases ht with ⟨_, ask⟩ | ⟨_, ask⟩
    · obtain ⟨marked, plain⟩ := (h.asked ask).2 t (.inl rfl)
      exact Marks.stays marked plain (.inr (.inl ask))
    · obtain ⟨marked, plain⟩ := (h.asked ask).2 t (.inr rfl)
      exact Marks.stays marked plain (.inr (.inr ask))
  exports name mem := by
    rcases h.exports name mem with e | e | e | ⟨space, r, hr, c, claim, marked⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · refine .inr (.inr (.inr ⟨space, c, List.mem_filterMap.mpr ⟨r, hr, (Marks.wraps l k made).symm ▸ claim⟩, fun u hu => ?_⟩))
      cases r with
      | thing t offset => exact h.stays (.exported mem hr (marked t offset rfl) claim hu)
      | number => unfold Link.exportClaim at claim; dsimp only at claim; split at claim <;> cases claim; cases hu
      | _ => cases claim

end WasmLink.Meaning
