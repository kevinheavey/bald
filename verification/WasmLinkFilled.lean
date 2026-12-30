import WasmLinkRecordsProofs
import WasmLinkKept

/-! What stages `Code` and `Data` need to know of the files, and of the other stages, to fill in the fields. `Fillable` is about the files
alone: a field holds a number that takes up all of its bytes. `Keeps.found` says that what a field of a kept thing leads to has a number.
See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning
open CoreLink

/-- The bytes of a field hold a number in the format of its relocation, and the number takes up all of them. Compilers write fields so.
Bald refuses a file if a field is shorter. -/
def Takes (b : Bytes) (fx : Fixup) : Prop := ∃ f role r was, field? fx.kind = some (f, role) ∧ rule fx.kind = some r ∧
  f.read ((b.drop fx.offset).take r.field.width) = some (was, []) ∧ Plain fx

structure Fillable (o : ObjectFile) : Prop where
  formed : WellFormed o
  code : ∀ x ∈ o.module.functions.toList.zip o.code.toList, ∀ fx ∈ x.2.toList, Takes x.1.body.toList fx
  data : ∀ x ∈ o.module.data.toList.zip o.data.toList, ∀ fx ∈ x.2.toList, Takes x.1.bytes.toList fx

theorem whole_of {o : ObjectFile} {b : Bytes} {fs : List Fixup} (takes : ∀ fx ∈ fs, Takes b fx) :
    ∀ {p}, Fields o b.length p fs → Whole b p fs := by
  induction fs with
  | nil => intros; trivial
  | cons fx fs ih =>
    intro p ⟨r, known, low, high, _, rest⟩
    obtain ⟨f, role, r', was, format, known', read, _⟩ := takes fx (by simp)
    cases known.symm.trans known'
    exact ⟨r, f, role, was, known, format, low, high, read, ih (fun x h => takes x (by simp [h])) rest⟩

private theorem size_list (b : ByteArray) : b.toList.length = b.size := by rw [toList_data]; simp

/-- The fields of a function body. -/
theorem Fillable.body {o : ObjectFile} (h : Fillable o) {i g fixups} (hg : defined? o.module isFunc o.module.functions i = some g)
    (hf : defined? o.module isFunc o.code i = some fixups) :
    Whole g.body.toList 0 fixups.toList ∧ ∀ fx ∈ fixups.toList, Plain fx := by
  have mem : (g, fixups) ∈ o.module.functions.toList.zip o.code.toList := by
    unfold defined? at hg hf
    dsimp only at hg hf
    split at hg
    · cases hg
    · rename_i large
      rw [ite_eq_right large] at hf
      refine List.mem_of_getElem? (i := i-(importsOf o.module isFunc).size) ?_
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simpa using hg, by simpa using hf⟩
  have takes := h.code _ mem
  refine ⟨whole_of (o := o) takes ?_, fun fx hx => (takes fx hx).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2⟩
  rw [size_list]
  exact h.formed.codeFields _ mem

/-- The fields of a data segment. -/
theorem Fillable.segment {l : Link} (h : ∀ o ∈ l.files, Fillable o) {f s info bytes fixups} (hs : l.segment? f s = some (info, bytes, fixups)) :
    Whole bytes.toList 0 fixups ∧ ∀ fx ∈ fixups, Plain fx := by
  unfold Link.segment? at hs
  obtain ⟨o, file, hs⟩ := Option.bind_eq_some_iff.mp hs
  split at hs
  · obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have good := h o (Array.mem_of_getElem? file)
    have mem : (d, x) ∈ o.module.data.toList.zip o.data.toList := by
      refine List.mem_of_getElem? (i := s) ?_
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simpa using hd, by simpa using hx⟩
    have takes := good.data _ mem
    refine ⟨whole_of (o := o) takes ?_, fun fx hx => (takes fx hx).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2⟩
    rw [size_list]
    exact good.formed.dataFields _ mem
  · cases hs

/-! ## What a field leads to -/

/-- The fields of everything that has a number. -/
def Link.Uses (l : Link) (im : Image) (f : Nat) (fx : Fixup) : Prop :=
  ∃ t n fixups, im.at t = some n ∧ l.fields? t = some (f, fixups) ∧ fx ∈ fixups

/-- **A field is about the same thing whatever the numbers are,** but for a bound of a section that may be left to the loader. -/
theorem claim_twice {l : Link} {im im' : Image} {f here here' fx c c'} (h : l.claim im f here fx = .ok c) (h' : l.claim im' f here' fx = .ok c') :
    c.thing? = c'.thing? ∨ ∃ i near t offset, l.address f i near = .ok (.thing t offset) ∧ c.thing? = some (l.vacated im t) ∧
      c'.thing? = some (l.vacated im' t) := by
  have constant : ∀ here n, (Link.claim.constant l here fx n).thing? = none := by
    intro here n; unfold Link.claim.constant; split
    · split <;> rfl
    · rfl
  have pointer : ∀ {role i kind base base' near}, Link.claim.pointer l im f here fx role i kind base near = .ok c →
      Link.claim.pointer l im' f here' fx role i kind base' near = .ok c' →
      c.thing? = c'.thing? ∨ ∃ i near t offset, l.address f i near = .ok (.thing t offset) ∧ c.thing? = some (l.vacated im t) ∧
        c'.thing? = some (l.vacated im' t) := by
    intro role i kind base base' near h h'
    unfold Link.claim.pointer at h h'
    obtain ⟨s, hs, h⟩ := bind_ok h
    obtain ⟨s', hs', h'⟩ := bind_ok h'
    cases hs.symm.trans hs'
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h'⟩ := bind_ok h'
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨r', hr', h'⟩ := bind_ok h'
    cases hr.symm.trans hr'
    have rest : ∀ {t : Thing} {c : Claim} {b : Bool} {m₁ m₂ : String} {n₁ n₂ : Int} {p q : Bool}, (if b then pure (Claim.thing t n₁) else do
        require p m₁
        require q m₂
        pure (Claim.thing t n₂) : Result Claim) = .ok c → c.thing? = some t := by
      intro t c b m₁ m₂ n₁ n₂ p q h
      split at h
      · cases h; rfl
      · obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        cases h; rfl
    cases r with
    | thing t offset =>
      dsimp only at h h'
      cases near with
      | true =>
        simp only [ite_true] at h h'
        obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h'⟩ := bind_ok h'
        exact .inl ((rest h).trans (rest h').symm)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h h'
        by_cases away : (l.options.movable || t.isLoaderAddress) = true
        · rw [ite_eq_left away] at h h'
          obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h'⟩ := bind_ok h'
          cases h; cases h'
          exact .inr ⟨i, false, t, offset, hr, rfl, rfl⟩
        · rw [ite_eq_right away] at h h'
          exact .inl ((rest h).trans (rest h').symm)
    | number a =>
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h'⟩ := bind_ok h'
      cases h; cases h'; exact .inl (by rw [constant, constant])
    | trap type =>
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h'⟩ := bind_ok h'
      cases h; cases h'; exact .inl rfl
    | null =>
      have none_ : ∀ {im : Image} {here : Option Nat} {base : Nat} {c : Claim}, (if !near then
            return Link.claim.constant l here fx (if l.options.movable then fx.addend else 0)
          else do
            require (!l.options.movable) s!"relative address of missing {s.name}"
            if role = .fromHere then return .number 0
            require (base = 0 ∧ role ≠ .fromThread ∨ kind = .func) s!"relative address of missing {s.name}"
            .ok (.number (-base)) : Result Claim) = .ok c → c.thing? = none := by
        intro _ here base c h
        split at h
        · cases h; exact constant _ _
        · obtain ⟨_, _, h⟩ := bind_ok h
          split at h
          · cases h; rfl
          · obtain ⟨_, _, h⟩ := bind_ok h
            cases h; rfl
      exact .inl ((none_ (im := im) h).trans (none_ (im := im') h').symm)
  unfold Link.claim at h h'
  obtain ⟨⟨format, role⟩, known, h⟩ := bind_ok h
  obtain ⟨_, known', h'⟩ := bind_ok h'
  cases known.symm.trans known'
  dsimp only at h h'
  have equal : ∀ {r : Result Claim}, r = .ok c → r = .ok c' → c.thing? = c'.thing? := by
    intro r a b; cases a.symm.trans b; rfl
  cases target : fx.target with
  | type n =>
    rw [target] at h h'
    cases role with
    | type => exact .inl (equal h h')
    | _ => cases h
  | symbol i =>
    rw [target] at h h'
    cases role with
    | type => cases h
    | func | table | tag => exact .inl (equal h h')
    | slot | slotFromBase | address | fromBase | fromThread => exact pointer h h'
    | fromHere =>
      dsimp only at h h'
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h'⟩ := bind_ok h'
      exact pointer h h'
    | global =>
      dsimp only at h h'
      obtain ⟨s, hs, h⟩ := bind_ok h
      obtain ⟨s', hs', h'⟩ := bind_ok h'
      cases hs.symm.trans hs'
      by_cases global : s.kind = .global
      · rw [ite_eq_left global] at h h'
        exact .inl (equal h h')
      rw [ite_eq_right global] at h h'
      obtain ⟨r, hr, h⟩ := bind_ok h
      obtain ⟨r', hr', h'⟩ := bind_ok h'
      cases hr.symm.trans hr'
      have named : ∀ {t : Thing} {offset : Nat}, (if t.isLoaderAddress then Claim.thing t 0 else if l.options.shared ∧ l.threadLocal t then
          .threadPointer t offset else .loaded t offset).thing? = some t := by
        intro t offset; split
        · rfl
        · split <;> rfl
      cases r with
      | thing t offset =>
        cases h; cases h'
        exact .inr ⟨i, false, t, offset, hr, named, named⟩
      | _ => exact .inl (equal h h')

/-- A movable module leaves a bound of a section to the loader only if nothing of that section is in the module. That is for `Numbers` to show:
`Keeps` doesn't say which of the two names of the bound stays. -/
def Link.Bounded (l : Link) (im : Image) : Prop := ∀ f i near name offset, l.address f i near = .ok (.thing (.made name) offset) →
  l.options.movable = true → l.options.madeData.contains name = false → im.at (.made name) = none →
  (im.at (l.options.loaderAddress .data name)).isSome = true → (l.section_ (boundOf name)).all (!im.places ·) = true

/-- **What a field of a kept thing leads to has a number.** -/
theorem Keeps.found {l : Link} {k : Kept} {im : Image} (keeps : Keeps l k) (all : ∀ t, k.things t ↔ (im.at t).isSome = true) (bounds : l.Bounded im)
    {t n f fixups fx here c} (at_ : im.at t = some n) (fields : l.fields? t = some (f, fixups)) (mem : fx ∈ fixups)
    (claim : l.claim im f here fx = .ok c) : ∀ u, c.thing? = some u → (im.at u).isSome = true := by
  intro u hu
  obtain ⟨im', here', c', claim', stays⟩ := keeps.fields t f fixups fx ((all t).mpr (by simp [at_])) fields mem ⟨_, _, _, claim⟩
  rcases claim_twice claim claim' with same | ⟨i, near, t, offset, means, one, two⟩
  · exact (all u).mp (stays u (same ▸ hu))
  have old := (all _).mp (stays _ two)
  cases one.symm.trans hu
  cases t with
  | made name =>
    unfold Link.vacated at old ⊢
    dsimp only at old ⊢
    split
    · next yes => exact yes.2.2.2.1
    · next no =>
      split at old
      · next yes =>
        cases there : im.at (.made name) with
        | some => rfl
        | none =>
          have name_ : l.options.madeData.contains name = false := by simpa using yes.2.1
          exact absurd ⟨yes.1, yes.2.1, there, old, bounds _ _ _ _ _ means yes.1 name_ there old⟩ no
      · exact old
  | _ => exact old

/-! ## What the stages start from -/

/-- The address of the fields of a thing. Those of code have none. -/
def Thing.here (n : Nat) : Thing → Option Nat
  | .data .. => some n
  | _ => none

/-- The patcher finds a number for this field of file `f`. It refuses the link if there is none. `here` is as for `Link.claim`. -/
def Records.Fills (r : Records) (f : Nat) (here : Option Nat) (fx : Fixup) : Prop :=
  ∃ data v, data.isSome = here.isSome ∧ r.field (r.object f) data fx = some v

/-- **What `Code` and `Data` need of the files and of the earlier stages.** Each field that the patcher can fill in has a claim: `Link.claimed` proves
that from what the earlier stages check. -/
structure Filling (l : Link) (k : Kept) (im : Image) (r : Records) : Prop where
  files : ∀ o ∈ l.files, Fillable o
  keeps : Keeps l k
  numbers : Numbers l k im
  bounded : l.Bounded im
  claimed : ∀ t n f fixups fx, im.at t = some n → l.fields? t = some (f, fixups) → fx ∈ fixups → r.Fills f (t.here n) fx →
    ∃ c, l.claim im f (t.here n) fx = .ok c

variable {l : Link} {k : Kept} {im : Image} {r : Records}

theorem Filling.field (h : Filling l k im r) {t n f fixups} (at_ : im.at t = some n) (fields : l.fields? t = some (f, fixups)) :
    ∀ fx ∈ fixups, l.Uses im f fx ∧ (r.Fills f (t.here n) fx → ∃ c, l.claim im f (t.here n) fx = .ok c ∧ ∀ u, c.thing? = some u → (im.at u).isSome = true) := by
  intro fx mem
  refine ⟨⟨t, n, fixups, at_, fields, mem⟩, fun fills => ?_⟩
  obtain ⟨c, claim⟩ := h.claimed t n f fixups fx at_ fields mem fills
  exact ⟨c, claim, h.keeps.found h.numbers.all h.bounded at_ fields mem claim⟩

/-- **What `Data` needs of the module's memory.** That is for `Limited` and layout. -/
structure Roomy (l : Link) (im : Image) (m : Module) : Prop where
  movable : isMovable m = l.options.movable
  room : ∀ f s p n info bytes fixups, im.at (.data f s p) = some n → l.segment? f s = some (info, bytes, fixups) →
    n+pieceSize (Segment.strings info) bytes p ≤ memorySize m
  align : ∀ f s p n info bytes fixups, im.at (.data f s p) = some n → l.segment? f s = some (info, bytes, fixups) →
    isMovable m = true → info.align ≤ memoryAlign m

/-- No data has a null address. -/
theorem Roomy.low {m : Module} (h : Roomy l im m) (num : Numbers l k im) {f s p n} (at_ : im.at (.data f s p) = some n) :
    0 < n ∨ isMovable m = true := by
  cases still : l.options.movable with
  | false => exact .inl (num.address still _ _ at_ trivial)
  | true => exact .inr (h.movable.trans still)

#print axioms claim_twice
#print axioms Keeps.found
#print axioms Filling.field
end WasmLink.Meaning
