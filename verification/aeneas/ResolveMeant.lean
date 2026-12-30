import ResolvePeTarget

/-! `resolve_target` returns what `Assigned.meant` says: the address or the number that a field is computed for.

`Symbols` says how the Rust's record of an object is read, which streams 145 and 144 owe, and `Placed` how its tables of addresses are, which
the layout owes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_relocations bald_pe_image_relocations.bald_pe_resolve_target PeLink.Meaning ResolveName ResolvePeTarget
namespace ResolveMeant
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The Rust's symbol `s` is row `t` of the same object in the words of the claim. -/
structure Symbols (o : bald_coff.CoffObject) (s : bald_coff_types.Symbol) (t : PeLink.Symbol) : Prop where
  named : ∀ n, bald_coff.CoffObject.symbol_name o s = ok n → text n = t.name
  isGlobal : t.isGlobal = true ↔ s.storage_class.val = 2 ∨ s.storage_class.val = 105
  /-- Sections count from one in the file. -/
  inside : ∀ n, t.location = .inside n → s.section_number.val = n+1
  absolute : t.location = .absolute → s.section_number.val = -1 ∧ s.value.val = t.value
  /-- Only a name that other files see can be tentative storage. -/
  common : t.location = .common → t.isGlobal = true
  /-- A weak name is not a number itself. Its fallback can be. -/
  weak : s.section_number.val = -1 → s.storage_class.val ≠ 105

/-- What the tables of addresses hold for symbol `s` of object `j`, which is row `k` there and `t` in the claim. It is only true of symbols that a loaded
section refers to. Debug information of a file that defines `__RUNTIME_PSEUDO_RELOC_LIST__` leads to that definition, although the linker's own counts. -/
structure Placed (x : Selected) (a : Assigned) (c : RelocTargetContext) (o : bald_coff.CoffObject) (i : bald_coff_types.SymbolId) (s : bald_coff_types.Symbol) (j k : Nat) (t : PeLink.Symbol) : Prop where
  /-- What `in_image` finds is the place of the symbol. -/
  here : ∀ q r p, bald_coff_types.SymbolId.index i = ok q → Kept c s p → bald_pe_local_rvas.Locals.placed c.local_rvas q s p = ok (some r) →
    r ≠ bald_pe_write_plan.NO_RVA → ∀ n v, t.location = .inside n → a.part j n = some v → r.val = v+t.value
  /-- A name that keeps its own definition stands for it. Another loses its address there. -/
  own : t.isGlobal = true → ∀ q r p, bald_coff_types.SymbolId.index i = ok q → Kept c s p →
    bald_pe_local_rvas.Locals.placed c.local_rvas q s p = ok (some r) → r ≠ bald_pe_write_plan.NO_RVA → ∀ w, Tables.means a x t.name = some w → w = .inl r.val
  /-- A local symbol whose section has an address is found. -/
  local_ : t.isGlobal = false → ∀ q n v, bald_coff_types.SymbolId.index i = ok q → t.location = .inside n → a.part j n = some v →
    bald_pe_local_rvas.Locals.in_image c.local_rvas q s c.placements ≠ ok none
  /-- No addresses come from an earlier link. -/
  fresh : ∀ q r, bald_coff_types.SymbolId.index i = ok q → bald_pe_local_rvas.Locals.in_image c.local_rvas q s c.placements = ok none →
    bald_pe_local_rvas.Locals.get c.local_rvas q = ok (some r) → r = bald_pe_write_plan.NO_RVA
  /-- The number of a name leads to the row of the name. -/
  ids : ∀ f n, defined o s i c = ok (some f) → bald_coff.CoffObject.symbol_name o s = ok n → (tables c).definition (text n) = some (f.rva.val,f.out.val)
  names : ∃ n, bald_coff.CoffObject.symbol_name o s = ok n
  /-- Only images with code for x64 and ARM64 have other slots for x64. -/
  machine : c.x64_import_slots = none
  fits : (tables c).Fits a x
  null : ∀ n, bald_coff.CoffObject.symbol_name o s = ok n → (tables c).Own a x (number Closure (o,i)) (text n)
  /-- The search doesn't miss a name that means something. -/
  found : ∀ n e w, bald_coff.CoffObject.symbol_name o s = ok n → Tables.means a x (text n) = some w → resolve_name Closure n c (o,i) ≠ ok (.Err e)

/-- What the claim computes the field for, `m`, is the target `t`. -/
def Right (t : Target) (m : Meant) : Prop :=
  match t.kind with
  | .Image _ => Tables.value m = .inl t.rva.val
  | .Absolute => Tables.value m = .inr t.rva.val
  | .Unresolved => False

/-- **The target of a relocation.** If it means something, `resolve_target` returns that. -/
theorem target_right {x : Selected} {a : Assigned} {o : bald_coff.CoffObject} {i} {s : bald_coff_types.Symbol} {c : RelocTargetContext} {d : DiscardedLocal} {t : Target} {j k : Nat} {b : PeLink.ObjectFile}
    {r : PeLink.Symbol} {m : Meant} (file : x.file j = some b) (row : b.symbols[k]? = some r) (reads : Symbols o s r) (placed : Placed x a c o i s j k r)
    (run : resolve_target (σ := σ) o s i c d = ok (.Ok t)) (means : (x.to j k).bind (a.meant x) = some m) : Right t m := by
  have local_means : r.isGlobal = false → (match r.location with
      | .absolute => some (.number r.value)
      | .inside n => (a.part j n).map fun v => Meant.address (v+r.value)
      | .common => (a.common j k).map .address
      | _ => none) = some m := by
    intro inner
    have : x.to j k = some (.symbol j k) := by simp [Selected.to,file,row,inner]
    rw [this,Option.bind_some] at means
    simp only [Assigned.meant,file,row,Option.bind_eq_bind,Option.bind_some] at means
    cases loc : r.location <;> rw [loc] at means <;> first | exact means | simpa [Option.map_eq_bind,Function.comp_def] using means
  have global_means : r.isGlobal = true → Tables.means a x r.name = some (Tables.value m) := by
    intro outer
    have : x.to j k = x.names r.name := by simp [Selected.to,file,row,outer]
    rw [this] at means
    simp [Tables.means,means]
  -- A symbol that goes by its name and is not global has no meaning.
  have rest : Rest s → r.isGlobal = true := by
    intro rest
    cases inner : r.isGlobal with
    | true => rfl
    | false =>
      exfalso
      have no : ¬(s.storage_class.val = 2 ∨ s.storage_class.val = 105) := fun h => by rw [reads.isGlobal.mpr h] at inner; cases inner
      have := local_means inner
      cases loc : r.location with
      | absolute => exact no (.inl (rest.number (reads.absolute loc).1))
      | inside n => exact no (rest.inside (by have := reads.inside n loc; omega))
      | common => have := reads.common loc; rw [inner] at this; cases this
      | _ => rw [loc] at this; cases this
  cases target_from run with
  | @own p q v kept index at_ there =>
    show Tables.value m = .inl v.val
    cases inner : r.isGlobal with
    | true => exact placed.own inner q v p index kept at_ there _ (global_means inner)
    | false =>
      have means := local_means inner
      obtain ⟨u,hu,_⟩ := kept.is
      cases loc : r.location with
      | inside n =>
        rw [loc] at means
        obtain ⟨v',hv,rfl⟩ := Option.map_eq_some_iff.mp means
        rw [Tables.value,placed.here q v p index kept at_ there n v' loc hv]
      | absolute => have := (reads.absolute loc).1; omega
      | common => have := reads.common loc; rw [inner] at this; cases this
      | _ => rw [loc] at means; cases means
  | listed index out got at_ there => exact absurd (placed.fresh _ _ index out got) there
  | number absolute inner =>
    have local_ : r.isGlobal = false := by
      cases e : r.isGlobal with
      | false => rfl
      | true => rcases reads.isGlobal.mp e with h | h <;> [exact absurd h inner; exact absurd h (reads.weak absolute)]
    have means := local_means local_
    cases loc : r.location with
    | absolute =>
      rw [loc] at means
      cases means
      show Sum.inr _ = Sum.inr _
      simp [(reads.absolute loc).2]
    | inside n => have := reads.inside n loc; omega
    | common => have := reads.common loc; rw [local_] at this; cases this
    | _ => rw [loc] at means; cases means
  | dropped index out inside inner is =>
    have local_ : r.isGlobal = false := by
      cases e : r.isGlobal with
      | false => rfl
      | true => rcases reads.isGlobal.mp e with h | h <;> [exact absurd h inner.1; exact absurd h inner.2]
    have means := local_means local_
    cases loc : r.location with
    | inside n =>
      rw [loc] at means
      obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp means
      exact absurd out (placed.local_ local_ _ n v index loc hv)
    | absolute => have := (reads.absolute loc).1; omega
    | common => have := reads.common loc; rw [local_] at this; cases this
    | _ => rw [loc] at means; cases means
  | @id f goes is =>
    obtain ⟨n,hn⟩ := placed.names
    exact placed.fits.finds (own := none) (first := text n) (by rintro _ _ _ _ _ ⟨_,_,h⟩; cases h) (.definition (placed.ids f n is hn))
      (reads.named n hn ▸ global_means (rest goes))
  | slot goes is =>
    simp [x64_slot,placed.machine,core.option.Try.branch,core.option.FromResidual.from_residual] at is
  | @byName n t goes hn is =>
    have := placed.fits.finds (placed.null n hn) (name_finds is) (reads.named n hn ▸ global_means (rest goes))
    unfold found at this
    unfold Right
    cases k : t.kind <;> rw [k] at this <;> exact this
  | tomb goes hn is => exact absurd is (placed.found _ _ _ hn (reads.named _ hn ▸ global_means (rest goes)))

#print axioms target_right
end ResolveMeant
