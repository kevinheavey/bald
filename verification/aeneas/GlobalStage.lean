import GlobalValues
import BaldStageUses

/-! What `resolve_general` gives each global, in the terms of stage 85. The two
translations have types of their own for the same Rust enum. -/
open Aeneas Aeneas.Std Result
namespace GlobalStage
open LinkObjects LinkPlan LinkReference
open BaldStage (Addresses Target Demand Match Binding Parsed Bound Sited Scanned SameUse Sections Merged Plan Unplaced)

abbrev Bound' := bald_output_apply_types.bald_resolve_types.Definition
abbrev Given := bald_layout_assign_values.bald_resolve_types.Definition

/-- The same definition in both translations. Only shared objects give the kind that is
left out, and a static link has none. -/
inductive Same : Bound' → Given → Prop
  | placed {s t} : s.file.val = t.file.val → s.sym.val = t.sym.val → Same (.Section s) (.Section t)
  | common {size align} : Same (.Common size align) (.Common size align)
  | absolute {value size kind named} : Same (.Absolute value size kind named) (.Absolute value size kind named)
  | linker : Same .LinkerDefined .LinkerDefined
  | weak : Same .WeakUndef .WeakUndef
  | deferred : Same .DeferredUndef .DeferredUndef
  | discarded {size} : Same (.DiscardedCommon size) (.DiscardedCommon size)

variable {σ τ : Type} [bald_output_apply_types.Foreign σ] [bald_layout_assign_values.Foreign τ] [bald_layout_assign_values.Calls τ]
  {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {t : Target} {a : Addresses}
  {c : GlobalValues.Context τ}

/-- Each symbol of a file has the value that `resolve_general` gave its global. -/
structure Assigned (us : List (Parsed σ)) (b : Binding σ) (a : Addresses) (c : GlobalValues.Context τ) : Prop where
  arch : c.prep.arch = .X86_64
  value : ∀ file sym g, b.of us file sym = some g → ∃ n h old v, Same g.def h.def ∧
    GlobalValues.Gives c n h old v ∧ a.values file sym = v.val

theorem small {file sym s} (use : SameUse d raw m file sym s) : ∀ x ∈ s.name, x < 256 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,read,_,row⟩ := use.intro
  obtain ⟨_,_,_,_,_,_,_,_,small⟩ := (tables read).symbol row
  exact small

/-- The field `missing` of `Addressed`. Bald defines only names that the reference would not
take as zero. -/
theorem missing {opt i ps} (bound : Bound d raw us m b opt i ps) (input : t.job.source.input = i) (sited : Sited t)
    (scanned : Scanned t) (assigned : Assigned us b a c)
    (own : ∀ file sym s g, SameUse d raw m file sym s → b.of us file sym = some g → g.def = .LinkerDefined →
      LinkReserved.ordinary s.name = false) :
    ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name →
      oracle t.job.source.input (key s.name) = none → a.values file sym = 0 := by
  subst input
  intro file sym s use global uses none_
  obtain ⟨g,found,same⟩ := bound.names file sym s use global
  rcases same with same | ⟨_,some_,_⟩
  case inr => rw [none_] at some_; cases some_
  obtain ⟨n,h,old,v,kinds,gives,value⟩ := assigned.value file sym g found
  rw [value]
  generalize gd : g.def = gk at kinds same
  generalize hd : h.def = hk at kinds
  cases kinds with
  | placed => obtain ⟨_,_,_,_,_,some_,_⟩ := same; rw [none_] at some_; cases some_
  | common => obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
  | absolute => obtain ⟨_,some_,_⟩ := same; rw [none_] at some_; cases some_
  | linker =>
    have := scanned.ordinary sited (small use) uses none_
    rw [own file sym s g use found gd] at this
    cases this
  | weak => exact GlobalValues.weak hd assigned.arch gives
  | deferred => exact GlobalValues.gone (.inl hd) gives
  | discarded => exact GlobalValues.gone (.inr ⟨_,hd⟩) gives

/-- What the other parts of stage 85 say about definitions that lie in a section. The last
field is about the reference alone: it refuses a program that uses a definition which cannot
be in it. -/
structure Located (us : List (Parsed σ)) (b : Binding σ) (a : Addresses) (c : GlobalValues.Context τ) (d : Demand)
    (raw : List ByteArray) (m : Match) (t : Target) (g : Plan) (i : LinkResolve.Input) (ps : List Part) : Prop where
  /-- `GlobalValues.defined` gives the value and `SymbolStage` its address. -/
  sections : ∀ file sym s u id def_, SameUse d raw m file sym s → b.of us file sym = some u → u.def = .Section id →
    oracle i (key s.name) = some def_ → ∀ n h old v, Same u.def h.def → GlobalValues.Gives c n h old v →
      ∀ x, g.address (g.layout a t) def_ = some x → v.val = x
  /-- Before this step a COMMON symbol has the address of its place (`CommonPack`). -/
  commons : ∀ file sym s u size align def_, SameUse d raw m file sym s → b.of us file sym = some u → u.def = .Common size align →
    oracle i (key s.name) = some def_ → ∀ n h old v, Same u.def h.def → GlobalValues.Gives c n h old v →
      ∃ p ∈ g.parts t, p.block.id = def_.sectionId ∧ Entities.divided g.entries def_.sectionId = false ∧
        ∃ o, a.outputs[(g.place def_.sectionId).1]? = some o ∧ old.val = o.addr.val + (g.place def_.sectionId).2
  /-- The program is the one whose own names have the values that Bald gives them. -/
  chosen : ∀ file sym s u def_, SameUse d raw m file sym s → b.of us file sym = some u → u.def = .LinkerDefined →
    oracle i (key s.name) = some def_ → a.values file sym = def_.value
  usable : ∀ n def_, t.Uses n → oracle i (key n) = some def_ → ¬Unplaced i ps def_

/-- The field `values` of `Addressed` for names. -/
theorem values {opt i ps} {q : Sections} {g : Plan} (bound : Bound d raw us m b opt i ps) (input : t.job.source.input = i)
    (sited : Sited t) (scanned : Scanned t) (merged : Merged q m b t g) (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps)
    (assigned : Assigned us b a c) (located : Located us b a c d raw m t g i ps) :
    ∀ file sym s, SameUse d raw m file sym s → s.binding ≠ 0 → t.Uses s.name → ∀ def_,
      oracle t.job.source.input (key s.name) = some def_ → ∀ x, g.address (g.layout a t) def_ = some x →
        a.values file sym = x := by
  subst input
  intro file sym s use global uses def_ win x gives
  obtain ⟨u,found,same⟩ := bound.names file sym s use global
  rcases same with same | ⟨_,some_,lost⟩
  case inr => exact absurd (Option.some.inj (some_.symm.trans win) ▸ lost) (located.usable _ _ uses win)
  -- A definition outside of all parts is a constant.
  have constant (none_ : ∀ p ∈ ps, p.block.id ≠ def_.sectionId) : x = def_.value := by
    rcases scanned.placed sited uses win with ⟨p,mp,own⟩ | outside
    · exact absurd own (none_ p (inside p mp))
    · exact BaldStage.address_constant sited scanned merged outside gives
  obtain ⟨n,h,old,v,kinds,runs,value⟩ := assigned.value file sym u found
  generalize gd : u.def = gk at kinds same
  generalize hd : h.def = hk at kinds
  cases kinds with
  | placed one two =>
    rw [value]
    exact located.sections file sym s u _ def_ use found gd win n h old v (by rw [gd,hd]; exact .placed one two) runs x gives
  | common =>
    rw [value,GlobalValues.common hd runs]
    obtain ⟨p,mp,own,whole,o,here,is⟩ :=
      located.commons file sym s u _ _ def_ use found gd win n h old v (by rw [gd,hd]; exact .common) runs
    obtain ⟨_,some_,zero,_⟩ := same
    obtain rfl := Option.some.inj (some_.symm.trans win)
    unfold Plan.address at gives
    rw [whole] at gives
    simp only [Bool.false_eq_true,ite_false] at gives
    split at gives
    · rw [← Option.some.inj gives,LinkPlan.target,← own,BaldStage.at_part merged mp,zero,is]
      unfold Plan.base
      rw [own,here]
      rfl
    · cases gives
  | absolute =>
    obtain ⟨_,some_,is,none_⟩ := same
    obtain rfl := Option.some.inj (some_.symm.trans win)
    rw [value,GlobalValues.absolute hd runs,constant none_,is]
  | linker => rw [constant (same _ win)]; exact located.chosen file sym s u def_ use found gd win
  | weak =>
    obtain ⟨zero,none_⟩ := same _ win
    rw [value,constant none_,zero]
    exact GlobalValues.weak hd assigned.arch runs
  | deferred =>
    obtain ⟨zero,none_⟩ := same _ win
    rw [value,constant none_,zero]
    exact GlobalValues.gone (.inl hd) runs
  | discarded =>
    obtain ⟨zero,none_⟩ := same _ win
    rw [value,constant none_,zero]
    exact GlobalValues.gone (.inr ⟨_,hd⟩) runs

#print axioms missing
#print axioms values
end GlobalStage
