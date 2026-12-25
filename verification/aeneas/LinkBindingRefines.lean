import Select
import LinkBindingMir

/-! Ordinary object definitions only. The projection has no COMMON or
GNU_UNIQUE case. The callbacks are arbitrary computations, so skipping,
inventing or changing a lookup can change the result of the theorem. -/
open Aeneas Aeneas.Std Result bald_resolve_binding
open bald_resolve_binding.bald_resolve_types bald_resolve_binding.bald_input_types
namespace LinkBinding.Extracted
open Mir (Rank Update)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def initial (g : Global) (old : InputSymbolId) (prior : Rank) : Global :=
  { g with
    «def» := if prior = .undef then g.def else .Section old
    rank := match prior with | .undef => 0#u8 | .weak => 1#u8 | .strong => 3#u8
    unique := 0#u8 }

def run (g : Global) (old source : InputSymbolId) (prior : Rank)
    (weak lld allow extracted : Bool) (load : InputSymbolId → Result Bool)
    (notify : Displaced → Result Unit) :=
  bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) (initial g old prior)
    source (if weak then 2#u8 else 1#u8) ⟨lld,allow⟩ extracted load notify

private def asByte (n : Nat) : Std.U8 := ⟨BitVec.ofNat _ n⟩

def applyUpdate (g : Global) (source : InputSymbolId) (u : Update) :=
  (u.collision.map Collision.mk, { g with
    «def» := if u.incoming then .Section source else g.def
    rank := asByte u.rank
    unique := asByte u.unique })

def demand : Option StrongReference → Option FileId
  | some (.File f) => some f
  | _ => none

def projected (g : Global) (old source : InputSymbolId) (prior : Rank)
    (weak lld allow extracted : Bool) (load : InputSymbolId → Result Bool)
    (notify : Displaced → Result Unit) : Result (Option Collision × Global) := do
  let x := initial g old prior
  let ref ← if prior = .undef then x.strong_ref else ok none
  let f := demand ref
  let u := Mir.select prior weak lld allow extracted false f.isSome
  let earlier ← if u.queried then load old else ok false
  let u := Mir.select prior weak lld allow extracted earlier f.isSome
  let _ ← if u.displaced then
    notify (match f with | some file => .Demand file | none => .WeakDefinition old.file)
    else ok ()
  ok (applyUpdate x source u)

open Displaced.previous.closure.Insts

private theorem previousUndef (g : Global) (old : InputSymbolId) :
    Displaced.previous (initial g old .undef) =
      (do let o ← (initial g old .undef).strong_ref
          ok ((demand o).map Displaced.Demand)) := by
  change (do let o ← (initial g old .undef).strong_ref
             match o with
             | none => ok none
             | some s =>
               match s with
               | .File file => ok (some (Displaced.Demand file))
               | .Forced => ok none
               | .Expression => ok none) = _
  congr 1
  funext o
  match o with
  | none | some .Forced | some .Expression | some (.File _) => rfl

private theorem fields (g : Global) (old : InputSymbolId) (p : Rank) :
    (initial g old p).rank = (match p with | .undef => 0#u8 | .weak => 1#u8 | .strong => 3#u8) ∧
    (initial g old p).unique = 0#u8 ∧
    (initial g old p).def = (if p = .undef then g.def else .Section old) := ⟨rfl, rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem ordinary (g : Global) (old source : InputSymbolId) (prior : Rank)
    (weak lld allow extracted : Bool) (load : InputSymbolId → Result Bool)
    (notify : Displaced → Result Unit) :
    run g old source prior weak lld allow extracted load notify =
      projected g old source prior weak lld allow extracted load notify := by
  cases prior <;> cases weak <;>
    simp [run, bald_resolve_binding.select, fields, RANK_WEAK, RANK_STRONG, RANK_COMMON,
      RANK_UNDEF, bald_elf_types.STB_WEAK, bald_elf_types.STB_GNU_UNIQUE, UniqueState.NONE,
      UniqueState.SELECTED, BuiltinFn, BuiltinFnOnce, previousUndef,
      UniqueState.Insts.CoreCmpPartialEqUniqueState.eq, UniqueState.is_lost,
      projected, Mir.select, core.bool.Bool.then_some, applyUpdate, demand]
  case undef.false | undef.true =>
    congr 1
    funext ref
    match ref with
    | none | some .Forced | some .Expression | some (.File _) => simp [asByte, U8.ofNatCore, UScalar.ofNatCore]
  case strong.false =>
    cases allow
    · simp [asByte, initial, U8.ofNatCore, UScalar.ofNatCore]
    · cases lld <;> simp [U8.ofNatCore, UScalar.ofNatCore]
      all_goals
        congr 1
        funext earlier
        cases earlier <;> simp [asByte, initial, U8.ofNatCore, UScalar.ofNatCore, Displaced.previous]
  case weak.true =>
    congr 1
    funext earlier
    cases earlier <;> simp [asByte, initial, U8.ofNatCore, UScalar.ofNatCore,
      Displaced.previous, Definition.section, CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced,
      CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced.call_once]
  all_goals simp [asByte, initial, U8.ofNatCore, UScalar.ofNatCore,
    Displaced.previous, Definition.section, CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced,
    CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced.call_once]


end LinkBinding.Extracted
#print axioms LinkBinding.Extracted.ordinary
