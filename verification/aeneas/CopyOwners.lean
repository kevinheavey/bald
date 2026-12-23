import ElfReplaceCopies
import LinkBindingMir
import Straight

/-! Which changed object owns a function that becomes strong, and where a name goes. -/
open Aeneas Aeneas.Std Result bald_elf_replace_copies
namespace CopyOwners
open LinkBinding.Mir (Rank select)

/-- A definition as the full link sees it. The last four do not matter here. -/
structure Definition where
  object : Std.Usize
  weak : Bool
  lld : Bool
  extracted : Bool
  earlier : Bool
  demand : Bool

/-- The full link reads the definitions of a name in order. `LinkBindingRefines` proves its rule, `select`, from the shipped
code. The state is the owner's rank and the owner if it is strong. `none` is a duplicate. -/
def fullLink : List Definition → Rank → Option Std.Usize → Option (Option Std.Usize)
  | [],_,owner => some owner
  | d :: rest,rank,owner =>
    let u := select rank d.weak d.lld false d.extracted d.earlier d.demand
    if u.collision.isSome then none
    else fullLink rest (if u.rank = 3 then .strong else .weak) (if u.rank = 3 then if u.incoming then some d.object else owner else none)

/-- A patch reads them with `select_owner`. -/
def patch : List Definition → Option Std.Usize → Result (Option (Option Std.Usize))
  | [],owner => ok (some owner)
  | d :: rest,owner => do
    let next ← select_owner owner d.object (if d.weak then 2#u8 else 1#u8)
    match next with
    | .Ok owner => patch rest owner
    | .Err _ => ok none

/-- A patch finds the same strong owner as the full link, or the same collision, for any definitions in any order. -/
theorem owner_exact (l : List Definition) : patch l none = ok (fullLink l .undef none) := by
  have all (l : List Definition) : ∀ (rank : Rank) (owner : Option Std.Usize), (rank = .strong ↔ owner.isSome) →
      patch l owner = ok (fullLink l rank owner) := by
    induction l with
    | nil => intro _ _ _; rfl
    | cons d l ih =>
      intro rank owner same
      obtain ⟨object,weak,lld,extracted,earlier,demand⟩ := d
      have weaker : select_owner owner object 2#u8 = ok (.Ok owner) := rfl
      cases rank with
      | strong =>
        obtain ⟨o,rfl⟩ := Option.isSome_iff_exists.mp (same.mp rfl)
        cases weak with
        | true => simpa [patch,fullLink,select,weaker] using ih .strong (some o) (by simp)
        | false =>
          have strong : select_owner (some o) object 1#u8 = ok (.Err ()) := rfl
          simp [patch,fullLink,select,strong]
      | undef | weak =>
        obtain rfl : owner = none := by cases owner <;> simp_all
        have strong : select_owner none object 1#u8 = ok (.Ok (some object)) := rfl
        cases weak with
        | true => cases demand <;> cases earlier <;> simpa [patch,fullLink,select,weaker] using ih .weak none (by simp)
        | false => cases demand <;> cases earlier <;> simpa [patch,fullLink,select,strong] using ih .strong (some object) (by simp)
  exact all l .undef none (by simp)

open bald_elf_replace_copies.entry

/-- Where a name goes. One that a kept function has stays, with the room there. One whose function goes elsewhere is at the
new body, and its old place is given back, but no room if other sections are there too. The alias is only asked for a name
without a place. -/
theorem publish_exact {F : Type} (find : core.ops.function.FnOnce F Unit (Option Pinned)) (pin : Option Pinned) (f : F)
    (other : Option Pinned) (lookup : pin = none → find.call_once f () = ok other) (goes afresh : Bool) (placed : Std.U64 × Std.U64) :
    Pinned.publish find pin f goes afresh placed = ok (
      if goes then ⟨placed.1,placed.2,false,pin.map fun p => (p.address,if p.shared then 0#u64 else p.room)⟩
      else match if afresh then none else pin.or other with
        | some p => ⟨p.address,p.room,p.shared,none⟩
        | none => ⟨placed.1,placed.2,false,none⟩) := by
  obtain ⟨base,space⟩ := placed
  cases pin
  case' none => specialize lookup rfl; cases other
  case' some => clear lookup
  all_goals
    cases goes <;> cases afresh <;>
      simp [Pinned.publish,core.option.Option.or_else,core.option.Option.filter,
        core.option.Option.map_or,core.option.Option.map,core.option.Option.is_some_and,
        Pinned.publish.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared0PinnedBool.call_once,
        Pinned.publish.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PinnedPairU64U64.call_once,
        Pinned.publish.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3Shared0PinnedBool.call_once,
        Pinned.publish.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared0PinnedPairU64U64.call_once,
        Pinned.publish.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared0PinnedBool.call_once, *] <;>
      split <;> simp_all

#print axioms owner_exact
#print axioms publish_exact

end CopyOwners
