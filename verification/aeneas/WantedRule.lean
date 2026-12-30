import SystemLinkWanted
import WantedNames

/-! What the Rust function does to the facts about a name is the rule that [SystemLinkWanted](../SystemLinkWanted.lean) compares with the table of the
Lean linker. -/
namespace bald_layout_dyn_select
open Aeneas Aeneas.Std
open bald_layout_dyn_demand (RegularEvent)
open SystemLink (Wanted.Event)

/-- The facts without those that only matter to messages and to archives of libraries. `supplied` says what the first kept library has for the name. -/
def Known.facts (k : Known) (supplied : Option Bool) : SystemLink.Wanted.Known :=
  let asks := k.asks.getD Demand.nothing
  ⟨k.defined,k.strong.getD false,k.replaced,supplied,asks.regular,asks.dso,asks.common⟩

def sort : RegularEvent → Wanted.Event
  | .Demand .. => .demand
  | .Definition _ | .ScriptDefinition _ => .strong
  | .WeakDefinition _ => .weak
  | .CommonDefinition _ => .common

/-- In a link with common symbols, where Bald also keeps count of strong definitions, `Known.after` is the rule of `SystemLink.Wanted.Known.arrive`. -/
theorem same_rule (defined strong replaced : Bool) (asks : Option bald_layout_dyn_demand.Demand) (supplied : Option Bool) (e : RegularEvent) :
    ((Known.mk defined (some strong) replaced asks).after supplied.isSome (supplied.getD false) e).facts supplied =
      ((Known.mk defined (some strong) replaced asks).facts supplied).arrive (sort e) := by
  cases e <;> cases asks <;> cases defined <;> cases strong <;> cases replaced <;> rcases supplied with _ | _ | _ <;>
    simp [Known.after,Known.facts,SystemLink.Wanted.Known.arrive,sort,Demand.nothing]

#print axioms same_rule

end bald_layout_dyn_select
