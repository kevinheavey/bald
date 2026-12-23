import RuntimeExports
import KindEntry

/-! The backend owns command destructor dispatch for an executable or
PIE only when neither use, entry, `-u` nor an explicit export claims the
constructor. Bulk export switches are unrestricted. -/
open Aeneas Aeneas.Std Result kind kind.policy_input runtime
open core.iter.traits.iterator Wasm.Kind.Link
namespace Wasm.Runtime

def view (e : Option Wasm.Kind.Link.Name) :=
  core.option.Option.as_deref (alloc.borrow.Cow.Deref Str.Insts.AllocBorrowToOwnedString) e

theorem chosen {d requested : Option Str} {e : Option Wasm.Kind.Link.Name}
    (h : Chosen d requested e) :
    view e = ok (match requested with
      | none => d
      | some s => if (CliText.bytes s).isEmpty then none else some s) := by
  cases h with
  | default => cases d <;> simp [view,core.option.Option.as_deref,alloc.borrow.Cow.deref]
  | disabled _ empty => simp [view,core.option.Option.as_deref,empty]
  | explicit s t ne get =>
    simp [view,core.option.Option.as_deref,alloc.borrow.Cow.deref,get,ne]

theorem different (e : Option Str) :
    core.cmp.PartialEq.ne.trait_default
      (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqStr)) e
      (some ctor) = ok (decide (e ≠ some ctor)) := by
  cases e <;>
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default]

def owns (o : Options) (e : Option Str) (used : Bool) :=
  !(outputFlags o).relocatable && !(outputFlags o).shared && !used &&
    decide (e ≠ some ctor) &&
      !(mentions o.exports || mentions o.export_if_defined || mentions o.undefined)

theorem command (o : Options) (e : Option Str) (used : Bool) (get : view o.module.entry = ok e) :
    runtime_cmd o used = ok (owns o e used) := by
  obtain ⟨t,found⟩ := search o.exports o.export_if_defined o.undefined
  unfold view at get
  simp only [runtime_cmd,Options.command_dtors,(access o).1,(access o).2.1,
    bind_ok,get,different,core.slice.Slice.iter,Iterator.chain.default,
    alloc.vec.IntoIteratorSharedVec.into_iter,
    found,owns]
  cases (outputFlags o).relocatable <;> cases (outputFlags o).shared <;> cases used <;>
    cases decide (e ≠ some ctor) <;> simp

#print axioms chosen
#print axioms different
#print axioms command
end Wasm.Runtime
