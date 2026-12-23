import RuntimeFinish
import RuntimeStart
import RuntimeAbi
import RuntimeMetadata
import RuntimeCustom
import RuntimeCommand

/-! The flags selected by any switch history reach the actual readers.
No restriction on the export vectors or on the order of the globals
is needed. The bound on metadata strings is Rust's native size limit. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link runtime
open Wasm.Kind Wasm.Kind.Link
namespace Wasm.Runtime

def accepted (q : Requests) (f : ThreadRequests) (g : Option Bool) (s : Strip) (z : Bool) :=
  conflict f = false ∧ invalid q f g s z = false

theorem allowed (o : Options) (xs : List Flag) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (z p : Bool) (t : Overrides) :
    (∃ v, finish o xs f g s z p t = ok (.accepted v)) ↔ accepted (state xs empty) f g s z := by
  simp only [progress,accepted]
  split <;> rename_i h
  · simp [h]
  split <;> rename_i k <;> simp [h,k]

def dispatch (q : Requests) (o : Options) (used : Bool) :=
  !q.relocatable && !q.shared && !used &&
    !(mentions o.exports || mentions o.export_if_defined || mentions o.undefined)

theorem defaultCommand (o : Options) (q : Requests) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (z p : Bool) (t : Overrides) (used : Bool) (legit : accepted q f g s z) :
    runtime_cmd (installed o f q g s z p t) used = ok (dispatch q o used) := by
  let v := installed o f q g s z p t
  have get : view v.module.entry = ok (entry q) := by
    change view ((entry q).map .Borrowed) = _
    cases entry q <;> simp [view,core.option.Option.as_deref,alloc.borrow.Cow.deref]
  rw [command v _ used get,owns,(recovered o f q g s z p t legit.1 legit.2).1]
  have distinct : toStr "_start" ≠ ctor := by
    intro h
    have e := CliText.same.mp h
    revert e
    decide +kernel
  cases h : q.relocatable <;> cases k : q.shared <;>
    simp [dispatch,entry,h,k,distinct,v,installed]

theorem consumers (o : Options) (xs : List Flag) (f : ThreadRequests) (g : Option Bool)
    (s : Strip) (z p : Bool) (t : Overrides) (legit : accepted (state xs empty) f g s z)
    (fit : bounded o.keep_sections.keys) :
    let q := state xs empty
    ∃ v, finish o xs f g s z p t = ok (.accepted v) ∧
      runtime_gc v = ok (active q g,p && active q g) ∧
      (∀ used, runtime_cmd v used = ok (dispatch q o used)) ∧
      (∀ label, runtime_custom v label = ok (ordinary label && (keeps s || !dwarf label))) ∧
      (∀ label, runtime_metadata v label = ok (!all s || namedKey o label)) ∧
      (∀ globals, runtime_start v globals =
        ok (prefer q && !f.shared_memory && globals.val.any candidate)) ∧
      ∀ i : Std.Usize, i.val < 6 → ∃ mask : Std.U8, mask.val = 2 ^ i.val ∧
        runtime_abi v i = ok (mask,present (prefer q) (f.shared_memory || f.cooperative) i.val,
          spelling f.cooperative i.val) := by
  intro q
  let v := installed o f q g s z p t
  have same : outputFlags v = q ∧ thread v = f := recovered o f q g s z p t legit.1 legit.2
  refine ⟨v,?_,collection o q f g s z p t,fun used => defaultCommand _ _ _ _ _ _ _ _ used legit,
    fun label => custom v s z label rfl,fun label => metadata v s z label rfl fit,?_,?_⟩
  · simp [progress,legit.1,legit.2,v,q]
  · intro globals
    simp only [startup,same.1,same.2]
  · intro i hi
    simpa only [tls,same.1,same.2] using abi v i hi

#print axioms allowed
#print axioms defaultCommand
#print axioms consumers
end Wasm.Runtime
