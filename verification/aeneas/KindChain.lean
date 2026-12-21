import KindRules

/-! Characterize the lazy iterator returned by Errors::with_workers.
The first rule precedes the entire worker stream. The other twelve
rules follow that stream in the original order. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open core.iter.traits.iterator core.iter.traits.collect core.iter.adapters
open link.Errors.with_workers
namespace Wasm.Kind.Link

def note (x : Slot) : Option Str := if x.1 then some x.2 else none

def absent : Slot := (false,toStr "")

def row : Option Errors → Array Slot 13#usize
  | none => Array.repeat 13#usize absent
  | some e => tableOf e

def before : Option Errors → Slot
  | none => absent
  | some e => (compression e.options,labels.headD (toStr ""))

def later : Option Errors → List Slot
  | none => List.replicate 12 absent
  | some e => (slots e).drop 1

theorem divide (e : Option Errors) : (row e).val = before e :: later e := by
  cases e <;> rfl

abbrev source := core.array.iter.IntoIter Slot 13#usize
abbrev fromName := core.convert.FromSame Str
abbrev rows := IteratorIntoIterArray Slot 13#usize

variable {I : Type} (it : Iterator I Str)

abbrev callback := closure.Insts.CoreOpsFunctionFnMutTuplePairBoolShared1StrOption fromName it

abbrev callbackOnce := closure.Insts.CoreOpsFunctionFnOnceTuplePairBoolShared1StrOption fromName it

abbrev stream := IteratorChain
  (IteratorChain (IteratorIntoIterOption Str) it)
  (IteratorFilterMap rows (callback it))

def joined (e : Option Errors) (ws : I) :
    chain.Chain (chain.Chain (core.option.IntoIter Str) I)
      (filter_map.FilterMap source (closure Str I)) :=
  ⟨some ⟨some ⟨note (before e)⟩,ws⟩,⟨⟨later e⟩,()⟩⟩

theorem choose (x : Slot) :
    (callback it).call_mut () x = ok (note x,()) ∧
    (callbackOnce it).call_once () x = ok (note x) := by
  obtain ⟨b,s⟩ := x
  cases b <;> simp [note,
    closure.Insts.CoreOpsFunctionFnMutTuplePairBoolShared1StrOption.call_mut,
    closure.Insts.CoreOpsFunctionFnOnceTuplePairBoolShared1StrOption.call_once,
    closure.Insts.CoreOpsFunctionFnTuplePairBoolShared1StrOption.call,core.bool.Bool.then,
    closure.closure.Insts.CoreOpsFunctionFnOnceTupleT.call_once,core.convert.FromSame.from]

theorem selectRow (e : Option Errors) :
    core.option.Option.map
      P.Insts.CoreOpsFunctionFnOnceTupleErrorsArrayPairBoolSharedStaticStr13 e Errors.rules =
      ok (e.map tableOf) := by
  cases e <;> simp [core.option.Option.map,
    P.Insts.CoreOpsFunctionFnOnceTupleErrorsArrayPairBoolSharedStaticStr13.call_once,rules]

theorem build (e : Option Errors) (ws : I) :
    Errors.with_workers fromName it e ws = ok (joined e ws) := by
  have initial : core.option.Option.unwrap_or (e.map tableOf)
      (Array.repeat 13#usize (false,toStr "")) = row e := by cases e <;> rfl
  have first := (choose it (before e)).2
  rw [Errors.with_workers,selectRow,bind_ok]
  simp only [initial,lift,bind_ok,core.array.iter.IntoIter.into_iter,divide,
    core.array.iter.IntoIter.next,uncurry,core.option.Option.and_then,
    core.option.IntoIter.into_iter,Iterator.chain.default,IntoIterator.Blanket.into_iter,
    Iterator.filter_map.default,joined]
  change closure.Insts.CoreOpsFunctionFnOnceTuplePairBoolShared1StrOption.call_once
    fromName it () (before e) = _ at first
  rw [first,bind_ok]

def ordered (e : Option Errors) (xs : List Str) :=
  (note (before e)).toList ++ xs ++ (later e).filterMap note

theorem workerLines (e : Option Errors) (w : I) (xs : List Str) (h : it.Yields w xs) :
    ∃ s, Errors.with_workers fromName it e w = ok s ∧ (stream it).Yields s (ordered e xs) := by
  refine ⟨_,build it e w,?_⟩
  have tail := (Iterator.Yields.ofArray 13#usize (later e)).filterMap
    (callback it) () note (fun x _ => (choose it x).1)
  exact ((Iterator.Yields.ofOption _).chain h).chain tail

#print axioms divide
#print axioms choose
#print axioms selectRow
#print axioms build
#print axioms workerLines
end Wasm.Kind.Link
