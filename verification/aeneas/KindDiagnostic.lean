import KindDefaults

/-! Specialize the general streaming theorem to the two worker
operands. On a relocatable link compression activates two different
diagnostics, with the workers strictly between them. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open core.iter.traits.iterator core.iter.adapters
namespace Wasm.Kind.Link

def one (enabled : Bool) (s : Str) := if enabled then some s else none

def workerText (p j : Bool) :=
  (one p (toStr "partitions")).toList ++ (one j (toStr "jobs")).toList

def workerIter := IteratorChain (IteratorIntoIterOption Str) (IteratorIntoIterOption Str)

theorem workerInputs (p j : Bool) :
    ∃ w, workers p j = ok w ∧ workerIter.Yields w (workerText p j) := by
  refine ⟨_,?_,(Iterator.Yields.ofOption (one p (toStr "partitions"))).chain
    (Iterator.Yields.ofOption (one j (toStr "jobs")))⟩
  cases p <;> cases j <;>
    simp [workers,one,core.bool.Bool.then_some,core.option.IntoIter.into_iter,
      Iterator.chain.default]

def reloc : Requests := ⟨true,false,false⟩

def exampleOptions (c n g : Bool) := options (one n (toStr "f")) c (some g)

def expected (c n g : Bool) (ws : List Str) :=
  (one c (toStr "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all")).toList ++ ws ++
  (one n (toStr "entry point specified for relocatable output file")).toList ++
  (one g (toStr "-r and --gc-sections may not be used together")).toList ++
  (one c (toStr "-r -and --compress-relocations may not be used together")).toList

theorem order (c n g : Bool) (ws : List Str) :
    display (conflict (exampleOptions c n g) reloc defined) ws = expected c n g ws := by
  have f : CliText.bytes (toStr "f") = [102#u8] := by decide +kernel
  cases c <;> cases n <;> cases g <;>
    simp [display,conflict,exampleOptions,options,one,defined,ambiguous,conditions,compression,keeps,
      reloc,names,prefer,f,slots,labels,note,expected]

theorem diagnostics (c n g p j : Bool) (b : Std.Usize) :
    let o := exampleOptions c n g
    let it := stream workerIter
    defaults (one n (toStr "f")) c (some g) = ok (o,defined) ∧
    ∃ w decision e s t, workers p j = ok w ∧
      process [.Relocatable] o defined = ok decision ∧ core.result.Result.err decision = ok e ∧
      Errors.with_workers fromName workerIter e w = ok s ∧ limit_errors fromName it s b = ok t ∧
      (Budget.adapter it).Yields t (Budget.printed (expected c n g (workerText p j)) b.val) := by
  intro o it
  refine ⟨settings _ _ _,?_⟩
  obtain ⟨w,run,h⟩ := workerInputs p j
  have len : (workerText p j).length + 13 ≤ Std.Usize.max := by
    cases p <;> cases j <;> simp [workerText,one] <;> scalar_tac
  have text : valid o.entry := by
    intro a he
    cases n <;> simp [o,exampleOptions,options,one] at he
    subst a
    decide +kernel
  obtain ⟨r,e,s,t,done,err,out,_,merge,limited,trace⟩ :=
    link workerIter w _ h len [.Relocatable] o defined text b
  refine ⟨w,r,e,s,t,run,done,err,merge,limited,?_⟩
  change e = conflict (exampleOptions c n g) reloc defined at out
  rw [out,order] at trace
  exact trace

#print axioms workerInputs
#print axioms order
#print axioms diagnostics
end Wasm.Kind.Link
