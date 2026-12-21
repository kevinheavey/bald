import KindDiagnostic

/-! With default collection and no workers the two compression
errors are the whole stream. Only budget one replaces the second. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open core.iter.traits.iterator
namespace Wasm.Kind.Link

def debugMessage :=
  toStr "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all"

def relocMessage := toStr "-r -and --compress-relocations may not be used together"

theorem compressionErrors (b : Std.Usize) :
    let o := options none true none
    let it := stream workerIter
    defaults none true none = ok (o,defined) ∧
    ∃ w err s t, workers false false = ok w ∧
      process [.Relocatable] o defined = ok (.Err err) ∧
      Errors.with_workers fromName workerIter (some err) w = ok s ∧
      limit_errors fromName it s b = ok t ∧
      (Budget.adapter it).Yields t [debugMessage,if b.val = 1 then Budget.stop else relocMessage] := by
  intro o it
  obtain ⟨w,run,seq⟩ := workerInputs false false
  have zero : workerText false false = [] := rfl
  rw [zero] at seq
  let err : Errors := ⟨o,reloc,false⟩
  have merged : display (some err) [] = [debugMessage,relocMessage] := by
    simp [display,err,o,options,conditions,compression,keeps,reloc,names,prefer,
      slots,labels,note,debugMessage,relocMessage]
  have cap : (display (some err) []).length ≤ Std.Usize.max := by
    rw [merged]; simp only [List.length_cons,List.length_nil]; scalar_tac
  obtain ⟨s,t,build,limited,out⟩ := budget workerIter w [] seq (some err) b cap
  refine ⟨settings _ _ _,w,err,s,t,run,?_,build,limited,?_⟩
  · rw [process,start,bind_ok,history,bind_ok,validate,verdict]
    rfl
  · rw [merged,Budget.printed] at out
    by_cases one : b.val = 1
    · simpa [one] using out
    have other : ¬ (0 < b.val ∧ b.val ≤ 1) := by omega
    simpa [one,other] using out

#print axioms compressionErrors
end Wasm.Kind.Link
