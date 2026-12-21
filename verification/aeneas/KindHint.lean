import KindPoll

/-! Observations before and after a read. The producer's call
counter and both bounds are exact at every index, with no finite
unwinding or allocation of the entire range. -/
open Aeneas Aeneas.Std Result probe
open core.iter.traits.iterator core.iter.adapters
namespace Wasm.Kind.Probe
open Budget

def Exact (res : Result (Std.Usize × Option Std.Usize)) (count : Nat) :=
  ∃ m, res = ok (m,some m) ∧ m.val = count

theorem remaining (n b : Std.Usize) (t : Nat) (s : Output) (valid : At n b t s) :
    Exact (reader.size_hint s) (reported n b - t) := by
  obtain ⟨i,left,rfl,_,hint⟩ := valid
  obtain ⟨d,run,len⟩ := core.iter.range.IteratorRange.size_hint.usize ⟨i,n⟩
  obtain ⟨m,step,eq⟩ := take.IteratorTake.size_hint.exact (IteratorEnumerate producer)
    ⟨⟨⟨⟨i,n⟩,i⟩,i⟩,left⟩ d run
  exact ⟨m,step,by simpa [len] using eq.trans (by simpa [len] using hint)⟩

theorem first (n b : Std.Usize) : Exact (probe.hint n b) (reported n b) := by
  obtain ⟨s,h,valid⟩ := initial n b
  rw [probe.hint,h,bind_ok]
  exact remaining n b 0 s valid

theorem observe (n b : Std.Usize) (t : Nat) :
    ∃ s curr out next, stream n b = ok s ∧ (consumed s).val = 0 ∧
      skip s t = ok curr ∧ (consumed curr).val = min t (reported n b) ∧
      Exact (reader.size_hint curr) (reported n b - t) ∧
      reader.next curr = ok (out,next) ∧ Gives n b t out ∧
      (consumed next).val = min (t+1) (reported n b) ∧
      Exact (reader.size_hint next) (reported n b - (t+1)) := by
  obtain ⟨s,h,zero⟩ := initial n b
  obtain ⟨curr,run,okCurr⟩ := reach n b t s zero
  obtain ⟨out,next,step,line,okNext⟩ := nextLine n b t curr okCurr
  exact ⟨_,_,_,_,h,by simpa using calls _ _ _ _ zero,run,calls _ _ _ _ okCurr,
    remaining _ _ _ _ okCurr,step,line,calls _ _ _ _ okNext,remaining _ _ _ _ okNext⟩

#print axioms remaining
#print axioms first
#print axioms observe

end Wasm.Kind.Probe
