import MarkSparse
import MarkRange
import MarkIterator
import MarkSegment

/-! The word loop has three paths. It skips zeros, extends by an entire
range for a full mask, and drains the set bits otherwise. The monitored
copy checks the complete batch against the reserve before extending. -/
open Aeneas Aeneas.Std Result bitmap alloc.vec
open core.iter.traits.iterator core.iter.traits.collect core.iter.adapters
namespace Wasm.Marks

abbrev WIter := enumerate.Enumerate (core.slice.iter.Iter Std.U64)
abbrev nextWord := enumerate.IteratorEnumerate.next (IteratorSliceIter Std.U64)

def wordStep (watch : Bool) (cap r len : Std.Usize) (it : WIter) (v : Output) :=
  if watch then Reachable.audit_bits_loop0_loop0.body cap r len it v
  else Reachable.materialize_bits_loop0_loop0.body r len it v

theorem endWords (watch : Bool) (cap r len : Std.Usize) (it : WIter) (v : Output)
    (stop : nextWord it = ok (none,it)) :
    wordStep watch cap r len it v = ok (.done v) := by
  cases watch <;> simp [wordStep,Reachable.audit_bits_loop0_loop0.body,
    Reachable.materialize_bits_loop0_loop0.body,stop]

theorem skip (watch : Bool) (cap r len k : Std.Usize) (it more : WIter) (v : Output)
    (step : nextWord it = ok (some (k,0#u64),more)) :
    wordStep watch cap r len it v = ok (.cont (more,v)) := by
  cases watch <;> simp [wordStep,Reachable.audit_bits_loop0_loop0.body,
    Reachable.materialize_bits_loop0_loop0.body,step,lift]

theorem sameGenerator :
    Reachable.audit_bits.closure.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize =
      generator := rfl

theorem chosenRange (watch : Bool) (cap r len k : Std.Usize)
    (it more : WIter) (v : Output) (w : Std.U64)
    (step : nextWord it = ok (some (k,w),more))
    (nz : w ≠ 0#u64) (valid : k.val < span len.val)
    (pad : ∀ i ∈ hot w.bv, k.val*64+i < len.val)
    (space : v.val.length + (hot w.bv).length ≤ cap.val) :
    ∃ out, wordStep watch cap r len it v = ok (.cont (more,out)) ∧
      project out = project v ++ row r.val (part k.val w) := by
  obtain ⟨a,b,u,t,mul,sub,pick,back,av,uv,tv,lt,ends⟩ := bounds len k valid
  have maskEq := right t lt
  rw [tv] at maskEq
  have lenFits : len.val ≤ Usize.max := by scalar_tac
  by_cases full : w = asWord (mask u.val)
  · have small : u.val ≤ 64 := by omega
    have word : w.bv = mask u.val := congrArg UScalar.bv full
    rw [word,interval u.val small,List.length_range] at space
    obtain ⟨total,inc,enough⟩ := reserve v u cap space
    obtain ⟨e,add,ev⟩ := returned (Std.Usize.add_spec (x := a) (y := u) (by omega))
    obtain ⟨out,write,actual⟩ := extend r a e v u.val (by omega) (by scalar_tac)
    refine ⟨out,?_,?_⟩
    · dsimp only [sequence,mapped,rangeIt,generator] at write
      cases watch <;> simp only [wordStep,Bool.false_eq_true,↓reduceIte,
        Reachable.audit_bits_loop0_loop0.body,Reachable.materialize_bits_loop0_loop0.body,
        step,bind_ok,uncurry,nz,OverflowMode.mulSize mul,OverflowMode.subSize sub,
        lift,pick,OverflowMode.subSize back,maskEq,← full,OverflowMode.addSize inc,
        massert,enough,OverflowMode.addSize add,Iterator.map.default,sameGenerator,
        generator]
      all_goals simp [write]
    · rw [actual,part,word,offset _ _ small,av]
  · have validCol : ∀ i ∈ hot w.bv, a.val+i ≤ Usize.max := by
      intro i on
      have := pad i on
      omega
    obtain ⟨out,run,get⟩ := drain watch cap r a v w validCol space
    refine ⟨out,?_,by rw [get,part,av]⟩
    have calls := sparseCalls cap r a v w
    cases watch <;> simp only [wordStep,Bool.false_eq_true,↓reduceIte,
      Reachable.audit_bits_loop0_loop0.body,Reachable.materialize_bits_loop0_loop0.body,
      step,bind_ok,uncurry,nz,OverflowMode.mulSize mul,OverflowMode.subSize sub,
      lift,pick,OverflowMode.subSize back,maskEq,full,calls]
    all_goals simp [run]

#print axioms endWords
#print axioms skip
#print axioms sameGenerator
#print axioms chosenRange
end Wasm.Marks
