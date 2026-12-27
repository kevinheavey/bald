import LinkSlotIter
import GlobalSlot.Funs
import PartialLoop

/-! Read one pair from a returning eager loop. A successful return
suffices even when the other slots require TLS or merge processing. -/
open Aeneas Aeneas.Std Result ControlFlow Slots
open LinkReference.Slots
namespace DriverProductionApplyValue
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def Holds (n : Nat) (v : Std.U64) (flag : Std.U8)
    (vs : Slice Std.U64) (fs : Slice Std.U8) : Prop :=
  vs.val[n]? = some v ∧ fs.val[n]? = some flag

set_option linter.unusedSimpArgs false in
/-- Before visiting n the arrays are unrestricted. Afterwards later
iterations cannot overwrite either entry. -/
theorem filled {α : Type}
    {fn : core.ops.function.Fn α (Std.Usize × Std.Usize × Std.U8) (Std.U64 × Std.U8)}
    {slot : α} {s : Slice bald_elf_abi.Sym} {first : Std.Usize} {n : Nat}
    {v : Std.U64} {flag : Std.U8}
    (lo : first.val ≤ n) (hi : n < s.val.length)
    (selected : ∀ off i : Std.Usize, i.val = first.val + off.val → i.val = n →
      ∃ a, s.val[i.val]? = some a ∧ fn.call slot (off,i,a.st_info &&& 15#u8) = ok (v,flag))
    {vs vs' : Slice Std.U64} {fs fs' : Slice Std.U8}
    (vl : vs.val.length = s.val.length) (fl : fs.val.length = s.val.length)
    (run : fill_globals fn s first vs fs slot = ok (vs',fs')) :
    vs'.val[n]? = some v ∧ fs'.val[n]? = some flag := by
  have bound := lo.trans hi.le
  simp [fill_globals,core.slice.index.SliceIndexRangeFromUsizeSlice.index,bound,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  unfold fill_globals_loop at run
  refine PartialLoop.returns (fun (e,values,flags) => ∃ off : Std.Usize,
    e = cursor s first off ∧ first.val + off.val ≤ s.val.length ∧
    values.val.length = s.val.length ∧ flags.val.length = s.val.length ∧
    (n < first.val + off.val → Holds n v flag values flags))
    (fun pair => Holds n v flag pair.1 pair.2) ?_ ?_ run
  · rintro ⟨e,values,flags⟩ r ⟨off,rfl,le,lenV,lenF,prior⟩ step
    rcases le.eq_or_lt with last|more
    · simp [fill_globals_loop.body,stop last] at step
      subst r
      exact prior (by omega)
    have max := s.property
    obtain ⟨j,inc,_,hj⟩ := Straight.plusSize off 1#usize (by simp; omega)
    have succ : j.val = off.val + 1 := by simpa using hj
    obtain ⟨i,add,wrap,pos⟩ := Straight.plusSize first off (by omega)
    have inside : i.val < s.val.length := by omega
    have read := List.getElem?_eq_getElem inside
    simp [fill_globals_loop.body,LinkReference.Slots.next pos read inc succ,add,wrap,lift,
      bald_elf_abi.Sym.impl.sym_type,bind_ok,bind_tc_ok] at step
    obtain ⟨⟨a,b⟩,call,step⟩ := PartialLoop.bound step
    have vr : i.val < values.val.length := by omega
    have fr : i.val < flags.val.length := by omega
    simp [Slice.update,vr,fr,Slice.set,Slice.setAtNat] at step
    subst r
    refine ⟨j,rfl,by omega,by simpa using lenV,by simpa using lenF,?_⟩
    intro passed
    by_cases hit : i.val = n
    · obtain ⟨sym,row,answer⟩ := selected off i pos hit
      cases Option.some.inj (row.symm.trans read)
      have pairs := call.symm.trans answer
      simp only [ok.injEq,Prod.mk.injEq] at pairs
      obtain ⟨rfl,rfl⟩ := pairs
      simp [Holds,← hit,vr,fr]
    · have before := prior (by omega)
      simpa [Holds,Ne.symm hit,hit] using before
  · exact ⟨0#usize,rfl,by simpa using bound,vl,fl,by simp; omega⟩

#print axioms filled
end DriverProductionApplyValue
