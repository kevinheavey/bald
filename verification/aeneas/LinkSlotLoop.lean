import GlobalSlot.Funs
import LinkSlotIter
import LinkSlotWrites

/-! The translated loop fills both global suffixes. Its callback sees
the relative file-map offset and the original ELF symbol number. -/
open Aeneas Aeneas.Std Result ControlFlow
open Slots Slots.bald_input_types
namespace LinkReference.Slots
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Pair := SymbolValue × Std.U8
private abbrev Values := Slice SymbolValue
private abbrev Flags := Slice Std.U8

variable {α : Type} {fn : core.ops.function.Fn α (Std.Usize × Std.Usize × Std.U8) Pair}
  {slot : α} {s : Slice bald_elf_abi.Sym} {first : Std.Usize} {want : Nat → Pair}

def Computes (fn : core.ops.function.Fn α (Std.Usize × Std.Usize × Std.U8) Pair)
    (slot : α) (s : Slice bald_elf_abi.Sym) (first : Std.Usize) (want : Nat → Pair) : Prop :=
  ∀ off i : Std.Usize, i.val = first.val + off.val → i.val < s.val.length →
    ∃ a, s.val[i.val]? = some a ∧ fn.call slot (off,i,a.st_info &&& 15#u8) = ok (want i.val)

private theorem plus (x y : Std.Usize) (fits : x.val + y.val ≤ Std.Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have h := UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max_USize_eq]; exact fits)
  cases run : (x + y : Result Std.Usize) <;> simp [run] at h ⊢
  exact h

private theorem loop_run (computes : Computes fn slot s first want)
    (off : Std.Usize) (remaining : Nat) (count : first.val + off.val + remaining = s.val.length)
    (vs : Values) (fs : Flags) (vl : vs.val.length = s.val.length) (fl : fs.val.length = s.val.length) :
    ∃ vs' fs', fill_globals_loop fn (cursor s first off) first vs fs slot = ok (vs',fs') ∧
      Written vs vs' (first.val + off.val) (fun i => (want i).1) ∧
      Written fs fs' (first.val + off.val) (fun i => (want i).2) := by
  induction remaining generalizing off vs fs with
  | zero =>
    have last : first.val + off.val = s.val.length := by omega
    refine ⟨vs,fs,?_,by rw [last,← vl]; exact Written.done ..,by rw [last,← fl]; exact Written.done ..⟩
    unfold fill_globals_loop
    rw [loop.eq_1]
    simp [fill_globals_loop.body,stop last]
  | succ k ih =>
    have max := s.property
    obtain ⟨j,inc,hj⟩ := plus off 1#usize (by simp; omega)
    have val : j.val = off.val + 1 := by simpa using hj
    obtain ⟨i,add,pos⟩ := plus first off (by omega)
    have wrap : Std.Usize.wrapping_add first off = i := by
      have sum := UScalar.add_equiv first off
      rw [add] at sum
      exact (UScalar.eq_equiv_bv_eq _ _).mpr sum.2.2.symm
    have inside : i.val < s.val.length := by omega
    obtain ⟨a,read,call⟩ := computes off i pos inside
    have vr : i.val < vs.val.length := by omega
    have fr : i.val < fs.val.length := by omega
    obtain ⟨vs',fs',run,values,bytes⟩ := ih j (by omega)
      (vs.set i (want i.val).1) (fs.set i (want i.val).2)
      (by simpa using vl) (by simpa using fl)
    rw [show first.val + j.val = i.val + 1 by omega] at values bytes
    refine ⟨vs',fs',?_,?_,?_⟩
    · have step : fill_globals_loop.body fn first slot (cursor s first off) vs fs =
          ok (cont (cursor s first j,vs.set i (want i.val).1,fs.set i (want i.val).2)) := by
        generalize pair : want i.val = result at call ⊢
        obtain ⟨v,flag⟩ := result
        have both := And.intro add (show lift (Std.Usize.wrapping_add first off) = ok i by rw [wrap]; rfl)
        simp [fill_globals_loop.body,next pos read inc val,both,bald_elf_abi.Sym.impl.sym_type,
          call,Slice.update,vr,fr,Slice.set,Slice.setAtNat]
      unfold fill_globals_loop
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact run
    · rw [← pos]
      exact Written.store vr values
    · rw [← pos]
      exact Written.store fr bytes

theorem fill_suffix (computes : Computes fn slot s first want) (bound : first.val ≤ s.val.length)
    (vs : Values) (fs : Flags) (vl : vs.val.length = s.val.length) (fl : fs.val.length = s.val.length) :
    ∃ vs' fs', fill_globals fn s first vs fs slot = ok (vs',fs') ∧
      Written vs vs' first.val (fun i => (want i).1) ∧
      Written fs fs' first.val (fun i => (want i).2) := by
  obtain ⟨vs',fs',run,values,bytes⟩ := loop_run computes 0#usize
    (s.val.length - first.val) (by simp; omega) vs fs vl fl
  refine ⟨vs',fs',?_,by simpa using values,by simpa using bytes⟩
  simp [fill_globals,core.slice.index.SliceIndexRangeFromUsizeSlice.index,bound,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact run

end LinkReference.Slots
