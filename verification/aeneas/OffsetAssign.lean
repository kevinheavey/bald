import SectionAppend
import LoopRounds

/-! The offsets that inputs get after a sort. `offsets::assign` is the whole of
`RunPacking.pack` from offset 0, so a new order places its inputs as binning
places them one by one. A new order can need more padding than the old one, so
the end is checked again. -/
open Aeneas Aeneas.Std Result
namespace OffsetAssign
open bald_layout_bin_serial
open RunPacking (up Item pack)
open AlignUp
open bald_arithmetic.offsets (assign assign_loop assign_loop.body)

abbrev Row := Std.U64 × Std.U64

/-- How far an input advances its output section, and its alignment. -/
def item (x : Row) : Item := ⟨x.2.val,x.1.val⟩

/-- Each input ends below 2^64, and so does the padding before it. -/
def Fits : Nat → List Item → Prop
  | _, [] => True
  | n, x :: xs => n + (x.align - 1) < 2^64 ∧ up x.align n + x.room < 2^64 ∧ Fits (up x.align n + x.room) xs

/-- The offsets and the size, or an error if the inputs do not fit. -/
structure Assigned (n : Nat) (xs : List Row) (r : core.result.Result Std.U64 Str) (new : List Row) : Prop where
  fits : (∀ x ∈ xs, Power x.2) → Fits n (xs.map item) →
    ∃ size, r = .Ok size ∧ (new.map (·.1.val),size.val) = pack n (xs.map item) ∧ new.map Prod.snd = xs.map Prod.snd
  fails : ¬((∀ x ∈ xs, Power x.2) ∧ Fits n (xs.map item)) → ∃ s, r = .Err s

private theorem power (a : Std.U64) : a.val.isPowerOfTwo ↔ Power a := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_,h⟩
    have := a.hBounds
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by rw [← h]; scalar_tac)
  · rintro ⟨k,_,h⟩
    exact ⟨k,h⟩

private theorem made (a : Std.U64) :
    bald_arithmetic.Pow2Alignment.new a = ok (if a.val.isPowerOfTwo then some a else none) := by
  unfold bald_arithmetic.Pow2Alignment.new
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,decide_eq_true_eq]
  split <;> rfl

private theorem over (s : Slice Row) (i : Nat) (h : s.val.length ≤ i) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have past : ¬ i < s.val.length := by omega
  simp [core.slice.iter.IteratorIterMut.next,past]

private theorem next (s : Slice Row) (i : Nat) (h : i < s.val.length) : ∃ back,
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩,back) ∧
      (∀ it x, back it (some x) = ⟨it.slice.setAtNat i x,it.i⟩) := by
  refine ⟨fun it x => match x with | none => it | some x => ⟨it.slice.setAtNat i x,it.i⟩,?_,fun _ _ => rfl⟩
  simp [core.slice.iter.IteratorIterMut.next,h]
  constructor
  · rfl
  · funext it x
    cases x <;> rfl

private theorem walk (s : Slice Row) : ∀ (xs : List Row) (i : Nat) (n : Std.U64)
    (back : core.slice.iter.IterMut Row → core.slice.iter.IterMut Row), s.val.drop i = xs → i ≤ s.val.length →
    ∃ r it last new, assign_loop ⟨s,i⟩ back n = ok (r,it) ∧ it = back last ∧
      ((∃ z, r = .Ok z) → last.slice.val = s.val.take i ++ new) ∧ Assigned n.val xs r new := by
  intro xs
  induction xs with
  | nil =>
    intro i n back start le
    have past := List.drop_eq_nil_iff.mp start
    refine ⟨.Ok n,_,⟨s,i⟩,[],LoopRounds.last ?_,rfl,fun _ => by simp [List.take_of_length_le past],?_⟩
    · simp only [assign_loop.body,over s i past,bind_ok,uncurry]
    · exact ⟨fun _ _ => ⟨n,rfl,rfl,rfl⟩,fun no => (no ⟨by simp,trivial⟩).elim⟩
  | cons x xs ih =>
    intro i n back start le
    have inside : i < s.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at start
      cases start
    rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at start
    obtain ⟨put,step,puts⟩ := next s i inside
    rw [start.1] at step
    obtain ⟨room,a⟩ := x
    by_cases pow : a.val.isPowerOfTwo
    · have pow' := (power a).mp pow
      obtain ⟨p,run,value⟩ := SectionAppend.placed n a room pow'
      split at value
      · rename_i fits
        obtain ⟨o,e,rfl,ov,ev⟩ := value
        obtain ⟨r,it,last,new,rest,same,whole,done_⟩ := ih (i+1) e
          (fun im => back (put im (some (o,a)))) start.2 (by omega)
        refine ⟨r,it,put last (some (o,a)),(o,a) :: new,(LoopRounds.more ?_).trans rest,same,?_,?_⟩
        · simp only [assign_loop.body,step,bind_ok,uncurry,made,pow,ite_true,run,core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch]
        · intro good
          rw [puts]
          have := whole good
          have put_ : (last.slice.setAtNat i (o,a)).val = last.slice.val.set i (o,a) := by simp [Slice.setAtNat]
          have short : (s.val.take i).length = i := List.length_take_of_le (Nat.le_of_lt inside)
          rw [put_,this,List.take_add_one,List.getElem?_eq_getElem inside,List.append_assoc,List.set_append,short,
            ite_eq_right (Nat.lt_irrefl i),Nat.sub_self]
          rfl
        · constructor
          · intro pows more
            obtain ⟨size,rfl,packed,aligns⟩ := done_.fits (fun y m => pows y (List.mem_cons_of_mem _ m))
              (by rw [ev]; exact more.2.2)
            refine ⟨size,rfl,?_,by simp [aligns]⟩
            rw [ev] at packed
            simp only [List.map_cons,pack,item,← packed,ov]
          · intro no
            refine done_.fails fun both => no ⟨?_,fits.1,fits.2,?_⟩
            · intro y m
              rcases List.mem_cons.mp m with rfl | m
              · exact pow'
              · exact both.1 y m
            · simp only [item]
              rw [← ev]
              exact both.2
      · rename_i no
        obtain ⟨m,rfl⟩ := value
        refine ⟨.Err m,_,put ⟨s,i+1⟩ (some (room,a)),[],LoopRounds.last ?_,rfl,(fun ⟨_,h⟩ => by cases h),
          ⟨fun _ more => (no ⟨more.1,more.2.1⟩).elim,fun _ => ⟨m,rfl⟩⟩⟩
        simp only [assign_loop.body,step,bind_ok,uncurry,made,pow,ite_true,run,core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        simp [core.convert.FromSame.from]
    · refine ⟨.Err (toStr "section alignment is not a power of two"),_,put ⟨s,i+1⟩ (some (room,a)),[],
        LoopRounds.last ?_,rfl,(fun ⟨_,h⟩ => by cases h),
        ⟨fun pows _ => (pow ((power a).mpr (pows _ List.mem_cons_self))).elim,fun _ => ⟨_,rfl⟩⟩⟩
      simp only [assign_loop.body,step,bind_ok,uncurry,made,pow,ite_false,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      simp [core.convert.FromSame.from]

/-- `assign` gives the offsets of `RunPacking.pack` and its end if they fit in
64 bits, and otherwise an error. -/
theorem assign_exact (inputs : Slice Row) :
    ∃ r new, assign inputs = ok (r,new) ∧ Assigned 0 inputs.val r new.val := by
  obtain ⟨r,it,last,new,run,same,whole,done_⟩ := walk inputs inputs.val 0 0#u64 (fun im => im) (by simp) (by simp)
  refine ⟨r,it.slice,?_,?_⟩
  · simp only [assign,MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      core.slice.Slice.iter_mut,bind_ok,uncurry,run]
  · refine ⟨fun pows fits => ?_,done_.fails⟩
    obtain ⟨size,rfl,rest⟩ := done_.fits pows fits
    refine ⟨size,rfl,?_⟩
    rw [same,whole ⟨size,rfl⟩]
    simpa using rest

/-- Every input is aligned and inside its output section, and ends before the
next one starts. -/
theorem assign_apart {inputs new : Slice Row} {size : Std.U64} (run : assign inputs = ok (.Ok size,new)) :
    (∀ e ∈ (inputs.val.map item).zip (new.val.map (·.1.val)),
      e.2 % e.1.align = 0 ∧ e.2 + e.1.room ≤ size.val) ∧
    ((inputs.val.map item).zip (new.val.map (·.1.val))).Pairwise fun a b => a.2 + a.1.room ≤ b.2 := by
  obtain ⟨r,new',run',done_⟩ := assign_exact inputs
  have eq := run.symm.trans run'
  simp only [ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  by_cases good : (∀ x ∈ inputs.val, Power x.2) ∧ Fits 0 (inputs.val.map item)
  · obtain ⟨z,same,packed,_⟩ := done_.fits good.1 good.2
    cases same
    have pos : ∀ x ∈ inputs.val.map item, 0 < x.align := by
      intro x m
      obtain ⟨y,there,rfl⟩ := List.mem_map.mp m
      exact (good.1 y there).pos
    have offsets := congrArg Prod.fst packed
    have stop := congrArg Prod.snd packed
    simp only at offsets stop
    rw [offsets,stop]
    exact ⟨fun e m => (RunPacking.pack_fits 0 _ pos e m).2,RunPacking.pack_ordered 0 _ pos⟩
  · obtain ⟨_,no⟩ := done_.fails good
    cases no

#print axioms assign_exact
#print axioms assign_apart
end OffsetAssign
