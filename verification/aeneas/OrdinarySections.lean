import SampleSections
import RankFits
import SortLevels

/-! The sections of `SampleSections` are ordinary ones, so the theorems about the order of sections apply to them. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
set_option maxRecDepth 4000
namespace Sample
open LoadStage

theorem plain {s : Step.Section} (h : s.inputs = 1#u8) (none_ : s.script_command = none) (now : Bool)
    (small : s.flags.val.testBit 0 = true → s.flags.val.testBit 1 = true ∧ s.flags.val.testBit 28 = false)
    (filled : ∀ r, RelroNames.kept (bytes s.name) s.flags.val s.sh_type.val r now false = true → s.flags.val.testBit 0 = true ∧ s.sh_type.val ≠ 8)
    (free : bytes s.name ∉ RelroNames.tables ∧ bytes s.name ∉ RelroNames.got ∧ bytes s.name ∉ RankLink.slots ∧ bytes s.name ∉ RelroNames.plts ∧ bytes s.name ∉ [str ".plt.got",str ".plt.sec"]) (r : Std.U16) :
    RankFits.Plain now {s with rank := r} := by
  have asked_ := asked (s := {s with rank := r}) h now
  have header := no_header (s := {s with rank := r}) h none_
  obtain ⟨a,b,c,d,e⟩ := free
  refine ⟨none_,fun x => ?_,fun x => ?_,fun _ => ⟨a,b⟩,fun _ => c,fun _ x => absurd x d,fun x => ?_,fun x => absurd x e⟩
  · rcases x with x | x
    · have := (filled r.val (by simpa using asked_.symm.trans x)).1
      exact ⟨(small this).1,this,fun y => absurd ((small this).2.symm.trans y) (by decide)⟩
    · rw [header] at x; simp at x
  · exact fun y => absurd y (filled r.val (by simpa using asked_.symm.trans x)).2
  · rw [show ({s with rank := r} : Step.Section).inputs = s.inputs from rfl,no_slots h] at x; simp at x

theorem plains (now : Bool) : ∀ s ∈ outs.val, ∀ r : Std.U16, RankFits.Plain now {s with rank := r} := by
  obtain ⟨a,b,c,d,e⟩ := names
  refine each (fun r => ?_) (fun r => ?_) (fun r => ?_) (fun r => ?_) fun r => ?_
  · refine plain rfl rfl now (by decide) (fun r => ?_) (by rw [a]; decide) r
    rw [a,show note.flags.val = 2 from rfl]
    simp [RelroNames.kept]
  · refine plain rfl rfl now (by decide) (fun r => ?_) (by rw [b]; decide) r
    rw [b,show text.flags.val = 6 from rfl]
    simp [RelroNames.kept]
  · exact plain rfl rfl now (by decide) (fun r _ => by decide) (by rw [c]; decide) r
  · exact plain rfl rfl now (by decide) (fun r _ => by decide) (by rw [d]; decide) r
  · refine plain rfl rfl now (by decide) (fun r => ?_) (by rw [e]; decide) r
    rw [e,show bss.flags.val = 3 from rfl,show bss.sh_type.val = 8 from rfl]
    have : ∀ l ∈ [RelroNames.always,RelroNames.got,RelroNames.plts,RelroNames.tables,RelroNames.ifuncs,RelroNames.others], l.contains (str ".bss") = false := by decide
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at this
    obtain ⟨a,b,c,d,e,f⟩ := this
    unfold RelroNames.kept RelroNames.named
    rw [a,b,c,d,e,f]
    simp

/-- No name of at most six letters is that of an unwind table. -/
theorem short {n : Slice Std.U8} (h : n.val.length ≤ 6) : bald_layout_builtin_order.unwind_place false n = ok none := by
  have len {m : Std.Usize} (x : 6 < m.val) : ¬Slice.len n = m := fun e => absurd x (by rw [← e]; simpa using h)
  have no {s : Slice Std.U8} (x : 6 < s.val.length) :
      bald_layout_builtin_order.unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call false n s = ok false := by
    unfold bald_layout_builtin_order.unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call core.slice.Slice.starts_with
    exact ite_eq_right (by show ¬s.val.length ≤ n.val.length; omega)
  unfold bald_layout_builtin_order.unwind_place
  rw [ite_eq_right (len (by decide)),ite_eq_right (len (by decide)),ite_eq_right Bool.false_ne_true,ite_eq_right (len (by decide))]
  simp only [lift,bind_ok]
  rw [no (by simp),bind_ok,ite_eq_right Bool.false_ne_true,no (by simp),bind_ok,ite_eq_right Bool.false_ne_true,no (by simp),bind_ok,ite_eq_right Bool.false_ne_true]

end Sample
