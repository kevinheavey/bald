import ExportLayout
import PartialLoop
import ParseRun

/-! How Bald's export planner fills the address table: one row for each ordinal from the lowest one on. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export
open PartialLoop (bound returns next_element got got_mut)
open ParseRun (same branched)
namespace ExportSlots
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem less16 {a b c : Std.U16} (h : a - b = ok c ∨ lift (Std.U16.wrapping_sub a b) = ok c) (le : b.val ≤ a.val) : c.val = a.val-b.val := by
  rcases h with h | h
  · obtain ⟨z,run,is⟩ := Straight.result (Std.U16.sub_spec le)
    rw [h] at run; cases same run; exact is.1
  · rw [← same h]
    have top : a.val < 65536 := a.hmax
    have is := Std.U16.wrapping_sub_val_eq a b
    rw [show UScalar.size .U16 = 65536 by rw [UScalar.size_def]; rfl] at is
    omega

theorem next_size (n : Std.Usize) (h : n.val < 65536) : (Std.Usize.wrapping_add n 1#usize).val = n.val+1 := by
  rw [Std.Usize.wrapping_add_val_eq]
  refine Nat.mod_eq_of_lt ?_
  rw [UScalar.size_def]
  simp only [UScalarTy.numBits]
  rcases System.Platform.numBits_eq with w | w <;> rw [w] <;> change n.val+1 < _ <;> omega

theorem added64 {x y z : Std.U64} (h : U64.checked_add x y = some z) : z.val = x.val+y.val := by
  have total := U64.checked_add_bv_spec x y
  rw [h] at total
  exact total.2.1

/-- The place after a string and its zero. -/
theorem after_ok {at_ : Std.U64} {text : Slice Std.U8} {v} (ran : after_string at_ text = ok (.Ok v)) :
    v.val = at_.val+text.val.length+1 := by
  unfold after_string at ran
  simp only [lift,bind_ok] at ran
  cases one : U64.checked_add at_ (UScalar.cast .U64 (Slice.len text)) with
  | none => simp [one,core.option.Option.and_then,core.option.Option.ok_or_else,
      after_string.closure_1.Insts.CoreOpsFunctionFnOnceTupleDiagnostic,after_string.closure_1.Insts.CoreOpsFunctionFnOnceTupleDiagnostic.call_once,malformed] at ran
  | some x =>
    cases two : U64.checked_add x 1#u64 with
    | none => simp [one,two,core.option.Option.and_then,core.option.Option.ok_or_else,after_string.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
        after_string.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,after_string.closure_1.Insts.CoreOpsFunctionFnOnceTupleDiagnostic,
        after_string.closure_1.Insts.CoreOpsFunctionFnOnceTupleDiagnostic.call_once,malformed] at ran
    | some y =>
      simp [one,two,core.option.Option.and_then,core.option.Option.ok_or_else,after_string.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
        after_string.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once] at ran
      have a := added64 one
      have b := added64 two
      rw [ParseRun.widened64] at a
      rw [← ran,b,a]
      rfl

theorem copied {text : Slice Std.U8} {v} (ran : alloc.slice.Slice.to_vec core.clone.CloneU8 text = ok v) : v.val = text.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 text fun _ _ => rfl)
  rw [ran] at run; cases same run; subst is; rfl

theorem cloned {a b : bstr.bstring.BString} (ran : bstr.bstring.BString.Insts.CoreCloneClone.clone a = ok b) : b.bytes.val = a.bytes.val := by
  unfold bstr.bstring.BString.Insts.CoreCloneClone.clone at ran
  obtain ⟨v,run,ran⟩ := bound ran
  cases same ran
  unfold alloc.vec.CloneVec.clone at run
  obtain ⟨w,run',is⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := a.bytes.slice) fun _ _ => rfl)
  obtain ⟨_,go,run⟩ := bound run
  rw [run'] at go
  cases same go
  cases same run
  subst is; rfl

/-- The row of an export. -/
structure Stands (g : FunctionPlan (Slice Std.U8)) (e : Entry) : Prop where
  named : g.name.val = e.name.bytes.val
  leads : match g.destination with
    | .Local t => e.forwarder = none ∧ t.map (·.val) = e.target.map (·.bytes.val)
    | .Forward n _ => ∃ m, e.forwarder = some m ∧ n.bytes.val = m.bytes.val

abbrev Slots := List (Option (FunctionPlan (Slice Std.U8)))

/-- Each export has the row of its ordinal, and no other row is used. -/
structure Rows (base : Nat) (exports : List Entry) (slots : Slots) : Prop where
  low : ∀ e ∈ exports, base ≤ e.ordinal.val
  all : ∀ e ∈ exports, ∃ g, slots[e.ordinal.val-base]? = some (some g) ∧ Stands g e
  used : ∀ i g, slots[i]? = some (some g) → ∃ e ∈ exports, e.ordinal.val = base+i ∧ Stands g e
  once : (exports.map (·.ordinal.val)).Nodup

/-- The lowest ordinal and the number of rows. -/
theorem range_ok {exports : Slice Entry} {base : Std.U16} {count : Std.Usize} (ran : ordinal_range exports = ok (base,count)) :
    (∀ e ∈ exports.val, base.val ≤ e.ordinal.val ∧ e.ordinal.val < base.val+count.val) ∧ base.val+count.val ≤ 65536 := by
  unfold ordinal_range at ran
  obtain ⟨b,empty,ran⟩ := bound ran
  have empty : b = decide (exports.val.length = 0) := by
    have := same empty
    rw [← this]
  rcases ParseRun.tested ran with ⟨none_,ran⟩ | ⟨some_,ran⟩
  · cases same ran
    have none_ : exports.val = [] := by simpa [empty] using none_
    simp [none_]
  · obtain ⟨it,start,ran⟩ := bound ran
    cases same start
    obtain ⟨⟨lo,hi⟩,run,ran⟩ := bound ran
    have ends : ∀ e ∈ exports.val, lo.val ≤ e.ordinal.val ∧ e.ordinal.val ≤ hi.val := by
      unfold ordinal_range_loop at run
      refine returns (inv := fun (s : core.slice.iter.Iter Entry × Std.U16 × Std.U16) => s.1.slice = exports ∧
        ∀ e ∈ exports.val.take s.1.i, s.2.1.val ≤ e.ordinal.val ∧ e.ordinal.val ≤ s.2.2.val)
        (post := fun r => ∀ e ∈ exports.val, r.1.val ≤ e.ordinal.val ∧ e.ordinal.val ≤ r.2.val) ?_ ⟨rfl,by simp⟩ run
      rintro ⟨it,lo,hi⟩ r ⟨is,seen⟩ step
      dsimp only at is seen
      simp only [ordinal_range_loop.body] at step
      obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
      obtain ⟨kept,last,more⟩ := next_element _ next
      cases o with
      | none =>
        cases same step
        have := (last rfl).1
        simp only [is] at this seen
        rwa [List.take_of_length_le this] at seen
      | some e =>
        obtain ⟨at_,i_⟩ := more e rfl
        simp only [lift,bind_ok] at step
        cases same step
        refine ⟨kept.trans is,fun x mem => ?_⟩
        simp only [is] at at_ seen
        dsimp only at mem i_
        simp only [i_,List.take_add_one,at_,Option.toList_some,List.mem_append,List.mem_singleton] at mem
        have a : (core.cmp.impls.OrdU16.min lo e.ordinal).val = min lo.val e.ordinal.val := by
          simp only [core.cmp.impls.OrdU16.min]; split <;> scalar_tac
        have b : (core.cmp.impls.OrdU16.max hi e.ordinal).val = max hi.val e.ordinal.val := by
          simp only [core.cmp.impls.OrdU16.max]; split <;> scalar_tac
        simp only [a,b]
        rcases mem with mem | is
        · have := seen x mem; omega
        · rw [is]; omega
    have full : exports.val ≠ [] := by simpa [empty] using some_
    obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil _ full
    have order := ends e mem
    obtain ⟨i,less,ran⟩ := bound ran
    have less : i.val = hi.val-lo.val := less16 (by first | exact .inl less | exact .inr less) (by omega)
    simp only [lift,bind_ok] at ran
    have wide : (core.convert.num.FromUsizeU16.from i).val = i.val := by simp
    have high := hi.hmax
    have top : hi.val < 65536 := hi.hmax
    obtain ⟨n,more,ran⟩ : ∃ n : Std.Usize, n.val = i.val+1 ∧ ok (lo,n) = ok (base,count) := by
      first
      | obtain ⟨n,add,ran⟩ := bound ran
        exact ⟨n,by have := ParseRun.plus add; simpa [wide] using this,ran⟩
      | exact ⟨_,by rw [next_size _ (by rw [wide]; omega),wide],ran⟩
    cases same ran
    exact ⟨fun e mem => by have := ends e mem; omega,by omega⟩

theorem slots_ok {exports : Slice Entry} {base : Std.U16} {count : Std.Usize} {v}
    (low : ∀ e ∈ exports.val, base.val ≤ e.ordinal.val) (ran : functions_by_ordinal exports base count = ok (.Ok v)) :
    Rows base.val exports.val v.val ∧ v.val.length = count.val := by
  unfold functions_by_ordinal at ran
  obtain ⟨empty,start,ran⟩ := bound ran
  obtain ⟨w,run,none_,len⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption
    (FunctionPlan.Insts.CoreCloneClone (alloc.rcs.arc.Arc.Insts.CoreCloneClone (Slice Std.U8) core.alloc.AllocatorCloneGlobal))) none count rfl)
  rw [start] at run; cases same run
  obtain ⟨it,start,ran⟩ := bound ran
  cases same start
  unfold functions_by_ordinal_loop at ran
  refine returns (inv := fun (s : core.slice.iter.Iter Entry × alloc.vec.Vec _) => s.1.slice = exports ∧
      Rows base.val (exports.val.take s.1.i) s.2.val ∧ s.2.val.length = count.val)
    (post := fun r => ∀ v, r = .Ok v → Rows base.val exports.val v.val ∧ v.val.length = count.val) ?_ ⟨rfl,?_,len⟩ ran v rfl
  · rintro ⟨it,slots⟩ r ⟨is,rows,size⟩ step
    dsimp only at is rows size
    simp only [functions_by_ordinal_loop.body] at step
    obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
    obtain ⟨kept,last,more⟩ := next_element _ next
    cases o with
    | none =>
      cases same step
      have := (last rfl).1
      rw [is] at this
      rw [List.take_of_length_le this] at rows
      intro v eq; cases eq
      exact ⟨rows,size⟩
    | some e =>
      obtain ⟨at_,i_⟩ := more e rfl
      rw [is] at at_
      have here := low e (List.mem_of_getElem? at_)
      obtain ⟨i,less,step⟩ := bound step
      have less : i.val = e.ordinal.val-base.val := less16 (by first | exact .inl less | exact .inr less) here
      simp only [lift,bind_ok] at step
      have wide : (core.convert.num.FromUsizeU16.from i).val = i.val := by simp
      obtain ⟨old,look,step⟩ := bound step
      have look := got _ look
      rw [wide,less] at look
      rcases ParseRun.tested step with ⟨_,step⟩ | ⟨free,step⟩
      · obtain ⟨_,_,step⟩ := bound step
        cases same step
        nofun
      have free : old = none := by cases old <;> simp_all [core.option.Option.is_some]
      subst free
      obtain ⟨_,text,step⟩ := bound step
      cases same text
      obtain ⟨_,text,step⟩ := bound step
      cases same text
      obtain ⟨name_,text,step⟩ := bound step
      obtain ⟨d,leads,step⟩ := bound step
      obtain ⟨⟨_,back⟩,put,step⟩ := bound step
      have put := got_mut _ put
      cases same step
      have named : name_.val = e.name.bytes.val := by
        obtain ⟨v,copy,text⟩ := bound text
        cases same text
        exact (PeBytes.viewed _).trans ((copied copy).trans (PeBytes.viewed _))
      have stands : Stands ⟨name_,d⟩ e := by
        refine ⟨named,?_⟩
        cases to_ : e.forwarder with
        | some n =>
          simp only [to_] at leads
          obtain ⟨m,copy,leads⟩ := bound leads
          cases same leads
          exact ⟨n,rfl,cloned copy⟩
        | none =>
          simp only [to_] at leads
          cases t : e.target with
          | none =>
            simp [t,core.option.Option.as_ref,core.option.Option.map] at leads
            subst leads
            exact ⟨rfl,rfl⟩
          | some t' =>
            simp only [t,core.option.Option.as_ref,core.option.Option.map,bind_ok] at leads
            obtain ⟨_,made,leads⟩ := bound leads
            obtain ⟨x,run,made⟩ := bound made
            cases same made
            cases same leads
            refine ⟨rfl,?_⟩
            simp only [functions_by_ordinal.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BStringBoxSliceU8,
              functions_by_ordinal.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BStringBoxSliceU8.call_once] at run
            obtain ⟨_,text,run⟩ := bound run
            cases same text
            obtain ⟨_,text,run⟩ := bound run
            cases same text
            obtain ⟨v,copy,run⟩ := bound run
            cases same run
            simp only [Option.map_some,Option.some.injEq]
            exact (PeBytes.viewed _).trans ((copied copy).trans (PeBytes.viewed _))
      have set_ : (back (some ⟨name_,d⟩)).val = slots.val.set (e.ordinal.val-base.val) (some ⟨name_,d⟩) := by rw [put.2,wide,less]
      have room := (List.getElem?_eq_some_iff.mp look).1
      refine ⟨kept.trans is,?_,by dsimp only; rw [set_,List.length_set,size]⟩
      dsimp only
      rw [set_,i_,List.take_add_one,at_,Option.toList_some]
      -- No earlier export has this ordinal, since its row was free.
      have fresh : ∀ x ∈ exports.val.take it.i, x.ordinal.val ≠ e.ordinal.val := by
        intro x mem eq
        obtain ⟨g,there,_⟩ := rows.all x mem
        rw [eq,look] at there
        cases there
      refine ⟨?_,?_,?_,?_⟩
      · intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · exact rows.low x mem
        · rw [List.mem_singleton.mp mem]; exact here
      · intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨g,there,stands⟩ := rows.all x mem
          have := rows.low x mem
          have := fresh x mem
          exact ⟨g,by rw [List.getElem?_set_ne (by omega)]; exact there,stands⟩
        · rw [List.mem_singleton.mp mem]
          exact ⟨_,List.getElem?_set_self room,stands⟩
      · intro i g there
        by_cases eq : e.ordinal.val-base.val = i
        · subst eq
          rw [List.getElem?_set_self room] at there
          cases there
          exact ⟨e,by simp,by omega,stands⟩
        · rw [List.getElem?_set_ne eq] at there
          obtain ⟨x,mem,at_,stands⟩ := rows.used i g there
          exact ⟨x,List.mem_append_left _ mem,at_,stands⟩
      · rw [List.map_append,List.nodup_append]
        refine ⟨rows.once,by simp,fun a ma b mb eq => ?_⟩
        obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ma
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at mb
        exact fresh x mem (eq.trans mb)
  · refine ⟨by simp,by simp,fun i g there => ?_,by simp⟩
    rw [none_] at there
    have := List.mem_of_getElem? there
    simp at this

#print axioms after_ok
#print axioms range_ok
#print axioms slots_ok
end ExportSlots
