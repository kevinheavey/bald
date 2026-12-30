import UnwindPlan

/-! The compressed encoder: the reference reads back a table of the entries
left after folding, where every address finds the rules that it had. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind_table UnwindBytes UnwindTable
open MachoLink (Unwind)
open MachoLink.Tables (file readUnwind)
open MachoLink.Tables.Unwinding (Stored hasLsda load)
open UnwindRegular (Increasing)
namespace UnwindCompressed

set_option linter.unusedSimpArgs false

/-! Folding -/

/-- The unwinder reads the stack size from the function's own code. -/
def Reads (x86 : Bool) (e : Item) : Prop :=
  x86 = true ∧ e.encoding.val &&& bald_macho_types.UNWIND_MODE_MASK.val = X86_MODE_STACK_IND.val

def Same (x86 : Bool) (a b : Item) : Prop :=
  a.encoding = b.encoding ∧ a.lsda_off = none ∧ b.lsda_off = none ∧ ¬ Reads x86 b

theorem folds_run (a b : Item) (x86 : Bool) : ∃ r, folds a b x86 = ok r ∧ (r = true ↔ Same x86 a b) := by
  obtain ⟨_,_,la⟩ := a
  obtain ⟨_,eb,lb⟩ := b
  have mask : (eb &&& bald_macho_types.UNWIND_MODE_MASK = X86_MODE_STACK_IND) ↔
      eb.val &&& bald_macho_types.UNWIND_MODE_MASK.val = X86_MODE_STACK_IND.val := by
    rw [← UScalar.val_and]
    exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
  unfold folds foldable
  dsimp only
  split
  · rename_i same
    subst same
    cases la <;> cases lb <;> cases x86 <;>
      simp [core.option.Option.is_none,Same,Reads,lift,mask]
    exact Classical.em _
  · rename_i other
    exact ⟨false,rfl,by simp [Same,other]⟩

/-- `fs` is `es` without some entries that are like the last one kept. -/
inductive Folded (x86 : Bool) : List Item → List Item → Prop
  | nil : Folded x86 [] []
  | keep {es fs e} : Folded x86 es fs → Folded x86 (es ++ [e]) (fs ++ [e])
  | drop {es fs a e} : Folded x86 es fs → fs.getLast? = some a → Same x86 a e → Folded x86 (es ++ [e]) fs

theorem fold (es : Slice Item) (x86 : Bool) : ∃ fs, plan.fold es x86 = ok fs ∧ Folded x86 es.val fs.val := by
  have top : es.val.length ≤ Std.Usize.max := es.property
  obtain ⟨fs,run,is⟩ := each (body := fun p => plan.fold_loop.body x86 p.1 p.2.1 p.2.2)
    (fun xs s => ∃ before, es.val = before ++ xs ∧ Folded x86 before s.1.val ∧ s.2 = s.1.val.getLast? ∧
      s.1.val.length ≤ before.length)
    (fun fs => Folded x86 es.val fs.val)
    (fun it s run ⟨before,all,folded,_⟩ => ⟨s.1,Straight.pass run _,by
      rw [all,List.append_nil]; exact folded⟩)
    (fun it t e xs s run ⟨before,all,folded,last,short⟩ => by
      obtain ⟨fs,head⟩ := s
      dsimp only at folded last short
      have room : fs.val.length < Std.Usize.max := by
        have := congrArg List.length all
        simp only [List.length_append,List.length_cons] at this; omega
      obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec fs e room)
      have keep (h : plan.fold_loop.body x86 it fs head = ok (cont (t,v,some e))) :
          ∃ s', plan.fold_loop.body x86 it fs head = ok (cont (t,s')) ∧
            ∃ before, es.val = before ++ xs ∧ Folded x86 before s'.1.val ∧ s'.2 = s'.1.val.getLast? ∧
              s'.1.val.length ≤ before.length :=
        ⟨(v,some e),h,before ++ [e],by simp [all],by rw [isv]; exact folded.keep,by simp [isv],by simp [isv,short]⟩
      refine .inr ?_
      cases head with
      | none =>
        refine keep ((Straight.pass run _).trans ?_)
        simp only [uncurry,step_eq,bind_ok,Bool.false_eq_true,ite_false,push]
      | some a =>
        obtain ⟨r,ran,is⟩ := folds_run a e x86
        cases r with
        | false =>
          refine keep ((Straight.pass run _).trans ?_)
          simp only [uncurry,step_eq,bind_ok,ran,Bool.false_eq_true,ite_false,push]
        | true =>
          refine ⟨(fs,some a),(Straight.pass run _).trans ?_,before ++ [e],by simp [all],
            folded.drop last.symm (is.mp rfl),last,by simp; omega⟩
          simp only [uncurry,step_eq,bind_ok,ran,ite_true])
    es.val ⟨es,0⟩ (alloc.vec.Vec.with_capacity UnwindEntry (Slice.len es),none) rfl
    ⟨[],rfl,by simpa [alloc.vec.Vec.with_capacity] using Folded.nil,by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity]⟩
  exact ⟨fs,(Straight.pass (x := (⟨es,0⟩ : Iter _)) rfl _).trans run,is⟩

theorem Folded.sublist {x86 : Bool} {es fs : List Item} (h : Folded x86 es fs) : fs.Sublist es := by
  induction h with
  | nil => exact .refl _
  | keep _ ih => exact ih.append (.refl _)
  | drop _ _ _ ih => exact ih.trans (List.sublist_append_left _ _)

theorem Folded.some {x86 : Bool} {es fs : List Item} (h : Folded x86 es fs) (h' : es ≠ []) : fs ≠ [] := by
  cases h with
  | nil => exact h'
  | keep _ => simp
  | drop _ last _ => rintro rfl; simp at last

theorem Folded.increasing {x86 : Bool} {es fs : List Item} {finish : Nat} (h : Folded x86 es fs)
    (sorted : Increasing finish es) : Increasing finish fs :=
  ⟨sorted.1.sublist h.sublist,fun e mem => sorted.2 e (h.sublist.subset mem)⟩

/-- The entry that governs an address: the last that starts there or before. -/
def governs (es : List Item) (pc : Nat) : Option Item := (es.filter fun e => e.func_off.val ≤ pc).getLast?

/-- Rules `b` for the same code as `a`: the encoding and the LSDA are equal,
and where the unwinder needs the function's start, so is that. -/
def Serves (x86 : Bool) (a b : Item) : Prop :=
  b.encoding = a.encoding ∧ b.lsda_off = a.lsda_off ∧
    (b.func_off = a.func_off ∨ a.lsda_off = none ∧ ¬ Reads x86 a ∧ b.func_off.val < a.func_off.val)

/-- Folding changes no address's rules. -/
theorem Folded.serves {x86 : Bool} {es fs : List Item} (h : Folded x86 es fs)
    (sorted : es.Pairwise fun a b => a.func_off.val < b.func_off.val) (pc : Nat) :
    Option.Rel (Serves x86) (governs es pc) (governs fs pc) := by
  induction h with
  | nil => exact .none
  | @keep es fs e _ ih =>
    have ih := ih (List.pairwise_append.mp sorted).1
    by_cases low : e.func_off.val ≤ pc
    · simp only [governs,List.filter_append,List.filter_cons,low,decide_true,ite_true,List.filter_nil,
        List.getLast?_append,List.getLast?_singleton,Option.some_or]
      exact .some ⟨rfl,rfl,.inl rfl⟩
    · simpa [governs,List.filter_append,List.filter_cons,low] using ih
  | @drop es fs a e folded last same ih =>
    have parts := List.pairwise_append.mp sorted
    have ih := ih parts.1
    by_cases low : e.func_off.val ≤ pc
    · have before : ∀ b ∈ fs, b.func_off.val < e.func_off.val := fun b mem =>
        parts.2.2 b (folded.sublist.subset mem) e (by simp)
      have all : fs.filter (fun e => e.func_off.val ≤ pc) = fs := by
        rw [List.filter_eq_self]
        intro b mem
        have := before b mem
        simp; omega
      simp only [governs,all,last,List.filter_append,List.filter_cons,low,decide_true,ite_true,List.filter_nil,
        List.getLast?_append,List.getLast?_singleton,Option.some_or]
      exact .some ⟨same.1,by rw [same.2.1,same.2.2.1],.inr ⟨same.2.2.1,same.2.2.2,before a (List.mem_of_getLast? last)⟩⟩
    · simpa [governs,List.filter_append,List.filter_cons,low] using ih

/-! Choices that only affect the size -/

theorem mostly_dwarf (es : Slice Item) (x86 : Bool) : ∃ b, plan.mostly_dwarf es x86 = ok b := by
  let dwarf := if x86 then bald_macho_types.UNWIND_X86_64_MODE_DWARF else bald_macho_types.UNWIND_ARM64_MODE_DWARF
  obtain ⟨b,run,_⟩ := each (body := fun p => plan.mostly_dwarf_loop.body dwarf p.1 p.2)
    (fun _ (n : Std.Usize) => 0 < n.val) (fun _ => True)
    (fun it s run _ => ⟨false,Straight.pass run _,trivial⟩)
    (fun it t e xs n run pos => by
      obtain ⟨m,sub,wsub,ism⟩ := Straight.minusSize n 1#usize pos
      by_cases own : e.encoding &&& bald_macho_types.UNWIND_MODE_MASK = dwarf
      · by_cases none : m = 0#usize
        · refine .inl ⟨true,(Straight.pass run _).trans ?_,trivial⟩
          simp only [uncurry,lift,step_eq,bind_ok,own,sub,wsub,none,ite_true]
        · refine .inr ⟨m,(Straight.pass run _).trans ?_,Nat.pos_of_ne_zero fun h => none (UScalar.eq_of_val_eq h)⟩
          simp only [uncurry,lift,step_eq,bind_ok,own,sub,wsub,none,ite_true,ite_false]
      · refine .inr ⟨n,(Straight.pass run _).trans ?_,pos⟩
        simp only [uncurry,lift,step_eq,bind_ok,own,ite_false])
    es.val ⟨es,0⟩ plan.ENCODINGS rfl (by rw [UnwindPlan.encodings_value]; decide)
  refine ⟨b,(Straight.pass (x := dwarf) (by cases x86 <;> rfl) _).trans ?_⟩
  exact (Straight.pass (x := (⟨es,0⟩ : Iter _)) rfl _).trans run

theorem all_regular (ps : Slice write.Page) : ∃ b, plan.all_regular ps = ok b ∧
    (b = true → ∀ p ∈ ps.val, ∃ n, p = .Regular n) := by
  suffices ∀ (l : List write.Page) (it : Iter write.Page), left it = l →
      ∃ b, loop plan.all_regular_loop.body it = ok b ∧ (b = true → ∀ p ∈ l, ∃ n, p = .Regular n) by
    obtain ⟨b,run,is⟩ := this ps.val ⟨ps,0⟩ rfl
    exact ⟨b,(Straight.pass (x := (⟨ps,0⟩ : Iter _)) rfl _).trans run,is⟩
  intro l
  induction l with
  | nil =>
    intro it h
    refine ⟨true,?_,fun _ => by simp⟩
    rw [loop.eq_def,show plan.all_regular_loop.body it = _ from Straight.pass (next_none h) _]
    simp
  | cons p l ih =>
    intro it h
    obtain ⟨t,run,rest⟩ := next_some h
    rw [loop.eq_def,show plan.all_regular_loop.body it = _ from Straight.pass run _]
    cases p with
    | Regular n =>
      obtain ⟨b,run,is⟩ := ih t rest
      refine ⟨b,by simpa using run,fun yes p mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨n,rfl⟩
      · exact is yes p mem
    | Compressed _ _ => exact ⟨false,by simp,by simp⟩

/-- Regular pages need no common encodings. -/
theorem regular_divides {common : List Nat} : ∀ {ps : List write.Page} {es : List Item}, Divides common es ps →
    (∀ p ∈ ps, ∃ n, p = .Regular n) → Divides [] es ps
  | [], _, h, _ => h
  | p :: ps, es, ⟨lo,hi,fit,rest⟩, all => by
    obtain ⟨n,rfl⟩ := all p (by simp)
    exact ⟨lo,hi,fit,regular_divides rest fun p m => all p (by simp [m])⟩

theorem rank (e c : Std.U32) : ∃ r, plan.rank e c = ok r := by
  have most : c.val < 2^32 := c.hBounds
  have top : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX,U32.rMax]
  obtain ⟨d,sub,wsub,_⟩ := Straight.minus32 core.num.U32.MAX c (by rw [top]; omega)
  have shift := Straight.shl (core.convert.num.FromU64U32.from d) 32#i32 (by decide)
  have shift' := Straight.shlU64 (core.convert.num.FromU64U32.from d) 32#i32 (by decide)
  simp only [plan.rank,lift,step_eq,bind_ok,sub,wsub,shift,shift']
  exact ⟨_,rfl⟩

/-- The common encodings are chosen without a failure, and are at most 127. -/
theorem common_encodings (es : Slice Item) : ∃ v, plan.common_encodings es = ok v ∧ v.val.length ≤ 127 := by
  have top : es.val.length ≤ Std.Usize.max := es.property
  have most : COMMON_ENCODINGS.val = 127 := by simp [COMMON_ENCODINGS]
  have wide : (127 : Nat) < Std.Usize.max := by scalar_tac
  obtain ⟨v,run0,is0⟩ := each (body := fun p => plan.common_encodings_loop0.body p.1 p.2)
    (fun xs (v : alloc.vec.Vec Std.U32) => v.val.length + xs.length = es.val.length) (fun v => v.val.length = es.val.length)
    (fun it v run h => ⟨v,Straight.pass run _,h⟩)
    (fun it t e xs v run h => by
      rw [List.length_cons] at h
      obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec v e.encoding (by omega))
      refine .inr ⟨w,(Straight.pass run _).trans ?_,by simp [isw]; omega⟩
      simp only [uncurry,step_eq,bind_ok,push])
    es.val ⟨es,0⟩ (alloc.vec.Vec.with_capacity Std.U32 (Slice.len es)) rfl (by simp [alloc.vec.Vec.with_capacity])
  obtain ⟨sorted,sort,perm,_⟩ := Straight.result
    (core.slice.Slice.sort_unstable_unsigned.spec core.cmp.OrdU32 (alloc.vec.Vec.deref_mut v).1)
  have len : sorted.val.length = es.val.length := by rw [perm.length_eq,← is0]; rfl
  let w : alloc.vec.Vec Std.U32 := (alloc.vec.Vec.deref_mut v).2 sorted
  have isw : (alloc.vec.Vec.deref w).val = sorted.val := by rw [deref_val]; rfl
  -- A count of zero says that no encoding is pending.
  obtain ⟨⟨ranks,last,count⟩,run1,is1⟩ := each
    (body := fun p => plan.common_encodings_loop1.body p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun xs s => s.1.val.length + (if s.2.2 = 0#u32 then 0 else 1) + xs.length ≤ es.val.length)
    (fun s => s.1.val.length + (if s.2.2 = 0#u32 then 0 else 1) ≤ es.val.length)
    (fun it s run h => ⟨s,Straight.pass run _,h⟩)
    (fun it t e xs s run h => by
      obtain ⟨ranks,last,count⟩ := s
      dsimp only at h
      rw [List.length_cons] at h
      have some (c : Std.U32) : (if c = 0#u32 then 0 else 1) ≤ 1 := by split <;> omega
      by_cases none : count = 0#u32
      · refine .inr ⟨(ranks,e,core.num.U32.saturating_add count 1#u32),(Straight.pass run _).trans ?_,?_⟩
        · simp only [uncurry,lift,step_eq,bind_ok,none,bne_self_eq_false,Bool.false_eq_true,ite_false]
        · have := some (core.num.U32.saturating_add count 1#u32)
          dsimp only; omega
      · rw [ite_eq_right none] at h
        have pending : (count != 0#u32) = true := by simp [none]
        by_cases same : e = last
        · refine .inr ⟨(ranks,e,core.num.U32.saturating_add count 1#u32),(Straight.pass run _).trans ?_,?_⟩
          · simp only [uncurry,lift,step_eq,bind_ok,pending,same,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
          · have := some (core.num.U32.saturating_add count 1#u32)
            dsimp only; omega
        · have other : (e != last) = true := by simp [same]
          obtain ⟨r,ranked⟩ := rank last count
          obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec ranks r (by omega))
          refine .inr ⟨(v,e,core.num.U32.saturating_add 0#u32 1#u32),(Straight.pass run _).trans ?_,?_⟩
          · simp only [uncurry,lift,step_eq,bind_ok,pending,other,ite_true,ranked,push]
          · have := some (core.num.U32.saturating_add 0#u32 1#u32)
            dsimp only; rw [isv,List.length_append,List.length_singleton]; omega)
    sorted.val ⟨alloc.vec.Vec.deref w,0⟩ (alloc.vec.Vec.new Std.U64,0#u32,0#u32) isw (by simp [alloc.vec.Vec.new,len])
  dsimp only at is1
  obtain ⟨all,pushed⟩ : ∃ all, (if count != 0#u32 then do let i1 ← plan.rank last count; alloc.vec.Vec.push ranks i1
      else ok ranks) = ok all := by
    by_cases none : count = 0#u32
    · exact ⟨ranks,by simp [none]⟩
    · rw [ite_eq_right none] at is1
      obtain ⟨r,ranked⟩ := rank last count
      obtain ⟨v,push,_⟩ := Straight.result (alloc.vec.Vec.push_spec ranks r (by omega))
      exact ⟨v,by simp [none,ranked,push]⟩
  obtain ⟨best,sort',_⟩ := Straight.result
    (core.slice.Slice.sort_unstable_u64.spec (alloc.vec.Vec.deref_mut all).1)
  obtain ⟨kept,trunc,isk⟩ := Straight.result
    (alloc.vec.Vec.truncate_spec ((alloc.vec.Vec.deref_mut all).2 best) COMMON_ENCODINGS)
  have short : kept.val.length ≤ 127 := by rw [isk,List.length_take,most]; omega
  obtain ⟨c,run2,is2⟩ := each (body := fun p => plan.common_encodings_loop2.body p.1 p.2)
    (fun xs (v : alloc.vec.Vec Std.U32) => v.val.length + xs.length = kept.val.length) (fun v => v.val.length = kept.val.length)
    (fun it v run h => ⟨v,Straight.pass run _,h⟩)
    (fun it t r xs v run h => by
      rw [List.length_cons] at h
      obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec v (UScalar.cast .U32 r) (by omega))
      refine .inr ⟨w,(Straight.pass run _).trans ?_,by simp [isw]; omega⟩
      simp only [uncurry,lift,step_eq,bind_ok,push])
    kept.val ⟨alloc.vec.Vec.deref kept,0⟩ (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len kept))
    (deref_val kept) (by simp [alloc.vec.Vec.with_capacity])
  refine ⟨c,?_,by rw [is2]; exact short⟩
  refine (Straight.pass (x := (⟨es,0⟩ : Iter _)) rfl _).trans ((Straight.pass run0 _).trans ?_)
  refine (Straight.pass (x := alloc.vec.Vec.deref_mut v) rfl _).trans ((Straight.pass sort _).trans ?_)
  refine (Straight.pass (x := (⟨alloc.vec.Vec.deref w,0⟩ : Iter _)) rfl _).trans ((Straight.pass run1 _).trans ?_)
  refine (Straight.pass pushed _).trans ((Straight.pass (x := alloc.vec.Vec.deref_mut all) rfl _).trans ?_)
  refine (Straight.pass sort' _).trans ((Straight.pass trunc _).trans ?_)
  exact (Straight.pass (x := (⟨alloc.vec.Vec.deref kept,0⟩ : Iter _)) rfl _).trans run2

/-! The encoder -/

/-- A table is refused only for its order or for its size. Any other is of
the entries left by folding, in pages that hold them all. -/
theorem compressed_written (es : Slice Item) (personalities : Slice Std.U32) (finish : Std.U32) (x86 : Bool) :
    ∃ r, compressed es personalities finish x86 = ok r ∧
      ((∃ out, r = .Ok out ∧ Increasing finish.val es.val ∧ (es.val = [] → out.val = []) ∧
        (es.val ≠ [] → ∃ fs common ps, Folded x86 es.val fs ∧ Divides (common.map (·.val)) fs ps ∧ common.length ≤ 127 ∧
          (made fs common ps personalities.val finish).length < 2^32 ∧
          raw out.val = made fs common ps personalities.val finish)) ∨
      (∃ why, r = .Err why) ∧ (¬ Increasing finish.val es.val ∨
        ∃ fs common ps, Folded x86 es.val fs ∧ Divides (common.map (·.val)) fs ps ∧ common.length ≤ 127 ∧
          2^32 ≤ (made fs common ps personalities.val finish).length)) := by
  obtain ⟨r,checked,is⟩ := UnwindRegular.order es finish
  rcases is with ⟨rfl,sorted⟩ | ⟨⟨why,rfl⟩,unsorted⟩
  · by_cases none : es.val = []
    · refine ⟨.Ok (alloc.vec.Vec.new Std.U8),?_,.inl ⟨_,rfl,sorted,fun _ => rfl,fun h => absurd none h⟩⟩
      refine (Straight.pass checked _).trans ?_
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.is_empty,none]
    obtain ⟨fs,folding,folded⟩ := fold es x86
    have order := folded.increasing sorted
    have start (r) (h : (do
        let b1 ← plan.mostly_dwarf (alloc.vec.Vec.deref fs) x86
        if b1 then do
          let none ← lift (Array.to_slice (Std.Array.empty Std.U32))
          let v ← plan.regular_pages (alloc.vec.Vec.len fs)
          write.write (alloc.vec.Vec.deref fs) none (alloc.vec.Vec.deref v)
            personalities finish
        else do
          let common ← plan.common_encodings (alloc.vec.Vec.deref fs)
          let pages ← plan.pages (alloc.vec.Vec.deref fs) (alloc.vec.Vec.deref common)
          let b2 ← plan.all_regular (alloc.vec.Vec.deref pages)
          let common1 ← if b2 then ok (alloc.vec.Vec.new Std.U32) else ok common
          write.write (alloc.vec.Vec.deref fs) (alloc.vec.Vec.deref common1) (alloc.vec.Vec.deref pages)
            personalities finish) = ok r) : compressed es personalities finish x86 = ok r := by
      have more : core.slice.Slice.is_empty es = ok false := by simp [core.slice.Slice.is_empty,none]
      refine (Straight.pass checked _).trans ((Straight.pass
        (x := core.ops.control_flow.ControlFlow.Continue ()) rfl _).trans ((Straight.pass more _).trans ?_))
      refine (ite_eq_right Bool.false_ne_true).trans ((Straight.pass folding _).trans ?_)
      simpa only [ite_self,Std.bind_pure,_root_.bind_pure,step_eq] using h
    have finishing (common : Slice Std.U32) (ps : alloc.vec.Vec write.Page) (few : common.val.length ≤ 127)
        (good : Divides (common.val.map (·.val)) fs.val ps.val) :
        ∃ r, write.write (alloc.vec.Vec.deref fs) common (alloc.vec.Vec.deref ps) personalities finish = ok r ∧
          ((∃ out, r = .Ok out ∧ Increasing finish.val es.val ∧ (es.val = [] → out.val = []) ∧
            (es.val ≠ [] → ∃ fs common ps, Folded x86 es.val fs ∧ Divides (common.map (·.val)) fs ps ∧ common.length ≤ 127 ∧
              (made fs common ps personalities.val finish).length < 2^32 ∧
              raw out.val = made fs common ps personalities.val finish)) ∨
          (∃ why, r = .Err why) ∧ (¬ Increasing finish.val es.val ∨
            ∃ fs common ps, Folded x86 es.val fs ∧ Divides (common.map (·.val)) fs ps ∧ common.length ≤ 127 ∧
              2^32 ≤ (made fs common ps personalities.val finish).length)) := by
      obtain ⟨r,run,is⟩ := UnwindTable.table_written (alloc.vec.Vec.deref fs) common (alloc.vec.Vec.deref ps) personalities finish
        (by rw [deref_val,deref_val]; exact good) few (by rw [deref_val]; exact UnwindRegular.few order)
      rw [deref_val,deref_val] at is
      refine ⟨r,run,?_⟩
      rcases is with ⟨small,out,rfl,is⟩ | ⟨large,rfl⟩
      · exact .inl ⟨out,rfl,sorted,fun h => absurd h none,fun _ => ⟨_,_,_,folded,good,few,small,is⟩⟩
      · exact .inr ⟨⟨_,rfl⟩,.inr ⟨_,_,_,folded,good,few,large⟩⟩
    obtain ⟨b1,mostly⟩ := mostly_dwarf (alloc.vec.Vec.deref fs) x86
    cases b1 with
    | true =>
      obtain ⟨v,paged,sums,_⟩ := UnwindRegular.regular_pages (alloc.vec.Vec.len fs)
      have len : (alloc.vec.Vec.len fs).val = fs.val.length := by simp
      rw [len] at sums
      obtain ⟨r,run,is⟩ := finishing (Array.to_slice (Std.Array.empty Std.U32)) v (Nat.zero_le _) sums.divides
      exact ⟨r,start r (by simp only [mostly,paged,lift,step_eq,bind_ok,ite_true,run]),is⟩
    | false =>
      obtain ⟨common,chosen,few⟩ := common_encodings (alloc.vec.Vec.deref fs)
      obtain ⟨ps,paged,good⟩ := UnwindPlan.pages_divide (alloc.vec.Vec.deref fs) (alloc.vec.Vec.deref common)
        (by rw [deref_val]; exact few) (by rw [deref_val]; exact order.1)
      rw [deref_val,deref_val] at good
      obtain ⟨b2,alike,plain⟩ := all_regular (alloc.vec.Vec.deref ps)
      rw [deref_val] at plain
      cases b2 with
      | true =>
        obtain ⟨r,run,is⟩ := finishing (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U32)) ps
          (by simp [deref_val,alloc.vec.Vec.new]) (by
            rw [deref_val]; exact regular_divides good (plain rfl))
        exact ⟨r,start r (by
          simp only [mostly,chosen,paged,alike,step_eq,bind_ok,Bool.false_eq_true,ite_false,ite_true,run]),is⟩
      | false =>
        obtain ⟨r,run,is⟩ := finishing (alloc.vec.Vec.deref common) ps (by rw [deref_val]; exact few)
          (by rw [deref_val]; exact good)
        exact ⟨r,start r (by
          simp only [mostly,chosen,paged,alike,step_eq,bind_ok,Bool.false_eq_true,ite_false,run]),is⟩
  · refine ⟨.Err why,?_,.inr ⟨⟨_,rfl⟩,.inl unsorted⟩⟩
    refine (Straight.pass checked _).trans ?_
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem mapM_sublist {α β ε : Type} {f : α → Except ε β} {l m : List α} (h : m.Sublist l) :
    ∀ {rows : List β}, l.mapM f = .ok rows → ∃ rows', m.mapM f = .ok rows' := by
  induction h with
  | slnil => exact fun h => ⟨_,h⟩
  | @cons _ l a _ ih =>
    intro rows h
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      cases hl : List.mapM f l with
      | error e => rw [ha,hl] at h; cases h
      | ok r => exact ih hl
  | @cons_cons _ l a _ ih =>
    intro rows h
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      cases hl : List.mapM f l with
      | error e => rw [ha,hl] at h; cases h
      | ok r =>
        obtain ⟨r',is⟩ := ih hl
        exact ⟨b :: r',by rw [List.mapM_cons,ha,is]; rfl⟩

/-- The reference reader finds, in what the encoder wrote, the entries left
by folding, and at every address they give the rules that the encoder was
given. -/
theorem compressed_reads {es : Slice Item} {personalities : Slice Std.U32} {finish : Std.U32} {x86 : Bool} {out : Bytes}
    {base : Nat} {rows : List Unwind} (run : compressed es personalities finish x86 = ok (.Ok out)) (some : es.val ≠ [])
    (flags : ∀ e ∈ es.val, e.lsda_off.isSome = hasLsda e.encoding.val)
    (loaded : (es.val.map entry).mapM (load base (personalities.val.map (base + ·.val))) = .ok rows) :
    ∃ fs rows, (fs.map entry).mapM (load base (personalities.val.map (base + ·.val))) = .ok rows ∧
      readUnwind base (file (raw out.val)) = .ok ⟨rows,base+finish.val⟩ ∧
      ∀ pc, Option.Rel (Serves x86) (governs es.val pc) (governs fs pc) := by
  obtain ⟨r,run',is⟩ := compressed_written es personalities finish x86
  rw [run] at run'
  have e : core.result.Result.Ok out = r := by simpa using run'
  subst e
  rcases is with ⟨o,same,sorted,_,table⟩ | ⟨⟨why,bad⟩,_⟩
  · cases same
    obtain ⟨fs,common,ps,folded,good,_,small,is⟩ := table some
    obtain ⟨rows',loaded'⟩ := mapM_sublist (folded.sublist.map entry) loaded
    refine ⟨fs,rows',loaded',?_,folded.serves sorted.1⟩
    rw [is]
    exact UnwindRegular.reads good small (folded.increasing sorted)
      (fun e m => flags e (folded.sublist.subset m)) loaded'
  · cases bad

#print axioms compressed_written
#print axioms compressed_reads

end UnwindCompressed
