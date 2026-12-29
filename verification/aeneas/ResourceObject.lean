import ResourceFill
import PeLinkWrapped

/-! The object for merged resources: Bald writes the bytes that `PeLinkWrapped` describes, and so the Lean linker reads the tree with its relocations. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values PeBytes PeLink.Wrapped
namespace ResourceObject
set_option linter.unusedSimpArgs false
-- A product is a step of its own with overflow checks and a plain value without them, so each case below serves one of the two.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem step {α β} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | cont x' => loop body x' = ok y | done z => z = y := by
  rw [loop.eq_def] at h
  obtain ⟨c,run,h⟩ := ResourceSteps.got h
  refine ⟨c,run,?_⟩
  cases c with
  | cont x' => exact h
  | done z => simpa using h

private theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

private theorem indexed {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    simp at h
    subst h
    simpa using e

private theorem ok_inj {α} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem half_is {out w : alloc.vec.Vec Std.U8} {v : Std.U16} (h : object.half out v = ok w) : raw w.val = raw out.val ++ PeLink.Tables.leBytes 2 v.val := by
  simp only [object.half,lift,bind_ok] at h
  rw [ResourceFill.extended h,raw_append,whole,raw16]

theorem word_is {out w : alloc.vec.Vec Std.U8} {v : Std.U32} (h : object.word out v = ok w) : raw w.val = raw out.val ++ PeLink.Tables.leBytes 4 v.val := by
  simp only [object.word,lift,bind_ok] at h
  rw [ResourceFill.extended h,raw_append,whole,raw32]

theorem symbol_is {out w : alloc.vec.Vec Std.U8} {n : Array Std.U8 8#usize} {v : Std.U32} {s : Std.U16} (h : object.symbol out n v s = ok w) :
    raw w.val = raw out.val ++ symbolRow (raw n.val) v.val s.val := by
  simp only [object.symbol,lift,bind_ok] at h
  obtain ⟨a,h1,h⟩ := ResourceSteps.got h
  obtain ⟨b,h2,h⟩ := ResourceSteps.got h
  obtain ⟨c,h3,h⟩ := ResourceSteps.got h
  obtain ⟨d,h4,h⟩ := ResourceSteps.got h
  rw [half_is h,half_is h4,half_is h3,word_is h2,ResourceFill.extended h1,raw_append,whole]
  simp [symbolRow]

private theorem loop_is {m : PeLink.Machine} {i386 : Bool} (narrow : i386 = decide (m = .i386)) {k : Std.U16} (type_ : k.val = kind m) (rels : Slice Std.Usize) (n : Nat) :
    ∀ (i e : Std.Usize) (out w : alloc.vec.Vec Std.U8), e.val = rels.val.length → e.val-i.val = n →
      object.wrap_loop ⟨i,e⟩ rels i386 out k = ok (some w) →
      raw w.val = raw out.val ++ ((((rels.val.drop i.val).map (·.val)).flatMap (record (kind m))) ++ PeLink.Wrapped.tail m) := by
  induction n with
  | zero =>
    intro i e out w ev left h
    unfold object.wrap_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [object.wrap_loop.body,next_none i e (by omega),bind_ok,uncurry_apply_pair] at run
    obtain ⟨a,h1,run⟩ := ResourceSteps.got run
    obtain ⟨b,h2,run⟩ := ResourceSteps.got run
    obtain ⟨c',h3,run⟩ := ResourceSteps.got run
    simp only [ok.injEq] at run
    subst run
    simp only [Option.some.injEq] at h
    subst h
    have one : raw (Array.make 8#usize [36#u8,82#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8]).val = anchor := by simp [Array.make]; decide
    have two : raw (Array.make 8#usize [64#u8,102#u8,101#u8,97#u8,116#u8,46#u8,48#u8,48#u8]).val = features := by simp [Array.make]; decide
    have a_ := symbol_is h1
    rw [one] at a_
    rw [word_is h3,List.drop_eq_nil_of_le (by omega)]
    by_cases im : m = .i386
    · rw [narrow,im] at h2
      simp only [decide_true,ite_true] at h2
      have b_ := symbol_is h2
      rw [two] at b_
      rw [b_,a_]
      simp [PeLink.Wrapped.tail,im]
    · rw [narrow] at h2
      simp only [im,decide_false,Bool.false_eq_true,ite_false,ok.injEq] at h2
      rw [← h2,a_]
      simp [PeLink.Wrapped.tail,im]
  | succ n ih =>
    intro i e out w ev left h
    unfold object.wrap_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i e (by omega)
    simp only [object.wrap_loop.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨a,ha,run⟩ := ResourceSteps.got run
    obtain ⟨r,hr,run⟩ := ResourceSteps.got run
    obtain ⟨o,ho,run⟩ := ResourceSteps.got run
    cases o with
    | none =>
      simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
      subst run
      simp at h
    | some v =>
      have vv := ResourceSteps.small32 hr ho rfl
      simp only [core.option.Try.branch,bind_ok] at run
      obtain ⟨x,h1,run⟩ := ResourceSteps.got run
      obtain ⟨y,h2,run⟩ := ResourceSteps.got run
      obtain ⟨z,h3,run⟩ := ResourceSteps.got run
      simp only [ok.injEq] at run
      subst run
      have is := ih j e z w ev (by omega) h
      obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp (indexed ha)
      rw [is,half_is h3,word_is h2,word_is h1,List.drop_eq_getElem_cons lt,at_,jv]
      simp [record,vv,type_]

/-- **Bald writes the bytes that `PeLinkWrapped` describes.** -/
theorem wrap_writes {m : PeLink.Machine} {tree : Slice Std.U8} {rels : Slice Std.Usize} {machine : Std.U16} {stamp : Std.U32} {out : alloc.vec.Vec Std.U8}
    (is : machine.val = code m) (h : object.wrap tree rels machine stamp = ok (some out)) :
    raw out.val = wrapped m stamp.val (raw tree.val) (rels.val.map (·.val)) ∧ 60+tree.val.length+10*rels.val.length < 2^32 ∧ rels.val.length < 2^16 := by
  have narrow : machine = 332#u16 ↔ m = .i386 := by
    have : (machine = 332#u16) ↔ machine.val = 332 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    rw [this,is]; cases m <;> decide
  unfold object.wrap at h
  simp only [lift,bind_ok] at h
  -- The sizes.
  have sum : ∀ {a b c : Std.Usize}, Std.Usize.checked_add a b = some c → c.val = a.val+b.val := by
    intro a b c h
    have := Std.Usize.checked_add_bv_spec a b
    rw [h] at this; exact this.2.1
  cases e1 : Std.Usize.checked_add 60#usize tree.len with
  | none => rw [e1] at h; simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some v1 =>
  have s1 := sum e1
  rw [e1] at h
  simp only [core.option.Try.branch,bind_ok] at h
  have times : 10*rels.val.length ≤ Std.Usize.max → ∃ z, rels.len * 10#usize = ok z ∧ Std.Usize.wrapping_mul rels.len 10#usize = z ∧ z.val = 10*rels.val.length := by
    intro fits
    have len : rels.len.val = rels.val.length := rfl
    obtain ⟨z,mul,wmul,zv⟩ := Straight.timesSize rels.len 10#usize (by rw [len]; simp; omega)
    exact ⟨z,mul,wmul,by rw [zv,len]; simp; omega⟩
  -- The product may only be cut to the size of a word if there are far too many relocations.
  obtain ⟨p,pw⟩ : ∃ p, p = Std.Usize.wrapping_mul rels.len 10#usize := ⟨_,rfl⟩
  have pv : 10*rels.val.length ≤ Std.Usize.max → p.val = 10*rels.val.length := fun fits => by
    obtain ⟨z,_,wmul,zv⟩ := times fits; rw [pw,wmul,zv]
  first
  | rw [← pw] at h
  | (obtain ⟨p',hp,h'⟩ := ResourceSteps.got h
     have hp : rels.len * 10#usize = ok p' := hp
     have whole_ := UScalar.mul_equiv rels.len 10#usize
     rw [show UScalar.mul rels.len 10#usize = ok p' from hp] at whole_
     simp at whole_
     have fits : 10*rels.val.length ≤ Std.Usize.max := by
       have : p'.val ≤ Std.Usize.max := by scalar_tac
       have e : p'.val = rels.val.length*10 := whole_.2.1
       omega
     obtain ⟨z,mul,wmul,_⟩ := times fits
     rw [mul] at hp
     rw [← ok_inj hp,← wmul,← pw] at h'
     clear h
     have h := h')
  cases e2 : Std.Usize.checked_add v1 p with
  | none => rw [e2] at h; simp [core.option.FromResidual.from_residual] at h
  | some v2 =>
  have s2 := sum e2
  rw [e2] at h
  simp only [bind_ok] at h
  cases e3 : Std.Usize.checked_add v2 40#usize with
  | none => rw [e3] at h; simp [core.option.FromResidual.from_residual] at h
  | some v3 =>
  rw [e3] at h
  simp only [bind_ok] at h
  obtain ⟨a1,h1,h⟩ := ResourceSteps.got h
  obtain ⟨a2,h2,h⟩ := ResourceSteps.got h
  obtain ⟨a3,h3,h⟩ := ResourceSteps.got h
  obtain ⟨r1,hr1,h⟩ := ResourceSteps.got h
  obtain ⟨o1,ho1,h⟩ := ResourceSteps.got h
  cases o1 with
  | none => simp [core.option.FromResidual.from_residual] at h
  | some w1 =>
  have x1 := ResourceSteps.small32 hr1 ho1 rfl
  simp only [bind_ok] at h
  obtain ⟨a4,h4,h⟩ := ResourceSteps.got h
  obtain ⟨nsym,hn,h⟩ := ResourceSteps.got h
  obtain ⟨a5,h5,h⟩ := ResourceSteps.got h
  obtain ⟨a6,h6,h⟩ := ResourceSteps.got h
  obtain ⟨a7,h7,h⟩ := ResourceSteps.got h
  obtain ⟨a8,h8,h⟩ := ResourceSteps.got h
  obtain ⟨a9,h9,h⟩ := ResourceSteps.got h
  obtain ⟨r2,hr2,h⟩ := ResourceSteps.got h
  obtain ⟨o2,ho2,h⟩ := ResourceSteps.got h
  cases o2 with
  | none => simp [core.option.FromResidual.from_residual] at h
  | some w2 =>
  have x2 := ResourceSteps.small32 hr2 ho2 rfl
  simp only [bind_ok] at h
  obtain ⟨a10,h10,h⟩ := ResourceSteps.got h
  obtain ⟨a11,h11,h⟩ := ResourceSteps.got h
  obtain ⟨r3,hr3,h⟩ := ResourceSteps.got h
  obtain ⟨o3,ho3,h⟩ := ResourceSteps.got h
  cases o3 with
  | none => simp [core.option.FromResidual.from_residual] at h
  | some w3 =>
  have x3 := ResourceSteps.small32 hr3 ho3 rfl
  simp only [bind_ok] at h
  obtain ⟨a12,h12,h⟩ := ResourceSteps.got h
  obtain ⟨a13,h13,h⟩ := ResourceSteps.got h
  obtain ⟨r4,hr4,h⟩ := ResourceSteps.got h
  obtain ⟨o4,ho4,h⟩ := ResourceSteps.got h
  cases o4 with
  | none => simp [core.option.FromResidual.from_residual] at h
  | some w4 =>
  have x4 := ResourceSteps.small16 hr4 ho4 rfl
  simp only [bind_ok] at h
  obtain ⟨a14,h14,h⟩ := ResourceSteps.got h
  obtain ⟨a15,h15,h⟩ := ResourceSteps.got h
  obtain ⟨a16,h16,h⟩ := ResourceSteps.got h
  obtain ⟨a17,h17,h⟩ := ResourceSteps.got h
  obtain ⟨k,hk,h⟩ := ResourceSteps.got h
  have few : rels.val.length < 2^16 := by
    have : w4.val < 2^16 := w4.bv.isLt
    rw [x4] at this; exact this
  have wide : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
  have pv := pv (by omega)
  have tl : tree.len.val = tree.val.length := rfl
  have total : v2.val = 60+tree.val.length+10*rels.val.length := by rw [s2,s1,pv,tl]; rfl
  have small : v2.val < 2^32 := by
    have : w1.val < 2^32 := w1.bv.isLt
    rw [x1] at this; exact this
  refine ⟨?_,by omega,few⟩
  have type_ : k.val = kind m := by
    cases m
    · obtain rfl : machine = 332#u16 := UScalar.eq_of_val_eq is
      have hk := ok_inj hk
      rw [← hk]; rfl
    · obtain rfl : machine = 34404#u16 := UScalar.eq_of_val_eq is
      have hk := ok_inj hk
      rw [← hk]; rfl
    · obtain rfl : machine = 43620#u16 := UScalar.eq_of_val_eq is
      have hk := ok_inj hk
      rw [← hk]; rfl
  have rsrc_ : raw (Array.make 8#usize [46#u8,114#u8,115#u8,114#u8,99#u8,0#u8,0#u8,0#u8]).val = rsrc := by simp [Array.make]; decide
  have count : nsym.val = if m = .i386 then 2 else 1 := by
    by_cases im : m = .i386
    · rw [ite_eq_left (narrow.mpr im)] at hn; rw [← ok_inj hn,ite_eq_left im]; rfl
    · rw [ite_eq_right fun e => im (narrow.mp e)] at hn; rw [← ok_inj hn,ite_eq_right im]; rfl
  have new : raw (alloc.vec.Vec.with_capacity Std.U8 v3).val = [] := by simp [alloc.vec.Vec.with_capacity]
  have h := loop_is (m := m) (by simp [narrow]) type_ rels _ 0#usize rels.len a17 out rfl rfl h
  rw [h,ResourceFill.extended h17,raw_append,word_is h16,half_is h15,half_is h14,word_is h13,word_is h12,word_is h11,word_is h10,word_is h9,word_is h8,
    ResourceFill.extended h7,raw_append,whole,rsrc_,word_is h6,word_is h5,word_is h4,word_is h3,half_is h2,half_is h1,new,x1,x2,x3,x4,s1,total,count,is,tl]
  simp [wrapped,headers]

/-- **The Lean linker reads the tree** in the object that Bald makes, with an address in the image for each word at `rels`. -/
theorem wrap_reads {m : PeLink.Machine} {tree : Slice Std.U8} {rels : Slice Std.Usize} {machine : Std.U16} {stamp : Std.U32} {out : alloc.vec.Vec Std.U8}
    (is : machine.val = code m) (h : object.wrap tree rels machine stamp = ok (some out)) (some_ : tree.val ≠ []) (inside : ∀ r ∈ rels.val, r.val ≤ tree.val.length)
    (path : String) : PeLink.readObject path ⟨(raw out.val).toArray⟩ = Except.ok (objectOf path m (raw tree.val) (rels.val.map (·.val))) := by
  obtain ⟨bytes,total,few⟩ := wrap_writes is h
  refine wrapped_reads (stamp := stamp.val) (by simpa using bytes) (by simpa using total) (by simpa using few) (fun a mem => ?_) path (by simpa [raw] using some_)
  obtain ⟨r,there,rfl⟩ := List.mem_map.mp mem
  simpa using inside r there

#print axioms wrap_writes
#print axioms wrap_reads
end ResourceObject
