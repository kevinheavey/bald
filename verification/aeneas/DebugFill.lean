import SentinelFill

/-! What Bald writes for the debug directory: its entries, the CodeView record and the word of extended characteristics. It touches nothing else. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_image
open PartialLoop (Gives)
open TrapFill (index_is range_of)
open EditedBytes (range_edited)
open SentinelFill (got added added' less less')
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
namespace DebugFill
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Every edit is inside one of these ranges of the file. -/
def Within (regions : List (Nat × Nat)) (file out : Slice Std.U8) : Prop :=
  ∃ edits, Edited (bytes file.val) (bytes out.val) edits ∧ ∀ e ∈ edits, ∃ r ∈ regions, r.1 ≤ e.1 ∧ e.1+e.2 ≤ r.1+r.2

theorem Within.edited {regions file out} (h : Within regions file out) : Edited (bytes file.val) (bytes out.val) regions := by
  obtain ⟨edits,edited,all⟩ := h
  exact edited.wider fun e mem => .inr (all e mem)

theorem Within.more {regions file f g} {e : Nat × Nat} (h : Within regions file f) (one : Edited (bytes f.val) (bytes g.val) [e])
    (inside : ∃ r ∈ regions, r.1 ≤ e.1 ∧ e.1+e.2 ≤ r.1+r.2) : Within regions file g := by
  obtain ⟨edits,edited,all⟩ := h
  refine ⟨_,edited.trans one,fun x mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact all x mem
  · rw [List.mem_singleton.mp mem]; exact inside

theorem range_bounds {s t : Slice Std.U8} {r : core.ops.range.Range Std.Usize} {back}
    (cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r = ok (t,back)) : r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length := by
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at cut
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
  split at cut
  · rename_i h; exact ⟨by simpa using h.1,by simpa using h.2⟩
  · simp at cut

theorem copy_length {s t u : Slice Std.U8} (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = ok u) : u.val.length = s.val.length := by
  unfold core.slice.Slice.copy_from_slice at copy
  split at copy
  · rename_i same
    rw [← YieldLoop.same_value copy]
    have := congrArg UScalar.val same
    simpa using this.symm
  · simp at copy

/-- A sum that didn't wrap around, since the range up to it is one. -/
theorem next_of {x y z : Std.Usize} (h : (x+y : Result Std.Usize) = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (le : x.val ≤ z.val) : z.val = x.val+y.val := by
  rcases h with h | h
  · have := UScalar.add_equiv x y
    rw [h] at this
    simp at this
    omega
  · obtain rfl := YieldLoop.same_value h
    have lt := x.hSize
    have lt' := y.hSize
    rw [Std.Usize.wrapping_add_val_eq] at le ⊢
    by_cases small : x.val+y.val < UScalar.size .Usize
    · exact Nat.mod_eq_of_lt small
    · have : (x.val+y.val)%UScalar.size .Usize = x.val+y.val-UScalar.size .Usize := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

theorem usize_small (x : Std.Usize) : x.val < 2^64 :=
  Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]))

/-- A sum inside a range that there is. -/
theorem inside_of {x y z t : Std.Usize} (h : (x+y : Result Std.Usize) = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (le : x.val+y.val ≤ t.val) : z.val = x.val+y.val := by
  rcases h with h | h
  · have := UScalar.add_equiv x y
    rw [h] at this
    simp at this
    omega
  · obtain rfl := YieldLoop.same_value h
    rw [Std.Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le t.hSize)

/-- A word of four bytes. -/
theorem put_edited {s out : Slice Std.U8} {at_ : Std.Usize} {v : Std.U32}
    (run : bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s at_ v = ok out) :
    Edited (bytes s.val) (bytes out.val) [(at_.val,4)] := by
  unfold bald_binary_read.endian.ByteOrder.put_at.default at run
  obtain ⟨i,hi,run⟩ := PartialLoop.bound run
  obtain ⟨j,hj,run⟩ := PartialLoop.bound run
  obtain ⟨⟨t,back⟩,cut,run⟩ := PartialLoop.bound run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  obtain ⟨b,_,run⟩ := PartialLoop.bound run
  obtain ⟨c,_,run⟩ := PartialLoop.bound run
  obtain ⟨d,copy,run⟩ := PartialLoop.bound run
  obtain rfl : back d = out := by simpa using run
  have four : i = 4#usize := by
    have hi := YieldLoop.same_value (show ok U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE = ok i from hi)
    unfold U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE at hi
    exact hi.symm
  subst four
  have bounds := range_bounds cut
  have stop := next_of (by first | exact .inl hj | exact .inr hj) bounds.1
  have := range_edited cut (copy_length copy)
  rwa [stop,Nat.add_sub_cancel_left] at this

/-- A word at `n` from the start of a range that there is. -/
theorem Within.word {regions file f g} {start n i last : Std.Usize} {v : Std.U32} (h : Within regions file f)
    (sum : (start+n : Result Std.Usize) = ok i ∨ lift (Std.Usize.wrapping_add start n) = ok i) (le : start.val+n.val+4 ≤ last.val)
    (put : bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f i v = ok g)
    (inside : ∃ r ∈ regions, r.1 ≤ start.val+n.val ∧ start.val+n.val+4 ≤ r.1+r.2) : Within regions file g := by
  have := inside_of (t := last) sum (by omega)
  exact h.more (put_edited put) (by simpa only [this] using inside)

/-- Where the data end that the debug directory leads to, from the start of the section. -/
def stop (d : bald_pe_write_plan.DebugPlan) : Nat := match d.cet_off with
  | some at_ => at_.val+4
  | none => d.record_off.val+d.record_size.val

/-- The bytes of the entries. -/
def entries (d : bald_pe_write_plan.DebugPlan) : Nat := if d.cet_off.isSome ∧ d.record_size.val ≠ 0 then 56 else 28

/-- The entries come first, and all of it has offsets of 64 bits. -/
structure Sane (d : bald_pe_write_plan.DebugPlan) : Prop where
  entries : d.directory_off.val+entries d ≤ stop d
  small : stop d < 2^64

/-- The parts of the file for the debug directory `d` in the section `s`. -/
def regions (d : bald_pe_write_plan.DebugPlan) (s : bald_pe_write_plan.OutSec) : List (Nat × Nat) :=
  [(s.file_off.val+d.directory_off.val,stop d-d.directory_off.val),(s.file_off.val+d.record_off.val,d.record_size.val)]

set_option hygiene false in
/-- The entry and the record for the PDB, after `f`. Both forms of the directory end with them. -/
macro "write_record" : tactic => `(tactic| (
  rename_i no
  have nz : d.record_size.val ≠ 0 := fun e => no (UScalar.eq_of_val_eq e)
  refine Gives.step fun o2 h2' => ?_
  have h2' := YieldLoop.same_value h2'
  cases o2 with
  | none => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | some rec_ =>
  have recv : rec_.val = s.file_off.val+d.record_off.val := (by have := U64.checked_add_bv_spec s.file_off d.record_off; rw [h2'] at this; exact this.2.1)
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun r5 hr5 => ?_
  cases r5 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | Ok first =>
  obtain ⟨sv5,ev5⟩ := range_of hr5
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun r6 hr6 => Gives.step fun r7 hr7 => ?_
  cases r7 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | Ok wide =>
  have widev : wide.val = d.record_size.val := by
    obtain ⟨x,run,v,rfl,vv⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from.step_spec d.record_size)
    obtain rfl := YieldLoop.same_value (hr6.symm.trans run)
    have hr7 := YieldLoop.same_value (show ok (core.result.Result.Ok v) = ok (core.result.Result.Ok wide) from hr7)
    cases hr7
    exact vv
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun r8 hr8 => ?_
  cases r8 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | Ok part_ =>
  obtain ⟨sv8,ev8⟩ := range_of hr8
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun path _ => Gives.step fun c hc1 => Gives.step fun s4 hs4 => Gives.step fun o3 h3' => Gives.step fun o4 h4' => ?_
  cases o4 with
  | none => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | some need =>
  have needv : need.val = 24+s4.val.length+1 := by
    have h3' := YieldLoop.same_value h3'
    cases o3 with
    | none => exact absurd (YieldLoop.same_value (show ok none = ok (some need) from h4')) (by simp)
    | some x =>
      have h4' : Usize.checked_add x 1#usize = some need := YieldLoop.same_value (show ok (Usize.checked_add x 1#usize) = ok (some need) from h4')
      have a := Usize.checked_add_bv_spec 24#usize s4.len
      rw [h3'] at a
      have b := Usize.checked_add_bv_spec x 1#usize
      rw [h4'] at b
      have a := a.2.1
      have b := b.2.1
      simp at a b
      omega
  simp only [bind_ok,bind_tc_ok]
  split
  · iterate 4 refine Gives.step fun _ _ => ?_
    exact Gives.ret (.inr ⟨s,here,F⟩)
  rename_i enough
  refine Gives.step fun o5 _ => ?_
  cases o5 with
  | none => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | some rva =>
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun r11 _ => Gives.step fun r12 _ => ?_
  cases r12 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | Ok rva =>
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun r13 _ => Gives.step fun r14 _ => ?_
  cases r14 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
  | Ok at_ =>
  simp only [bind_ok,bind_tc_ok]
  have fv : first.end.val = first.start.val+28 := by rw [ev5,sv5]; rfl
  have pv : part_.end.val = part_.start.val+d.record_size.val := by omega
  have least : entries d ≥ 28 := by unfold entries; split <;> decide
  have needs : 24+s4.val.length+1 ≤ d.record_size.val := by have : ¬ wide.val < need.val := enough; omega
  refine Gives.step fun a1 g1 => Gives.step fun f1 w1 => ?_
  have F := F.word (last := first.end) (by first | exact .inl g1 | exact .inr g1) (by change _+4+4 ≤ _; omega) w1 (entry (e := (first.start.val+4,4)) (by dsimp only; omega) (by dsimp only; omega))
  refine Gives.step fun a2 g2 => Gives.step fun f2 w2 => ?_
  have F := F.word (last := first.end) (by first | exact .inl g2 | exact .inr g2) (by change _+12+4 ≤ _; omega) w2 (entry (e := (first.start.val+12,4)) (by dsimp only; omega) (by dsimp only; omega))
  refine Gives.step fun a3 g3 => Gives.step fun f3 w3 => ?_
  have F := F.word (last := first.end) (by first | exact .inl g3 | exact .inr g3) (by change _+16+4 ≤ _; omega) w3 (entry (e := (first.start.val+16,4)) (by dsimp only; omega) (by dsimp only; omega))
  refine Gives.step fun a4 g4 => Gives.step fun f4 w4 => ?_
  have F := F.word (last := first.end) (by first | exact .inl g4 | exact .inr g4) (by change _+20+4 ≤ _; omega) w4 (entry (e := (first.start.val+20,4)) (by dsimp only; omega) (by dsimp only; omega))
  refine Gives.step fun a5 g5 => Gives.step fun f5 w5 => ?_
  have F := F.word (last := first.end) (by first | exact .inl g5 | exact .inr g5) (by change _+24+4 ≤ _; omega) w5 (entry (e := (first.start.val+24,4)) (by dsimp only; omega) (by dsimp only; omega))
  refine Gives.step fun f6 w6 => ?_
  have F : Within (regions d s) file f6 := by
    split at w6
    · rw [← YieldLoop.same_value w6]; exact F
    -- Without overflow checks some sums come twice.
    first
    | (obtain ⟨b1,k1,w6⟩ := PartialLoop.bound w6
       obtain ⟨⟨t1,back1⟩,cut1,w6⟩ := PartialLoop.bound w6
       obtain ⟨_,_,w6⟩ := PartialLoop.bound w6
       obtain ⟨u1,copy1,w6⟩ := PartialLoop.bound w6
       obtain ⟨b2,k2,w6⟩ := PartialLoop.bound w6
       obtain ⟨⟨t2,back2⟩,cut2,w6⟩ := PartialLoop.bound w6
       obtain ⟨_,_,w6⟩ := PartialLoop.bound w6
       obtain ⟨u2,copy2,w6⟩ := PartialLoop.bound w6
       have b1v : b1.val = part_.start.val+4 := inside_of (t := part_.end) (by first | exact .inl k1 | exact .inr k1) (by change _+4 ≤ _; omega)
       have b2v : b2.val = part_.start.val+20 := inside_of (t := part_.end) (by first | exact .inl k2 | exact .inr k2) (by change _+20 ≤ _; omega)
       have F := F.more (range_edited cut1 (copy_length copy1)) (record (by dsimp only; omega) (by dsimp only; omega))
       have F := F.more (range_edited cut2 (copy_length copy2)) (record (by dsimp only; omega) (by dsimp only; omega))
       exact F.more (put_edited w6) (record (by dsimp only; omega) (by dsimp only; omega)))
    | (obtain ⟨b1,k1,w6⟩ := PartialLoop.bound w6
       obtain ⟨⟨t1,back1⟩,cut1,w6⟩ := PartialLoop.bound w6
       obtain ⟨_,_,w6⟩ := PartialLoop.bound w6
       obtain ⟨u1,copy1,w6⟩ := PartialLoop.bound w6
       obtain ⟨b1',k1',w6⟩ := PartialLoop.bound w6
       obtain ⟨b2,k2,w6⟩ := PartialLoop.bound w6
       obtain ⟨⟨t2,back2⟩,cut2,w6⟩ := PartialLoop.bound w6
       obtain ⟨_,_,w6⟩ := PartialLoop.bound w6
       obtain ⟨u2,copy2,w6⟩ := PartialLoop.bound w6
       obtain ⟨b2',k2',w6⟩ := PartialLoop.bound w6
       have b1v : b1.val = part_.start.val+4 := inside_of (t := part_.end) (.inr k1) (by change _+4 ≤ _; omega)
       have b1v' : b1'.val = part_.start.val+4 := inside_of (t := part_.end) (.inr k1') (by change _+4 ≤ _; omega)
       have b2v : b2.val = part_.start.val+20 := inside_of (t := part_.end) (.inr k2) (by change _+20 ≤ _; omega)
       have b2v' : b2'.val = part_.start.val+20 := inside_of (t := part_.end) (.inr k2') (by change _+20 ≤ _; omega)
       have F := F.more (range_edited cut1 (copy_length copy1)) (record (by dsimp only; omega) (by dsimp only; omega))
       have F := F.more (range_edited cut2 (copy_length copy2)) (record (by dsimp only; omega) (by dsimp only; omega))
       exact F.more (put_edited w6) (record (by dsimp only; omega) (by dsimp only; omega)))
  -- Without overflow checks some sums come twice.
  first
  | (refine Gives.step fun path' same => Gives.step fun b3 k3 => Gives.step fun s5 hs5 => Gives.step fun b4 k4 => ?_
     have s5v : s5 = s4 := by
       have := YieldLoop.same_value (same.symm.trans hc1)
       subst this
       exact YieldLoop.same_value (hs5.symm.trans hs4)
     subst s5v
     have b3v : b3.val = part_.start.val+24 := inside_of (t := part_.end) (by first | exact .inl k3 | exact .inr k3) (by change _+24 ≤ _; omega)
     have b4v : b4.val = b3.val+s5.val.length := (inside_of (t := part_.end) (by first | exact .inl k4 | exact .inr k4) (by simp; omega)).trans (by simp)
     refine Gives.step fun ⟨t3,back3⟩ cut3 => Gives.step fun u3 copy3 => Gives.ret (.inr ⟨s,here,?_⟩)
     exact F.more (range_edited cut3 (copy_length copy3)) (record (by dsimp only; omega) (by dsimp only; omega)))
  | (refine Gives.step fun path' same => Gives.step fun b3 k3 => Gives.step fun b3' k3' => Gives.step fun s5 hs5 => Gives.step fun b4 k4 => ?_
     have s5v : s5 = s4 := by
       have := YieldLoop.same_value (same.symm.trans hc1)
       subst this
       exact YieldLoop.same_value (hs5.symm.trans hs4)
     subst s5v
     have b3v : b3.val = part_.start.val+24 := inside_of (t := part_.end) (.inr k3) (by change _+24 ≤ _; omega)
     have b3v' : b3'.val = part_.start.val+24 := inside_of (t := part_.end) (.inr k3') (by change _+24 ≤ _; omega)
     have b4v : b4.val = b3'.val+s5.val.length := (inside_of (t := part_.end) (.inr k4) (by simp; omega)).trans (by simp)
     refine Gives.step fun ⟨t3,back3⟩ cut3 => Gives.step fun u3 copy3 => Gives.ret (.inr ⟨s,here,?_⟩)
     exact F.more (range_edited cut3 (copy_length copy3)) (record (by dsimp only; omega) (by dsimp only; omega)))))

/-- **The debug directory and what it leads to.** -/
theorem directory {file file' : Slice Std.U8} {p : bald_pe_write_prepare.Prepared (σ := σ)} {r} (sane : ∀ d, p.debug_plan = some d → Sane d) (run : write_debug_directory file p = ok (r,file')) :
    match p.debug_plan with
    | none => file' = file
    | some d => file' = file ∨ ∃ s, p.outsecs.val[UScalar.val (ty := .U32) d.out]? = some s ∧ Edited (bytes file.val) (bytes file'.val) (regions d s) := by
  suffices Gives (write_debug_directory file p) fun r => match p.debug_plan with
      | none => r.2 = file
      | some d => r.2 = file ∨ ∃ s, p.outsecs.val[UScalar.val (ty := .U32) d.out]? = some s ∧ Within (regions d s) file r.2 by
    have := this _ run
    cases h : p.debug_plan with
    | none => rw [h] at this; exact this
    | some d => rw [h] at this; exact this.imp_right fun ⟨s,hs,h⟩ => ⟨s,hs,h.edited⟩
  clear run
  unfold write_debug_directory
  cases hd : p.debug_plan with
  | none => exact Gives.ret rfl
  | some d =>
  dsimp only
  refine Gives.step fun k hk => Gives.step fun o ho => ?_
  have ho := got ho
  rw [index_is hk] at ho
  cases o with
  | none =>
    simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    exact Gives.step fun _ _ => Gives.ret (.inl rfl)
  | some s =>
  have here : p.outsecs.val[UScalar.val (ty := .U32) d.out]? = some s := by simpa [alloc.vec.Vec.deref] using ho.symm
  simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  obtain ⟨ordered,small⟩ := sane d hd
  refine Gives.step fun o1 h1 => ?_
  have h1 := YieldLoop.same_value h1
  cases o1 with
  | none =>
    simp only [bind_ok,bind_tc_ok]
    exact Gives.step fun _ _ => Gives.ret (.inl rfl)
  | some dir =>
  have dirv : dir.val = s.file_off.val+d.directory_off.val := (by have := U64.checked_add_bv_spec s.file_off d.directory_off; rw [h1] at this; exact this.2.1)
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun size hsize => Gives.step fun i2 h2 => Gives.step fun last hlast => Gives.step fun i3 h3 => ?_
  have hsize := YieldLoop.same_value hsize
  have sizev : size.val = d.record_size.val := by rw [← hsize]; simp
  have sum : i2.val = (d.record_off.val+size.val)%2^64 := by first | exact added h2 | exact added' h2
  have lastv : last.val = stop d := by
    unfold stop at small ⊢
    cases hc : d.cet_off with
    | none =>
      rw [hc] at hlast small
      rw [← YieldLoop.same_value (show ok i2 = ok last from hlast),sum,sizev]
      exact Nat.mod_eq_of_lt small
    | some c =>
      rw [hc] at hlast small
      have hlast : write_debug_directory.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once () c = ok last := hlast
      unfold write_debug_directory.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once at hlast
      have : last.val = (c.val+4)%2^64 := by first | exact added hlast | exact added' hlast
      rw [this]
      exact Nat.mod_eq_of_lt small
  have span : i3.val = stop d-d.directory_off.val := by
    have : (i3.val+d.directory_off.val)%2^64 = last.val := by first | exact less h3 | exact less' h3
    have lt : i3.val < 2^64 := i3.bv.isLt
    have lt' : d.directory_off.val < 2^64 := d.directory_off.bv.isLt
    have := ordered
    omega
  -- Ranges of the entries and of the record.
  have entry : ∀ {e : Nat × Nat}, dir.val ≤ e.1 → e.1+e.2 ≤ dir.val+entries d → ∃ r ∈ regions d s, r.1 ≤ e.1 ∧ e.1+e.2 ≤ r.1+r.2 :=
    fun {e} lo hi => ⟨_,.head _,by dsimp only; omega,by dsimp only; omega⟩
  have record : ∀ {e : Nat × Nat}, s.file_off.val+d.record_off.val ≤ e.1 → e.1+e.2 ≤ s.file_off.val+d.record_off.val+d.record_size.val →
      ∃ r ∈ regions d s, r.1 ≤ e.1 ∧ e.1+e.2 ≤ r.1+r.2 := fun {e} lo hi => ⟨_,.tail _ (.head _),lo,hi⟩
  refine Gives.step fun r2 hr2 => ?_
  cases r2 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inl rfl)
  | Ok w =>
  have wv : w.val = i3.val := by
    obtain ⟨x,run,some_,none_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec i3)
    obtain rfl := YieldLoop.same_value (hr2.symm.trans run)
    by_cases le : i3.val ≤ Std.Usize.max
    · obtain ⟨y,e,yv⟩ := some_ le
      cases e; exact yv
    · cases none_ (by omega)
  simp only [bind_ok,bind_tc_ok]
  refine Gives.step fun r3 hr3 => ?_
  cases r3 with
  | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inl rfl)
  | Ok whole =>
  simp only [bind_ok,bind_tc_ok]
  obtain ⟨sv,ev⟩ := range_of hr3
  refine Gives.step fun ⟨t,back⟩ cut => Gives.step fun t' fill => ?_
  have len : t'.val.length = t.val.length := by
    obtain ⟨_,run,same,_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 t 0#u8 (by simp))
    cases YieldLoop.same_value (fill.symm.trans run)
    exact same
  have room : dir.val+(stop d-d.directory_off.val) ≤ file.val.length := by have := (range_bounds cut).2; omega
  have F : Within (regions d s) file (back t') :=
    ⟨_,range_edited cut len,fun e mem => ⟨_,.head _,by rw [List.mem_singleton.mp mem]; dsimp only; omega,by rw [List.mem_singleton.mp mem]; dsimp only; omega⟩⟩
  generalize back t' = f at F
  -- What comes before the record.
  have large : file.val.length < 2^64 := by have := usize_small file.len; simpa using this
  cases hc : d.cet_off with
  | none =>
    dsimp only
    split
    · exact Gives.ret (.inr ⟨s,here,F⟩)
    write_record
  | some c =>
    dsimp only
    have cv : stop d = c.val+4 := by unfold stop; rw [hc]
    refine Gives.step fun ⟨g,skip⟩ hg => ?_
    have hg : g = f ∧ skip.val = (if d.record_size.val = 0 then 0 else 28) := by
      split at hg <;> rename_i zero
      · obtain ⟨rfl,rfl⟩ := Prod.mk.injEq .. ▸ YieldLoop.same_value hg
        exact ⟨rfl,by rw [zero]; rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.injEq .. ▸ YieldLoop.same_value hg
        exact ⟨rfl,by rw [ite_eq_right fun e : d.record_size.val = 0 => zero (UScalar.eq_of_val_eq e)]; rfl⟩
    obtain ⟨rfl,skipv⟩ := hg
    have wide_ : skip.val+28 = entries d := by unfold entries; rw [hc,skipv]; by_cases h : d.record_size.val = 0 <;> simp [h]
    refine Gives.step fun second h5 => Gives.step fun r4 hr4 => ?_
    have secv : second.val = dir.val+skip.val := by
      have : second.val = (dir.val+skip.val)%2^64 := by first | exact added h5 | exact added' h5
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    cases r4 with
    | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
    | Ok row =>
    obtain ⟨sv4,ev4⟩ := range_of hr4
    simp only [bind_ok,bind_tc_ok]
    refine Gives.step fun word h8 => Gives.step fun r5 hr5 => ?_
    have wordv : word.val = s.file_off.val+c.val := by
      have : word.val = (s.file_off.val+c.val)%2^64 := by first | exact added h8 | exact added' h8
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    cases r5 with
    | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
    | Ok place =>
    obtain ⟨sv5,ev5⟩ := range_of hr5
    simp only [bind_ok,bind_tc_ok]
    have rv : row.end.val = row.start.val+28 := by rw [ev4,sv4]; rfl
    refine Gives.step fun a1 g1 => Gives.step fun f1 w1 => ?_
    have F := F.word (last := row.end) (by first | exact .inl g1 | exact .inr g1) (by change _+4+4 ≤ _; omega) w1 (entry (e := (row.start.val+4,4)) (by dsimp only; omega) (by dsimp only; omega))
    refine Gives.step fun a2 g2 => Gives.step fun f2 w2 => ?_
    have F := F.word (last := row.end) (by first | exact .inl g2 | exact .inr g2) (by change _+12+4 ≤ _; omega) w2 (entry (e := (row.start.val+12,4)) (by dsimp only; omega) (by dsimp only; omega))
    refine Gives.step fun a3 g3 => Gives.step fun f3 w3 => ?_
    have F := F.word (last := row.end) (by first | exact .inl g3 | exact .inr g3) (by change _+16+4 ≤ _; omega) w3 (entry (e := (row.start.val+16,4)) (by dsimp only; omega) (by dsimp only; omega))
    refine Gives.step fun a4 g4 => Gives.step fun rva _ => Gives.step fun r6 _ => ?_
    cases r6 with
    | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
    | Ok rva =>
    simp only [bind_ok,bind_tc_ok]
    refine Gives.step fun f4 w4 => ?_
    have F := F.word (last := row.end) (by first | exact .inl g4 | exact .inr g4) (by change _+20+4 ≤ _; omega) w4 (entry (e := (row.start.val+20,4)) (by dsimp only; omega) (by dsimp only; omega))
    refine Gives.step fun a5 g5 => Gives.step fun r7 _ => ?_
    cases r7 with
    | Err e => simp only [bind_ok,bind_tc_ok]; exact Gives.step fun _ _ => Gives.ret (.inr ⟨s,here,F⟩)
    | Ok pointer =>
    simp only [bind_ok,bind_tc_ok]
    refine Gives.step fun f5 w5 => ?_
    have F := F.word (last := row.end) (by first | exact .inl g5 | exact .inr g5) (by change _+24+4 ≤ _; omega) w5 (entry (e := (row.start.val+24,4)) (by dsimp only; omega) (by dsimp only; omega))
    refine Gives.step fun f6 w6 => ?_
    have F := F.more (put_edited w6) ⟨_,.head _,by dsimp only; omega,by dsimp only; omega⟩
    split
    · exact Gives.ret (.inr ⟨s,here,F⟩)
    write_record

#print axioms directory
end DebugFill
