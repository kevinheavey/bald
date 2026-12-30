import PeImageMetadata
import ParLaws
import LeFields
import YieldLoop
import EditedBytes

/-! The writer of the thread-local directory, `set_tls_alignment`: it only writes the word at the end of the directory that the C runtime defines, and that word is what
`characteristics` makes from the alignments of all objects. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_metadata
open PartialLoop (bound)
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
namespace ThreadFill
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Prepared := bald_pe_write_prepare.Prepared (σ := σ)
abbrev Object := bald_coff.CoffObject (σ := σ)

/-- What Bald takes as the alignment that an object with these places asks for. -/
def asks (o : bald_pe_placements.Placements (σ := σ) × Object (σ := σ)) : Result Std.U64 :=
  metadata.set_tls_alignment.closure.Insts.CoreOpsFunctionFnTuplePairShared7PlacementsShared8CoffObjectU64.call () o

/-- Where the word is in the file. -/
def Word (p : Prepared (σ := σ)) (d : bald_pe_write_plan.Def) (f : metadata.TlsDirectory) (at_ : Nat) : Prop :=
  ∃ s n, p.outsecs.val[UScalar.val (ty := .U32) d.out]? = some s ∧ metadata.TlsDirectory.size f = ok n ∧ 
    s.rva.val ≤ (d.rva.val+(n.val-4))%2^64 ∧ at_ = (s.file_off.val+((d.rva.val+(n.val-4))%2^64-s.rva.val))%2^64

/-- The image has thread-local data, and the directory is inside the initialized bytes of its section, which are in the file. `tls_directory` checks that beforehand. -/
def Room (p : Prepared (σ := σ)) (d : bald_pe_write_plan.Def) (f : metadata.TlsDirectory) (len : Nat) : Prop :=
  (∃ x, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) p.out_index
    (Array.make 4#usize [46#u8,116#u8,108#u8,115#u8]).to_slice = ok (some x)) ∧
  ∃ s n raw, p.outsecs.val[UScalar.val (ty := .U32) d.out]? = some s ∧ metadata.TlsDirectory.size f = ok n ∧ bald_pe_write_plan.OutSec.raw_size s = ok raw ∧
    s.rva.val ≤ d.rva.val+(n.val-4) ∧ d.rva.val+n.val ≤ s.rva.val+raw.val ∧ d.rva.val+n.val < 2^64 ∧ s.file_off.val+raw.val ≤ len

theorem index_is {id : bald_pe_write_types.OutputSectionId} {k : Std.Usize} (run : bald_pe_write_types.OutputSectionId.index id = ok k) : k.val = UScalar.val (ty := .U32) id := by
  unfold bald_pe_write_types.OutputSectionId.index at run
  have run : UScalar.cast .Usize id = k := by simpa using run
  rw [← run,UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le id.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))

/-! Sums and differences are the same in both modes of overflow checks, up to 2^64. -/
private theorem size64 : UScalar.size .U64 = 2^64 := by rw [UScalar.size_def]; rfl
private theorem top64 : Std.Usize.max < 2^64 := by
  have := System.Platform.numBits_eq
  rcases this with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h]
private theorem added {x y z : Std.U64} (h : (x+y : Result Std.U64) = ok z) : z.val = (x.val+y.val)%2^64 := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  have lt : z.val < 2^64 := z.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega
private theorem added' {x y z : Std.U64} (h : lift (Std.U64.wrapping_add x y) = ok z) : z.val = (x.val+y.val)%2^64 := by
  obtain rfl : Std.U64.wrapping_add x y = z := by simpa [lift] using h
  rw [Std.U64.wrapping_add_val_eq,size64]
private theorem taken {x : Std.U64} {y z : Std.U64} (h : (x-y : Result Std.U64) = ok z) (_ : y.val ≤ x.val) : z.val = x.val-y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  omega
private theorem taken' {x : Std.U64} {y z : Std.U64} (h : lift (Std.U64.wrapping_sub x y) = ok z) (le : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain rfl : Std.U64.wrapping_sub x y = z := by simpa [lift] using h
  have lt : x.val < 2^64 := x.bv.isLt
  rw [Std.U64.wrapping_sub_val_eq,size64]
  omega
private theorem added_size {x z : Std.Usize} (h : (x+4#usize : Result Std.Usize) = ok z) : z.val = x.val+4 := by
  have := UScalar.add_equiv x 4#usize
  rw [h] at this
  simp at this
  omega
private theorem added_size' {x z : Std.Usize} (h : lift (Std.Usize.wrapping_add x 4#usize) = ok z) : z.val = x.val+4 ∨ z.val < x.val ∧ Std.Usize.max < x.val+4 := by
  obtain rfl : Std.Usize.wrapping_add x 4#usize = z := by simpa [lift] using h
  rw [Std.Usize.wrapping_add_val_eq]
  by_cases h : x.val+4 < UScalar.size .Usize
  · exact .inl (by simpa using Nat.mod_eq_of_lt h)
  · have lt : x.val < UScalar.size .Usize := x.hSize
    have big : 2^32 ≤ UScalar.size .Usize := by rw [UScalar.size_def]; exact Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])
    have eq : UScalar.size .Usize = Std.Usize.size := by simp
    have less : Std.Usize.max < Std.Usize.size := by scalar_tac
    right
    have : (x.val+(4#usize).val)%UScalar.size .Usize = x.val+4-UScalar.size .Usize := by
      rw [Nat.mod_eq_sub_mod (by simpa using (by omega : UScalar.size .Usize ≤ x.val+4)),Nat.mod_eq_of_lt (by simp; omega)]; simp
    omega

private theorem get_mut_exact (s : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ t back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some t,back) ∧
      t.val = (s.val.drop a.val).take (b.val-a.val) ∧ ∀ x : Slice Std.U8, x.val.length = b.val-a.val → (back (some x)).val = s.val.setSlice! a.val x.val := by
  have i : a ≤ b ∧ b ≤ s.length := ⟨order,room⟩
  simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,i,and_self,ite_true]
  refine ⟨_,_,rfl,by simp [List.slice],fun x len => ?_⟩
  have l : x.length = b.val-a.val := len
  simp [l]

/-- **What the writer does.** If there is room, it stores the word that `characteristics` makes from the old one and the alignments of all objects. -/
theorem written {par : bald_par.Par} {file file' : Slice Std.U8} {objects : Slice (Object (σ := σ))} {p : Prepared (σ := σ)} {d f record r}
    (run : metadata.set_tls_alignment par file objects p d f record = ok (r,file')) :
    file' = file ∧ ¬Room p d f file.val.length ∨ ∃ at_ : Std.Usize, ∃ alignments : List Std.U64, ∃ s old c, Word p d f at_.val ∧ at_.val+4 ≤ file.val.length ∧
      bald_par.each asks (p.placements.val.zip objects.val) = ok alignments ∧ s.val = alignments ∧ UScalar.val old = LeFields.word file.val at_.val ∧
      bald_pe_image_metadata.bald_pe_tls_alignment.characteristics old s = ok c ∧ file'.val = LeFields.set file.val at_.val c := by
  unfold metadata.set_tls_alignment at run
  obtain ⟨s0,h0,run⟩ := bound run
  obtain rfl := YieldLoop.same_value h0
  obtain ⟨o,found,run⟩ := bound run
  cases o with
  | none =>
    cases YieldLoop.same_value run
    refine .inl ⟨rfl,fun ⟨⟨x,known⟩,_⟩ => ?_⟩
    cases YieldLoop.same_value (known.symm.trans found)
  | some _ =>
  dsimp only at run
  obtain ⟨i,hi,run⟩ := bound run
  obtain ⟨z,hz,run⟩ := bound run
  obtain ⟨m,hm,run⟩ := bound run
  obtain ⟨al,hal,run⟩ := bound run
  obtain ⟨pr,_,run⟩ := bound run
  obtain ⟨k,hk,run⟩ := bound run
  obtain ⟨sec,hs,run⟩ := bound run
  obtain ⟨n,hn,run⟩ := bound run
  obtain ⟨n4,h4,run⟩ := bound run
  obtain ⟨a,ha,run⟩ := bound run
  obtain ⟨o1,h1,run⟩ := bound run
  obtain ⟨o2,h2,run⟩ := bound run
  obtain ⟨o3,h3,run⟩ := bound run
  have here : p.outsecs.val[UScalar.val (ty := .U32) d.out]? = some sec := by
    have := PartialLoop.got _ hs
    rwa [index_is hk] at this
  have nv : n.val = 24 ∨ n.val = 40 := by
    cases f <;> cases YieldLoop.same_value hn <;> simp
  have small : n4.val = n.val-4 := by first | exact taken h4 (by simp; omega) | exact taken' h4 (by simp; omega)
  have sum : a.val = (d.rva.val+(n.val-4))%2^64 := by rw [← small]; first | exact added ha | exact added' ha
  have top : file.val.length ≤ Std.Usize.max := file.property
  -- With room, the filter and the conversion both let the place through.
  have through : Room p d f file.val.length → ∃ u : Std.Usize, o3 = some u ∧ u.val+4 ≤ file.val.length := by
    rintro ⟨_,s,n',raw,hs',hn',hr,lo,hi,big,long⟩
    obtain rfl := Option.some.inj (here.symm.trans hs')
    obtain rfl := YieldLoop.same_value (hn.symm.trans hn')
    have av : a.val = d.rva.val+(n.val-4) := by rw [sum]; exact Nat.mod_eq_of_lt (by omega)
    obtain rfl := YieldLoop.same_value h1
    have diff := U64.checked_sub_bv_spec a sec.rva
    cases o : U64.checked_sub a sec.rva with
    | none => rw [o] at diff; have : a.val < sec.rva.val := diff; omega
    | some off =>
      rw [o] at h2 diff
      have off_ : a.val-sec.rva.val = off.val := by have := diff.2.1; omega
      clear diff
      simp only [core.option.Option.filter,metadata.set_tls_alignment.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared8U64Bool,
        metadata.set_tls_alignment.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared8U64Bool.call_once] at h2
      have tail : off.val+4 ≤ raw.val := by omega
      obtain ⟨b,hb,h2⟩ := bound h2
      obtain ⟨w,hw,hb⟩ := bound hb
      obtain ⟨raw',hr',hb⟩ := bound hb
      obtain rfl := YieldLoop.same_value (hr.symm.trans hr')
      have wv : w.val = off.val+4 := by
        have : w.val = (off.val+4)%2^64 := by first | exact added hw | exact added' hw
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have yes : decide (w ≤ raw) = true := by rw [decide_eq_true_eq,UScalar.le_equiv]; omega
      obtain rfl : true = b := by rw [← YieldLoop.same_value hb,← yes]
      cases YieldLoop.same_value h2
      simp only [core.option.Option.and_then,metadata.set_tls_alignment.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionUsize,
        metadata.set_tls_alignment.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionUsize.call_once] at h3
      obtain ⟨q,hq,h3⟩ := bound h3
      have whole : q.val = sec.file_off.val+off.val := by
        have : q.val = (sec.file_off.val+off.val)%2^64 := by first | exact added hq | exact added' hq
        have := top64
        rw [‹q.val = _›]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨x,hx,h3⟩ := bound h3
      obtain ⟨x',one,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec q)
      cases YieldLoop.same_value (one.symm.trans hx)
      obtain ⟨u,rfl,uv⟩ := yes (by omega)
      exact ⟨u,by simpa [core.result.Result.ok] using h3.symm,by rw [uv,whole,Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left tail _) long⟩
  cases o3 with
  | none =>
    cases YieldLoop.same_value run
    exact .inl ⟨rfl,fun room => by obtain ⟨_,no,_⟩ := through room; cases no⟩
  | some at_ =>
  dsimp only at run
  obtain ⟨e,he,run⟩ := bound run
  -- Where the word is.
  have place : Word p d f at_.val := by
    obtain rfl := YieldLoop.same_value h1
    have diff := U64.checked_sub_bv_spec a sec.rva
    cases o : U64.checked_sub a sec.rva with
    | none =>
      rw [o] at h2
      cases YieldLoop.same_value (show ok none = ok o2 from h2)
      cases YieldLoop.same_value (show ok none = ok (some at_) from h3)
    | some off =>
      rw [o] at h2 diff
      have over : sec.rva.val ≤ a.val := diff.1
      have off_ : a.val-sec.rva.val = off.val := by have := diff.2.1; omega
      clear diff
      simp only [core.option.Option.filter] at h2
      obtain ⟨b,_,h2⟩ := bound h2
      cases b with
      | false => cases YieldLoop.same_value h2; cases YieldLoop.same_value (show ok none = ok (some at_) from h3)
      | true =>
        cases YieldLoop.same_value h2
        simp only [core.option.Option.and_then,metadata.set_tls_alignment.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionUsize,
          metadata.set_tls_alignment.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64OptionUsize.call_once] at h3
        obtain ⟨q,hq,h3⟩ := bound h3
        have whole : q.val = (sec.file_off.val+off.val)%2^64 := by first | exact added hq | exact added' hq
        obtain ⟨x,hx,h3⟩ := bound h3
        obtain ⟨x',one,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec q)
        cases YieldLoop.same_value (one.symm.trans hx)
        by_cases fits : q.val ≤ Std.Usize.max
        · obtain ⟨u,rfl,uv⟩ := yes fits
          have same : u = at_ := by simpa [core.result.Result.ok] using h3
          subst same
          exact ⟨sec,n,here,hn,sum ▸ over,by rw [uv,whole,← off_,sum]⟩
        · obtain rfl := no (by omega)
          simp [core.result.Result.ok] at h3
  obtain ⟨⟨o4,back⟩,cut,run⟩ := bound run
  have ev : e.val = at_.val+4 ∨ e.val < at_.val ∧ Std.Usize.max < at_.val+4 := by first | exact .inl (added_size he) | exact added_size' he
  by_cases room : at_.val ≤ e.val ∧ e.val ≤ file.val.length
  swap
  · have no : ¬ (at_ ≤ e ∧ e ≤ file.length) := room
    simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,no,ite_false] at cut
    cases YieldLoop.same_value cut
    cases YieldLoop.same_value run
    refine .inl ⟨rfl,fun inside => room ?_⟩
    obtain ⟨u,same,le⟩ := through inside
    obtain rfl := Option.some.inj same
    omega
  have ev : e.val = at_.val+4 := by omega
  obtain ⟨t,back',cut',tv,put⟩ := get_mut_exact file at_ e room.1 room.2
  cases YieldLoop.same_value (cut'.symm.trans cut)
  have tl : t.val.length = 4 := by rw [tv,List.length_take,List.length_drop]; omega
  obtain ⟨arr,from_,arrv⟩ := Stub.array (n := 4#usize) t (by simpa using tl)
  unfold Array.Insts.CoreConvertTryFromMut0SliceTryFromSliceError.try_from at run
  simp only [from_,bind_ok,bind_tc_ok,uncurry_apply_pair,core.result.Result.unwrap,lift] at run
  obtain ⟨c,hc,run⟩ := bound run
  obtain ⟨u,copy,run⟩ := bound run
  obtain rfl : (core.num.U32.to_le_bytes c).to_slice = u := by
    unfold core.slice.Slice.copy_from_slice at copy
    split at copy
    · exact YieldLoop.same_value copy
    · simp at copy
  cases YieldLoop.same_value run
  refine .inr ⟨at_,al.val,al.deref,_,c,place,by omega,?_,by simp [alloc.vec.Vec.deref],?_,hc,?_⟩
  · have deref : p.placements.slice.val = p.placements.val := by first | rfl | simp
    obtain rfl := YieldLoop.same_value (show ok _ = ok i from hi)
    unfold rayon.iter.IndexedParallelIterator.zip.default at hz
    obtain ⟨it,_,hz⟩ := bound hz
    obtain ⟨other,ho,hz⟩ := bound hz
    obtain rfl := YieldLoop.same_value (show ok _ = ok other from ho)
    obtain rfl := YieldLoop.same_value (show ok _ = ok z from hz)
    obtain rfl := YieldLoop.same_value (show ok _ = ok m from hm)
    have both : ParLaws.Gives (rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT _)
        (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT _)) ⟨⟨par,p.placements.slice⟩,⟨it.par,objects⟩⟩ (p.placements.slice.val.zip objects.val) :=
      ParLaws.gives_zip (ParLaws.gives_iter par _) (ParLaws.gives_iter _ objects)
    rw [← deref]
    exact ParLaws.collect_map both metadata.set_tls_alignment.closure.Insts.CoreOpsFunctionFnTuplePairShared7PlacementsShared8CoffObjectU64 () hal
  · rw [Stub.word32,arrv,tv,LeFields.word,show e.val-at_.val = 4 by omega]
  · exact put _ (by rw [show e.val-at_.val = 4 by omega]; exact LeFields.bytes_length c)

/-- **It touches nothing but that word.** -/
theorem alone {par : bald_par.Par} {file file' : Slice Std.U8} {objects : Slice (Object (σ := σ))} {p : Prepared (σ := σ)} {d f record r}
    (run : metadata.set_tls_alignment par file objects p d f record = ok (r,file')) :
    ∃ edits, Edited (bytes file.val) (bytes file'.val) edits ∧ ∀ e ∈ edits, Word p d f e.1 ∧ e.2 = 4 := by
  rcases written run with ⟨rfl,_⟩ | ⟨at_,_,_,_,c,place,room,_,_,_,_,is⟩
  · exact ⟨[],.refl,by simp⟩
  · refine ⟨[(at_.val,4)],EditedBytes.edited (by rw [is,LeFields.set_length]) fun i free => ?_,by simpa using place⟩
    rw [is]
    exact LeFields.set_other _ _ _ _ room (free _ (.head _))

#print axioms written
#print axioms alone
end ThreadFill
