import PePseudoReloc
import LeFields

/-! MinGW's runtime adds the address of an imported variable to a field after loading. A 32-bit field may then wrap, so the linker
stores a wrapped address there, but only at the relocations that it put into the runtime's table. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_pseudo_reloc
open LeFields (word)
namespace PseudoField
set_option linter.unusedSimpArgs false

abbrev Site := Std.Usize × Std.Usize × Std.Usize

/-- A number that orders sites by object, section and relocation. -/
def rank (s : Site) : Nat := s.1.val * 2^128 + s.2.1.val * 2^64 + s.2.2.val

private theorem word64 (x : Std.Usize) : x.val < 2^64 := by
  have h : x.val < 2 ^ System.Platform.numBits := x.bv.isLt
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

theorem rank_inj {a b : Site} (h : rank a = rank b) : a = b := by
  obtain ⟨a,b',c⟩ := a; obtain ⟨d,e,f⟩ := b
  unfold rank at h
  have := word64 b'; have := word64 c; have := word64 e; have := word64 f
  simp only at *
  have x : a = d := UScalar.eq_of_val_eq (by omega)
  have y : b' = e := UScalar.eq_of_val_eq (by omega)
  have z : c = f := UScalar.eq_of_val_eq (by omega)
  rw [x,y,z]

private theorem ordered (p q : Site) :
    core.tuple.OrdTriple.cmp core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdUsize p q = ok (compare (rank p) (rank q)) := by
  have part (x y : Std.Usize) : core.cmp.impls.OrdUsize.cmp x y = compare x.val y.val := rfl
  obtain ⟨a,b,c⟩ := p; obtain ⟨d,e,f⟩ := q
  have := word64 b; have := word64 c; have := word64 e; have := word64 f
  simp only [core.tuple.OrdTriple.cmp,core.tuple.OrdPair.cmp,liftFun2,part,bind_ok,bind_tc_ok]
  have hp : rank (a,b,c) = a.val * 2^128 + b.val * 2^64 + c.val := rfl
  have hq : rank (d,e,f) = d.val * 2^128 + e.val * 2^64 + f.val := rfl
  rcases Nat.lt_trichotomy a.val d.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (show rank (a,b,c) < rank (d,e,f) by omega)]
  · rw [Nat.compare_eq_eq.mpr h]
    rcases Nat.lt_trichotomy b.val e.val with k | k | k
    · rw [Nat.compare_eq_lt.mpr k,Nat.compare_eq_lt.mpr (show rank (a,b,c) < rank (d,e,f) by omega)]
    · rw [Nat.compare_eq_eq.mpr k]
      rcases Nat.lt_trichotomy c.val f.val with m | m | m
      · rw [Nat.compare_eq_lt.mpr m,Nat.compare_eq_lt.mpr (show rank (a,b,c) < rank (d,e,f) by omega)]
      · rw [Nat.compare_eq_eq.mpr m,Nat.compare_eq_eq.mpr (show rank (a,b,c) = rank (d,e,f) by omega)]
      · rw [Nat.compare_eq_gt.mpr m,Nat.compare_eq_gt.mpr (show rank (d,e,f) < rank (a,b,c) by omega)]
    · rw [Nat.compare_eq_gt.mpr k,Nat.compare_eq_gt.mpr (show rank (d,e,f) < rank (a,b,c) by omega)]
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (show rank (d,e,f) < rank (a,b,c) by omega)]

/-- How many of an ascending list are below a bound. -/
private theorem below (l : List Nat) (up : l.Pairwise (· < ·)) (k : Nat) :
    ∃ n ≤ l.length, ∀ i (h : i < l.length), l[i] < k ↔ i < n := by
  induction l with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at up
    obtain ⟨n,le,is⟩ := ih up.2
    by_cases c : x < k
    · refine ⟨n+1,by simpa using le,fun i h => ?_⟩
      cases i with
      | zero => simpa using c
      | succ i => simpa using is i (by simpa using h)
    · refine ⟨0,by simp,fun i h => ?_⟩
      cases i with
      | zero => simpa using c
      | succ i =>
        have := up.1 _ (List.getElem_mem (l := xs) (n := i) (by simpa using h))
        simp only [List.getElem_cons_succ,Nat.not_lt_zero,iff_false]
        omega

/-- The binary search fails exactly if no entry has the site. -/
private theorem found (es : alloc.vec.Vec Entry) (up : (es.val.map fun e => rank e.input).Pairwise (· < ·)) (site : Site) :
    ∃ r, core.slice.Slice.binary_search_by_key
        Table.apply_narrow_address.closure.Insts.CoreOpsFunctionFnMutTupleShared4EntryTupleUsizeUsizeUsize
        (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdUsize) (alloc.vec.Vec.deref es) site () = ok r ∧
      core.result.Result.is_err r = ok (decide (¬ ∃ e ∈ es.val, e.input = site)) := by
  obtain ⟨n,le,is⟩ := below _ up (rank site)
  rw [List.length_map] at le
  have is : ∀ i (y : i < es.val.length), rank es.val[i].input < rank site ↔ i < n := fun i y => by
    have := is i (by simpa using y)
    rwa [List.getElem_map] at this
  have mono : ∀ i j (y : j < es.val.length) (lt : i < j), rank es.val[i].input < rank es.val[j].input := fun i j y lt => by
    have := List.pairwise_iff_getElem.mp up i j (by simp; omega) (by simpa using y) lt
    simpa using this
  let cmp := core.slice.Slice.binary_search_by_key.compare
    Table.apply_narrow_address.closure.Insts.CoreOpsFunctionFnMutTupleShared4EntryTupleUsizeUsizeUsize
    (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdUsize) site
  have step : ∀ i (y : i < es.val.length), cmp.call_mut () es.val[i] = ok (compare (rank es.val[i].input) (rank site),()) := by
    intro i y
    have := ordered es.val[i].input site
    simp only [cmp,core.slice.Slice.binary_search_by_key.compare,
      Table.apply_narrow_address.closure.Insts.CoreOpsFunctionFnMutTupleShared4EntryTupleUsizeUsizeUsize.call_mut,
      bind_ok,bind_tc_ok,uncurry,this]
  have deref : (alloc.vec.Vec.deref es).val = es.val := by simp [alloc.vec.Vec.deref]
  unfold core.slice.Slice.binary_search_by_key
  by_cases hit : ∃ y : n < es.val.length, es.val[n].input = site
  · obtain ⟨y,eq⟩ := hit
    have order : core.slice.Slice.binary_search_by.ordered cmp (alloc.vec.Vec.deref es) () n (n+1) := by
      intro i x
      have x : i < es.val.length := by rw [deref] at x; exact x
      simp only [deref]
      rw [step i x]
      have := is i x
      by_cases c : i < n
      · rw [Nat.compare_eq_lt.mpr (this.mpr c),ite_eq_left c]
      · rw [ite_eq_right c]
        by_cases d : i < n + 1
        · have : i = n := by omega
          subst this
          rw [Nat.compare_eq_eq.mpr (by rw [eq]),ite_eq_left d]
        · have := mono n i x (by omega)
          rw [Nat.compare_eq_gt.mpr (by rwa [eq] at this),ite_eq_right d]
    have run := core.slice.Slice.binary_search_by.eq cmp (alloc.vec.Vec.deref es) () _ _ (Nat.le_succ n) (by rw [deref]; omega) order
    refine ⟨_,run,?_⟩
    rw [decide_eq_false (not_not.mpr ⟨_,List.getElem_mem y,eq⟩)]
    simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_succ_self,ite_true,core.result.Result.is_err]
  · have none_ : ¬ ∃ e ∈ es.val, e.input = site := by
      rintro ⟨e,m,eq⟩
      obtain ⟨i,y,rfl⟩ := List.mem_iff_getElem.mp m
      have ge : ¬ i < n := fun lt => by have := (is i y).mpr lt; rw [eq] at this; omega
      by_cases c : i = n
      · subst c; exact hit ⟨y,eq⟩
      · have := mono n i y (by omega)
        rw [eq] at this
        have := (is n (by omega)).mp this
        omega
    have order : core.slice.Slice.binary_search_by.ordered cmp (alloc.vec.Vec.deref es) () n n := by
      intro i x
      have x : i < es.val.length := by rw [deref] at x; exact x
      simp only [deref]
      rw [step i x]
      have := is i x
      by_cases c : i < n
      · rw [Nat.compare_eq_lt.mpr (this.mpr c),ite_eq_left c]
      · rw [ite_eq_right c,ite_eq_right c]
        refine congrArg (fun o => ok (o,())) (Nat.compare_eq_gt.mpr ?_)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt (mt this.mp c)) with lt | e
        · exact lt
        · exact absurd ⟨_,List.getElem_mem x,(rank_inj e).symm⟩ none_
    have run := core.slice.Slice.binary_search_by.eq cmp (alloc.vec.Vec.deref es) () _ _ (Nat.le_refl n) (by rw [deref]; omega) order
    refine ⟨_,run,?_⟩
    rw [decide_eq_true none_]
    simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_irrefl,ite_false,core.result.Result.is_err]

/-- `add_wrapping` adds to the little-endian word at the field, if the file has one. -/
private theorem added (file : Slice Std.U8) (k : Std.Usize) (value : Std.U32) :
    ∃ b out, bald_pe_fast_reloc.add_wrapping file k value = ok (b,out) ∧
      if k.val + 4 ≤ file.val.length then b = true ∧ ∃ v : Std.U32, v.val = (word file.val k.val + value.val) % 2^32 ∧ out.val = LeFields.set file.val k.val v
      else b = false ∧ out = file := by
  have spec := Std.Usize.checked_add_bv_spec k 4#usize
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have cap : file.val.length ≤ Std.Usize.max := file.property
  unfold bald_pe_fast_reloc.add_wrapping
  by_cases room : k.val + 4 ≤ file.val.length
  · cases h : Std.Usize.checked_add k 4#usize with
    | none => rw [h] at spec; dsimp only at spec; omega
    | some e =>
      rw [h] at spec
      have is : e.val = k.val + 4 := spec.2.1
      have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e} =
          ok (some (.from (file.val.slice k.val e.val) (by scalar_tac))) := by
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
        rw [ite_eq_left ⟨by scalar_tac,by simp only [Slice.length]; scalar_tac⟩]
      have len : (file.val.slice k.val e.val).length = 4 := by simp [List.slice,is]; omega
      have arr : core.convert.TryInto.Blanket.try_into
          (Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError 4#usize core.marker.CopyU8)
          (Slice.from (file.val.slice k.val e.val) (by scalar_tac)) = ok (.Ok (.from (file.val.slice k.val e.val) (by rw [len]; rfl))) := by
        simp only [core.convert.TryInto.Blanket.try_into]
        simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,len]
      let old := core.num.U32.from_le_bytes (.from (file.val.slice k.val e.val) (by rw [len]; rfl))
      have oldv : old.val = word file.val k.val := by
        change (core.num.U32.from_le_bytes _).val = _
        rw [Stub.word32]
        simp [word,List.slice,is]
      obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.put file k (core.num.U32.wrapping_add old value) room
      have sum : (core.num.U32.wrapping_add old value).val = (word file.val k.val + value.val) % 2^32 := by
        rw [core.num.U32.wrapping_add_val_eq,oldv]; simp [UScalar.size_def]
      refine ⟨true,r,?_,by rw [ite_eq_left room]; exact ⟨rfl,core.num.U32.wrapping_add old value,sum,are⟩⟩
      · simp only [bald_binary_read.endian.Endian.read,lift,bind_ok,bind_tc_ok,h,core.option.Try.branch,get,arr,core.result.Result.ok,
          U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
          U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
        change (do
          let file1 ← bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
            U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
            file k (core.num.U32.wrapping_add old value)
          ok (true,file1)) = _
        simp only [bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
          bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
          U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
          Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
        have data : (Slice.from (core.num.U32.to_le_bytes (core.num.U32.wrapping_add old value)).val (by scalar_tac)) = LeFields.bytes (core.num.U32.wrapping_add old value) := by
          apply Slice.ext; simp [LeFields.bytes,Array.to_slice]
        rw [data,copy]
        simp only [bind_ok,bind_tc_ok,put]
  · refine ⟨false,file,?_,by rw [ite_eq_right room]; exact ⟨rfl,rfl⟩⟩
    cases h : Std.Usize.checked_add k 4#usize with
    | none =>
      simp only [bald_binary_read.endian.Endian.read,lift,bind_ok,bind_tc_ok,h,core.option.Try.branch,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.option.FromResidual.from_residual]
    | some e =>
      rw [h] at spec
      have is : e.val = k.val + 4 := spec.2.1
      have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := e} = ok none := by
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
        rw [ite_eq_right (by simp only [Slice.length]; scalar_tac)]
      simp only [bald_binary_read.endian.Endian.read,lift,bind_ok,bind_tc_ok,h,core.option.Try.branch,get,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.option.FromResidual.from_residual]

/-- The runtime can only fix a field that its table lists: one of an ordinary 32-bit address, on x64 or ARM64. -/
def Listed (t : Table) (input : bald_pe_reloc_field.RelocInput) (site : Site) : Prop :=
  input.target_absolute = false ∧ (input.machine.val = 0x8664 ∧ input.rtype.val = 2 ∨ input.machine.val = 0xaa64 ∧ input.rtype.val = 1) ∧
    ∃ e ∈ t.entries.val, e.input = site

/-- A listed field gets the sum of its old value, the image base and the target's address, modulo 4 GiB, and a base relocation of type
`HIGHLOW`. It is refused if the file has no such field. Nothing changes for any other relocation, which the caller then checks for
overflow. `reserve` lists the sites in the order of the input. -/
theorem narrow_exact (t : Table) (up : (t.entries.val.map fun e => rank e.input).Pairwise (· < ·)) (file : Slice Std.U8)
    (input : bald_pe_reloc_field.RelocInput) (site : Site) (relocations : alloc.vec.Vec (Std.U64 × Std.U16))
    (room : relocations.val.length < Std.Usize.max) :
    ∃ r file' relocations', Table.apply_narrow_address t file input site relocations = ok (r,file',relocations') ∧
      (¬ Listed t input site → r = .Ok false ∧ file' = file ∧ relocations' = relocations) ∧
      (Listed t input site → ¬ input.field.val + 4 ≤ file.val.length → r = .Err () ∧ file' = file ∧ relocations' = relocations) ∧
      (Listed t input site → input.field.val + 4 ≤ file.val.length → r = .Ok true ∧
        (∃ v : Std.U32, v.val = (word file.val input.field.val + input.target_rva.val + input.image_base.val) % 2^32 ∧
          file'.val = LeFields.set file.val input.field.val v) ∧
        relocations'.val = relocations.val ++ [(input.site_rva,3#u16)]) := by
  by_cases absolute : input.target_absolute = true
  · refine ⟨.Ok false,file,relocations,by simp only [Table.apply_narrow_address,absolute,ite_true],fun _ => ⟨rfl,rfl,rfl⟩,?_,?_⟩ <;>
      exact fun l => absurd (absolute.symm.trans l.1) (by decide)
  have absolute : input.target_absolute = false := by simpa using absolute
  let kind : Prop := input.machine.val = 0x8664 ∧ input.rtype.val = 2 ∨ input.machine.val = 0xaa64 ∧ input.rtype.val = 1
  by_cases k : kind
  swap
  · refine ⟨.Ok false,file,relocations,?_,fun _ => ⟨rfl,rfl,rfl⟩,fun l => absurd l.2.1 k,fun l => absurd l.2.1 k⟩
    simp only [Table.apply_narrow_address,absolute,Bool.false_eq_true,ite_false]
    split <;> rename_i m
    · split <;> rename_i q
      · exact absurd (.inl ⟨by rw [m]; rfl,by rw [q]; rfl⟩) k
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · split <;> rename_i q
      · exact absurd (.inr ⟨by rw [m]; rfl,by rw [q]; rfl⟩) k
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  obtain ⟨found_,search,err⟩ := found t.entries up site
  obtain ⟨b,out,add,is⟩ := added file input.field (core.num.U32.wrapping_add (UScalar.cast .U32 input.target_rva) (UScalar.cast .U32 input.image_base))
  have body : Table.apply_narrow_address t file input site relocations = (do
      if decide (¬ ∃ e ∈ t.entries.val, e.input = site) then ok (.Ok false,file,relocations)
      else do
        let (b,file1) ← bald_pe_fast_reloc.add_wrapping file input.field
          (core.num.U32.wrapping_add (UScalar.cast .U32 input.target_rva) (UScalar.cast .U32 input.image_base))
        if !b then do
          let _ ← (ok () : Result Unit)
          ok (.Err (),file1,relocations)
        else do
          let relocations1 ← alloc.vec.Vec.push relocations (input.site_rva,3#u16)
          ok (.Ok true,file1,relocations1)) := by
    simp only [Table.apply_narrow_address,absolute,Bool.false_eq_true,ite_false,search,err,lift,bind_ok,bind_tc_ok]
    split <;> rename_i m
    · split <;> rename_i q
      · simp only [bind_ok,bind_tc_ok,ite_true,search,err,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,
          Bool.Insts.Anyhow__privateNotBool.not,core.fmt.Arguments.from_str,anyhow.__private.format_err,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW]
        by_cases h : ∃ e ∈ t.entries.val, e.input = site
        · simp only [h,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,add]
          cases b <;> simp only [bind_ok,bind_tc_ok,uncurry,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
          exact Straight.pass rfl _
        · simp only [h,not_false_eq_true,decide_true,ite_true]
      · exact absurd k (by rintro (⟨_,x⟩ | ⟨x,_⟩); exact q (UScalar.eq_of_val_eq x); rw [m] at x; exact absurd x (by decide))
    · split <;> rename_i q
      · simp only [bind_ok,bind_tc_ok,ite_true,search,err,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,
          Bool.Insts.Anyhow__privateNotBool.not,core.fmt.Arguments.from_str,anyhow.__private.format_err,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW]
        by_cases h : ∃ e ∈ t.entries.val, e.input = site
        · simp only [h,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,add]
          cases b <;> simp only [bind_ok,bind_tc_ok,uncurry,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
          exact Straight.pass rfl _
        · simp only [h,not_false_eq_true,decide_true,ite_true]
      · exact absurd k (by rintro (⟨x,_⟩ | ⟨_,x⟩); rw [m] at x; exact absurd x (by decide); exact q (UScalar.eq_of_val_eq x))
    · rename_i m'
      exact absurd k (by rintro (⟨x,_⟩ | ⟨x,_⟩); exact m' (UScalar.eq_of_val_eq x); exact m (UScalar.eq_of_val_eq x))
  rw [body]
  by_cases h : ∃ e ∈ t.entries.val, e.input = site
  swap
  · refine ⟨.Ok false,file,relocations,by simp only [h,not_false_eq_true,decide_true,ite_true],fun _ => ⟨rfl,rfl,rfl⟩,fun l => absurd l.2.2 h,fun l => absurd l.2.2 h⟩
  have listed : Listed t input site := ⟨absolute,k,h⟩
  simp only [h,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
  by_cases fits : input.field.val + 4 ≤ file.val.length
  · rw [ite_eq_left fits] at is
    obtain ⟨rfl,v,vv,set⟩ := is
    obtain ⟨rs,push,rv⟩ := Straight.result (alloc.vec.Vec.push_spec relocations (input.site_rva,3#u16) room)
    refine ⟨.Ok true,out,rs,?_,fun l => absurd listed l,fun _ l => absurd fits l,fun _ _ => ⟨rfl,⟨v,?_,set⟩,rv⟩⟩
    · simp only [add,push,bind_ok,bind_tc_ok,uncurry,Bool.not_true,Bool.false_eq_true,ite_false]
    · rw [vv,core.num.U32.wrapping_add_val_eq]
      simp only [UScalar.cast_val_eq,UScalar.size_def]
      simp
      omega
  · rw [ite_eq_right fits] at is
    obtain ⟨rfl,rfl⟩ := is
    refine ⟨.Err (),out,relocations,?_,fun l => absurd listed l,fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ l => absurd l fits⟩
    simp only [add,bind_ok,bind_tc_ok,uncurry,Bool.not_false,ite_true]

#print axioms narrow_exact

end PseudoField
