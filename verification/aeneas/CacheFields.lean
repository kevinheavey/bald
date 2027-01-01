import InputCacheWriter
import CacheImage

/-! Fields and regions of a cache file as the shipped code reads them, in the terms of `CacheImage`. -/
open Aeneas Aeneas.Std Result
namespace CacheFields
open CacheImage bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false

theorem below : ∀ l : List Std.U8, Stub.unsigned l < 256 ^ l.length
  | [] => by simp [Stub.unsigned]
  | b :: l => by
    have h : b.val < 256 := b.bv.isLt
    have := below l
    simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]; omega

theorem num_lt (d : Bytes) (a n : Nat) : num d a n < 256 ^ n :=
  (below _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [part,Stub.field]))

/-- The number in the four or eight bytes at `k`. -/
def w32 (d : Slice Std.U8) (k : Nat) : Std.U32 := ⟨BitVec.ofNat 32 (num d.val k 4)⟩
def w64 (d : Slice Std.U8) (k : Nat) : Std.U64 := ⟨BitVec.ofNat 64 (num d.val k 8)⟩

theorem w32_val (d : Slice Std.U8) (k : Nat) : (w32 d k).val = num d.val k 4 := Nat.mod_eq_of_lt (num_lt _ _ 4)
theorem w64_val (d : Slice Std.U8) (k : Nat) : (w64 d k).val = num d.val k 8 := Nat.mod_eq_of_lt (num_lt _ _ 8)

theorem get_exact (s : Slice Std.U8) (a b : Std.Usize) :
    ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := a, «end» := b} = ok o ∧
      if a.val ≤ b.val ∧ b.val ≤ s.val.length then ∃ r, o = some r ∧ r.val = part s.val a.val (b.val - a.val) else o = none := by
  by_cases inside : a.val ≤ b.val ∧ b.val ≤ s.val.length
  · have i : a ≤ b ∧ b ≤ s.length := inside
    refine ⟨some (.from (s.val.slice a.val b.val) (by scalar_tac)),?_,?_⟩
    · simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,i,and_self,ite_true]
    · rw [ite_eq_left inside]; exact ⟨_,rfl,by simp [List.slice,part,Stub.field]⟩
  · have i : ¬ (a ≤ b ∧ b ≤ s.length) := inside
    exact ⟨none,by simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,i,ite_false],by rw [ite_eq_right inside]⟩

/-- A region is there exactly if it ends inside the file. -/
theorem region_exact (s : Slice Std.U8) (a n : Std.Usize) :
    ∃ o, region_path s a n = ok o ∧ if a.val + n.val ≤ s.val.length then ∃ r, o = some r ∧ r.val = part s.val a.val n.val else o = none := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  have sum := Std.Usize.checked_add_bv_spec a n
  cases e : Std.Usize.checked_add a n with
  | none =>
    rw [e] at sum
    refine ⟨none,by simp only [region_path,lift,e,core.option.Try.branch,bind_ok,bind_tc_ok,core.option.FromResidual.from_residual],?_⟩
    rw [ite_eq_right (by have : Std.Usize.max < a.val + n.val := sum; omega)]
  | some m =>
    rw [e] at sum
    have is : m.val = a.val + n.val := sum.2.1
    obtain ⟨o,run,spec⟩ := get_exact s a m
    refine ⟨o,by simp only [region_path,lift,e,core.option.Try.branch,bind_ok,bind_tc_ok,run],?_⟩
    rw [is] at spec
    simpa using spec

theorem aligned_exact (s : Slice Std.U8) (a n k : Std.Usize) :
    ∃ o, aligned s a n k = ok o ∧
      if a.val + n.val ≤ s.val.length ∧ k.val ∣ a.val then ∃ r, o = some r ∧ r.val = part s.val a.val n.val else o = none := by
  have test : core.num.Usize.is_multiple_of a k = ok (decide (k.val ∣ a.val)) := by
    simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,Nat.dvd_iff_mod_eq_zero]; rfl
  by_cases fits : k.val ∣ a.val
  · obtain ⟨o,run,spec⟩ := region_exact s a n
    refine ⟨o,by simp only [aligned,test,fits,decide_true,bind_ok,bind_tc_ok,ite_true,run],by simpa [fits] using spec⟩
  · exact ⟨none,by simp [aligned,test,fits],by simp [fits]⟩

private theorem slice_exact (s : Slice Std.U8) (k n : Std.Usize) :
    ∃ o, bald_binary_read.slice s k n = ok o ∧ if k.val + n.val ≤ s.val.length then ∃ r, o = some r ∧ r.val = part s.val k.val n.val else o = none := by
  have spec := Std.Usize.checked_add_bv_spec k n
  have cap : s.val.length ≤ Std.Usize.max := s.property
  unfold bald_binary_read.slice bald_binary_read.range_end
  cases h : Std.Usize.checked_add k n with
  | none =>
    rw [h] at spec
    refine ⟨none,?_,by rw [ite_eq_right (by have : Std.Usize.max < k.val + n.val := spec; omega)]⟩
    simp only [lift,bind_ok,bind_tc_ok,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some e =>
    rw [h] at spec
    have is : e.val = k.val + n.val := spec.2.1
    by_cases room : k.val + n.val ≤ s.val.length
    · have keep : e.val ≤ s.val.length := by omega
      obtain ⟨p,cut,pv⟩ := Stub.middle s k e (by omega) keep
      refine ⟨some p,?_,by rw [ite_eq_left room]; exact ⟨_,rfl,by rw [pv,is,Nat.add_sub_cancel_left]; rfl⟩⟩
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,core.slice.index.Slice.index,cut]
    · refine ⟨none,?_,by rw [ite_eq_right room]⟩
      have drop : ¬ e.val ≤ s.val.length := by omega
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,drop,core.option.FromResidual.from_residual]

theorem read32 (s : Slice Std.U8) (k : Std.Usize) (room : k.val + 4 ≤ s.val.length) :
    bald_binary_read.read_u32_le s k = ok (some (w32 s k.val)) := by
  obtain ⟨o,run,spec⟩ := slice_exact s k 4#usize
  rw [ite_eq_left (by simpa using room)] at spec
  obtain ⟨r,rfl,rv⟩ := spec
  obtain ⟨a,copy,same⟩ := Stub.array (n := 4#usize) r (by rw [rv]; exact part_length _ _ _ room)
  have v : core.num.U32.from_le_bytes a = w32 s k.val := UScalar.eq_of_val_eq (by rw [Stub.word32,w32_val,same,rv]; rfl)
  simp only [bald_binary_read.read_u32_le,run,core.option.Try.branch,bind_ok,bind_tc_ok,copy,core.result.Result.ok,lift,v]

theorem read64 (s : Slice Std.U8) (k : Std.Usize) (room : k.val + 8 ≤ s.val.length) :
    bald_binary_read.read_u64_le s k = ok (some (w64 s k.val)) := by
  obtain ⟨o,run,spec⟩ := slice_exact s k 8#usize
  rw [ite_eq_left (by simpa using room)] at spec
  obtain ⟨r,rfl,rv⟩ := spec
  obtain ⟨a,copy,same⟩ := Stub.array (n := 8#usize) r (by rw [rv]; exact part_length _ _ _ room)
  have v : core.num.U64.from_le_bytes a = w64 s k.val := UScalar.eq_of_val_eq (by rw [Stub.word64,w64_val,same,rv]; rfl)
  simp only [bald_binary_read.read_u64_le,run,core.option.Try.branch,bind_ok,bind_tc_ok,copy,core.result.Result.ok,lift,v]

/-- A place in the file as a machine word. -/
def size (v : Std.U64) : Std.Usize := UScalar.cast .Usize v

theorem size_val {v : Std.U64} (fits : v.val ≤ Std.Usize.max) : (size v).val = v.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem narrow {v : Std.U64} (fits : v.val ≤ Std.Usize.max) :
    core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok (.Ok (size v)) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from,core.num.tryFromUScalar]
  rw [ite_eq_left (show v.val ≤ UScalar.max .Usize by scalar_tac)]; rfl

theorem wide {v : Std.U64} (big : ¬ v.val ≤ Std.Usize.max) :
    core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok (.Err ()) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from,core.num.tryFromUScalar]
  rw [ite_eq_right (show ¬ v.val ≤ UScalar.max .Usize by scalar_tac)]

theorem count_val (v : Std.U32) : (UScalar.cast .Usize v).val = v.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem long_val (v : Std.U32) : (core.convert.num.FromU64U32.from v).val = v.val :=
  core.convert.num.FromU64U32.from_val_eq v

/-! `?` on a value that is known. -/
theorem some_try {T : Type} (v : T) : core.option.Try.branch (some v) = ok (.Continue v) := rfl
theorem none_try {T : Type} : core.option.Try.branch (none : Option T) = ok (.Break none) := rfl
theorem none_out {T : Type} : core.option.FromResidual.from_residual T none = ok none := rfl
theorem ok_option {T E : Type} (v : T) : core.result.Result.ok (.Ok v : core.result.Result T E) = ok (some v) := rfl
theorem err_option {T E : Type} (e : E) : core.result.Result.ok (.Err e : core.result.Result T E) = ok none := rfl

/-- `usize::try_from(..).ok()?` as one test. -/
theorem narrow_try {β : Type} (v : Std.U64) (f : core.ops.control_flow.ControlFlow (Option Never) Std.Usize → Result β) :
    (do let r ← core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v
        let o ← core.result.Result.ok r
        let c ← core.option.Try.branch o
        f c) = if v.val ≤ Std.Usize.max then f (.Continue (size v)) else f (.Break none) := by
  split_ifs with h
  · simp only [narrow h,bind_ok,bind_tc_ok,ok_option,some_try]
  · simp only [wide h,bind_ok,bind_tc_ok,err_option,none_try]

theorem lift_step {α β : Type} (x : α) (f : α → Result β) : (do let y ← lift x; f y) = f x := by simp only [lift,bind_ok,bind_tc_ok]
/-- A step whose value is known. -/
theorem known {α β : Type} {r : Result α} {x : α} (run : r = ok x) (f : α → Result β) : (do let y ← r; f y) = f x := by simp only [run,bind_ok,bind_tc_ok]
theorem some_step {α β : Type} (x : α) (f : core.ops.control_flow.ControlFlow (Option Never) α → Result β) :
    (do let c ← core.option.Try.branch (some x); f c) = f (.Continue x) := by simp only [some_try,bind_ok,bind_tc_ok]
theorem none_step {α β : Type} (f : core.ops.control_flow.ControlFlow (Option Never) α → Result β) :
    (do let c ← core.option.Try.branch none; f c) = f (.Break none) := by simp only [none_try,bind_ok,bind_tc_ok]

theorem ok_step {α β E : Type} (x : α) (f : Option α → Result β) : (do let o ← core.result.Result.ok (.Ok x : core.result.Result α E); f o) = f (some x) := by
  simp only [ok_option,bind_ok,bind_tc_ok]
/-- `ok_or(..)?` on a value that is known. -/
theorem allowed_step {α β E : Type} (x : α) (e : E) (f : core.result.Result α E → Result β) :
    (do let r ← core.option.Option.ok_or (some x) e; f r) = f (.Ok x) := by simp only [core.option.Option.ok_or,bind_ok,bind_tc_ok]
theorem passed_step {α β E : Type} (x : α) (f : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β) :
    (do let c ← core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α E); f c) = f (.Continue x) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]

/-- `read(..)?` in a region whose length is known. -/
theorem step32 {β : Type} {s : Slice Std.U8} {n : Nat} (len : s.val.length = n) (k : Std.Usize) (room : k.val + 4 ≤ n)
    (f : core.ops.control_flow.ControlFlow (Option Never) Std.U32 → Result β) :
    (do let o ← bald_binary_read.read_u32_le s k; let c ← core.option.Try.branch o; f c) = f (.Continue (w32 s k.val)) := by
  simp only [read32 s k (by omega),bind_ok,bind_tc_ok,some_try]
theorem step64 {β : Type} {s : Slice Std.U8} {n : Nat} (len : s.val.length = n) (k : Std.Usize) (room : k.val + 8 ≤ n)
    (f : core.ops.control_flow.ControlFlow (Option Never) Std.U64 → Result β) :
    (do let o ← bald_binary_read.read_u64_le s k; let c ← core.option.Try.branch o; f c) = f (.Continue (w64 s k.val)) := by
  simp only [read64 s k (by omega),bind_ok,bind_tc_ok,some_try]

theorem long32 {β : Type} {s : Slice Std.U8} {n : Nat} (len : n ≤ s.val.length) (k : Std.Usize) (room : k.val + 4 ≤ n)
    (f : core.ops.control_flow.ControlFlow (Option Never) Std.U32 → Result β) :
    (do let o ← bald_binary_read.read_u32_le s k; let c ← core.option.Try.branch o; f c) = f (.Continue (w32 s k.val)) := by
  simp only [read32 s k (by omega),bind_ok,bind_tc_ok,some_try]
theorem long64 {β : Type} {s : Slice Std.U8} {n : Nat} (len : n ≤ s.val.length) (k : Std.Usize) (room : k.val + 8 ≤ n)
    (f : core.ops.control_flow.ControlFlow (Option Never) Std.U64 → Result β) :
    (do let o ← bald_binary_read.read_u64_le s k; let c ← core.option.Try.branch o; f c) = f (.Continue (w64 s k.val)) := by
  simp only [read64 s k (by omega),bind_ok,bind_tc_ok,some_try]

/-- Follow code with `?` along values that are known, from the front. Other known steps are given as `↓known run`,
and constants have to be unfolded before. -/
macro "follow" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" at_:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (disch := decide) only [$fs,*, ↓lift_step,↓ok_step,↓some_step,↓none_step,↓allowed_step,↓passed_step,↓narrow_try,↓bind_ok,↓bind_tc_ok,none_out,uncurry,UScalar.ofNatCore_val_eq] $[$at_]?)

theorem entries_offset : ENTRIES_OFFSET = ok 8456#usize := by
  obtain ⟨a,add,_,av⟩ := Straight.plusSize bald_input_name.NH_CHUNK_WORDS 2#usize (by simp only [global_simps]; scalar_tac)
  obtain rfl : a = 1026#usize := UScalar.eq_of_val_eq (by rw [av]; simp only [global_simps]; rfl)
  obtain ⟨b,mul,_,bv⟩ := Straight.timesSize 1026#usize 8#usize (by scalar_tac)
  obtain rfl : b = 8208#usize := UScalar.eq_of_val_eq (by rw [bv]; rfl)
  obtain ⟨c,sum,_,cv⟩ := Straight.plusSize HEADER_LEN 8208#usize (by simp only [global_simps]; scalar_tac)
  obtain rfl : c = 8456#usize := UScalar.eq_of_val_eq (by rw [cv]; simp only [global_simps]; rfl)
  simp only [ENTRIES_OFFSET,KEYS_LEN,bald_input_name.NH_KEY_WORDS,add,mul,sum,bind_ok,bind_tc_ok]

end CacheFields
