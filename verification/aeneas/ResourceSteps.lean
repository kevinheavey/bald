import PeResourceValues
import LeFields
import ResourceStore

/-! What each step of the writer of resource directories does to the file, if it succeeds. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore
namespace ResourceSteps
set_option linter.unusedSimpArgs false

theorem got {α β} {r : Result α} {f : α → Result β} {y : β} (h : (do let x ← r; f x) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  change Aeneas.Std.bind r f = ok y at h
  cases r with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | vis => simp at h
  | div => simp at h

def le16 (v : Std.U16) : List Std.U8 := (core.num.U16.to_le_bytes v).val
def le32 (v : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes v).val
@[simp] theorem le16_length (v : Std.U16) : (le16 v).length = 2 := by simp [le16]
@[simp] theorem le32_length (v : Std.U32) : (le32 v).length = 4 := by simp [le32]

private theorem array16 (v : Std.U16) : (Slice.from (core.num.U16.to_le_bytes v).val (by scalar_tac)) = Array.to_slice (core.num.U16.to_le_bytes v) := by
  apply Slice.ext; simp [Array.to_slice]
private theorem array32 (v : Std.U32) : (Slice.from (core.num.U32.to_le_bytes v).val (by scalar_tac)) = Array.to_slice (core.num.U32.to_le_bytes v) := by
  apply Slice.ext; simp [Array.to_slice]

private theorem as_store (l x : List Std.U8) (k : Nat) (room : k+x.length ≤ l.length) : l.setSlice! k x = PeStore.store l k x := by
  have fits : min x.length (l.length-k) = x.length := by omega
  simp only [List.setSlice!,fits,List.take_length,PeStore.store]

theorem put16_run (out : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val+2 ≤ out.val.length) :
    ∃ r, tree.put16 out k v = ok r ∧ r.val = PeStore.store out.val k.val (le16 v) := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.store out (Array.to_slice (core.num.U16.to_le_bytes v)) k 2#usize (by simp [Array.to_slice]) room
  refine ⟨r,?_,?_⟩
  · simp only [tree.put16,bald_binary_read.endian.ByteOrder.put_at.default,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
    rw [array16,copy]
    simp only [bind_ok,bind_tc_ok,put]
  · rw [are,as_store _ _ _ (by simpa [Array.to_slice] using room)]; simp [Array.to_slice,le16]

theorem put32_run (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val+4 ≤ out.val.length) :
    ∃ r, tree.put32 out k v = ok r ∧ r.val = PeStore.store out.val k.val (le32 v) := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.store out (Array.to_slice (core.num.U32.to_le_bytes v)) k 4#usize (by simp [Array.to_slice]) room
  refine ⟨r,?_,?_⟩
  · simp only [tree.put32,bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
    rw [array32,copy]
    simp only [bind_ok,bind_tc_ok,put]
  · rw [are,as_store _ _ _ (by simpa [Array.to_slice] using room)]; simp [Array.to_slice,le32]

/-- A number goes into a field that waits for it. -/
theorem put32_step {s : State} {out r : Slice Std.U8} {k : Std.Usize} {v : Std.U32} {t : Tag} (is : s.out = out.val) (w : Waits s k.val 4 t)
    (h : tree.put32 out k v = ok r) : r.val = (s.put k.val (le32 v) none).out := by
  obtain ⟨r',run,are⟩ := put32_run out k v (by rw [← is]; exact w.room)
  rw [run] at h
  simp at h
  rw [← h,are,← is]; rfl

theorem holds32 {s : State} {k : Nat} {v : Std.U32} (h : Has s k (le32 v)) : Holds s k 4 v.val := ⟨_,h,by simp,LeFields.value32 v⟩
theorem holds16 {s : State} {k : Nat} {v : Std.U16} (h : Has s k (le16 v)) : Holds s k 2 v.val := ⟨_,h,by simp,LeFields.value16 v⟩

/-! ## Numbers that fit -/

theorem small16 {x : Std.Usize} {o : Option Std.U16} {r : core.result.Result Std.U16 core.num.error.TryFromIntError}
    (h : U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok r) (e : core.result.Result.ok r = ok o) {v : Std.U16} (is : o = some v) : v.val = x.val := by
  subst is
  cases r with
  | Err => simp [core.result.Result.ok] at e
  | Ok y =>
    simp [core.result.Result.ok] at e
    subst e
    unfold U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar at h
    split at h <;> rename_i b
    · simp at h
      rw [← h]
      have b : x.val ≤ Std.U16.max := by simpa [UScalar.max] using b
      simp [UScalar.cast_val_eq]
      scalar_tac
    · simp at h

theorem small32 {x : Std.Usize} {o : Option Std.U32} {r : core.result.Result Std.U32 core.num.error.TryFromIntError}
    (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok r) (e : core.result.Result.ok r = ok o) {v : Std.U32} (is : o = some v) : v.val = x.val := by
  subst is
  cases r with
  | Err => simp [core.result.Result.ok] at e
  | Ok y =>
    simp [core.result.Result.ok] at e
    subst e
    obtain ⟨t,run,small,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
    rw [run] at h
    simp at h
    subst h
    by_cases b : x.val ≤ Std.U32.max
    · obtain ⟨z,is,zv⟩ := small b
      simp at is; rw [is]; exact zv
    · have := wide (by omega)
      simp at this

/-- To change the error keeps the value. -/
theorem kept {α ε ζ O : Type} {f : core.ops.function.FnOnce O ε ζ} {c : O} {r : core.result.Result α ε} {v : α} (h : core.result.Result.map_err f r c = ok (.Ok v)) :
    core.result.Result.ok r = ok (some v) := by
  cases r with
  | Ok x => simpa [core.result.Result.map_err,core.result.Result.ok] using h
  | Err e =>
    simp only [core.result.Result.map_err] at h
    obtain ⟨_,_,h⟩ := got h
    simp at h

theorem offset_run {x : Std.Usize} {v : Std.U32} (h : tree.offset x = ok (some v)) : v.val = x.val ∧ x.val < 2^31 := by
  unfold tree.offset at h
  obtain ⟨r,hr,h⟩ := got h
  obtain ⟨o,ho,h⟩ := got h
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some y =>
    have same := small32 hr ho rfl
    simp only [core.option.Try.branch,bind_ok] at h
    split at h
    · simp at h
    · rename_i lt
      simp at h
      subst h
      exact ⟨same,by rw [← same]; scalar_tac⟩

theorem marked {v : Std.U32} (h : v.val < 2^31) : (v ||| 2147483648#u32).val = v.val+2^31 := by
  have : (v ||| 2147483648#u32).val = v.val ||| 2^31 := by simp [UScalar.val_or]
  have sum := Nat.two_pow_add_eq_or_of_lt (i := 31) h 1
  rw [Nat.mul_one] at sum
  rw [this,Nat.or_comm,← sum]
  omega

/-! ## Directories -/

theorem resize_run {out out' : alloc.vec.Vec Std.U8} {n : Std.Usize} (ge : out.val.length ≤ n.val)
    (h : alloc.vec.Vec.resize core.clone.CloneU8 out n 0#u8 = ok out') : out'.val = out.val ++ List.replicate (n.val-out.val.length) 0#u8 := by
  obtain ⟨w,run,are⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 out n 0#u8 rfl)
  rw [run] at h
  simp at h
  rw [← h,are]
  simp only [List.resize]
  rw [ite_eq_left (show n.val ≥ 0 from Nat.zero_le _),List.take_of_length_le ge]

private theorem store_append (a x y : List Std.U8) (k : Nat) (room : k+y.length ≤ x.length) :
    PeStore.store (a ++ x) (a.length+k) y = a ++ PeStore.store x k y := by
  apply List.ext_getElem?
  intro i
  rw [PeStore.store_get (by simp; omega)]
  by_cases lt : i < a.length
  · rw [ite_eq_right (by omega),List.getElem?_append_left lt,List.getElem?_append_left lt]
  · rw [List.getElem?_append_right (l₁ := a) (by omega),List.getElem?_append_right (l₁ := a) (by omega),PeStore.store_get room]
    by_cases i2 : k ≤ i-a.length ∧ i-a.length < k+y.length
    · rw [ite_eq_left i2,ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right i2,ite_eq_right (by omega)]

/-- A new directory has its two counts, and its entries wait. -/
theorem directory_step {s : State} {out out' : alloc.vec.Vec Std.U8} {count named k : Std.Usize} (tags : Nat → Tag) (is : s.out = out.val) (le : named.val ≤ count.val)
    (h : tree.directory out count named = ok (some k,out')) :
    ∃ s', s'.out = out'.val ∧ Grows (fun _ => False) s s' ∧ k.val = s.out.length ∧ count.val < 65536 ∧ Holds s' (k.val+12) 2 named.val ∧ Holds s' (k.val+14) 2 (count.val-named.val) ∧
      ∀ i < count.val, Waits s' (k.val+16+8*i) 8 (tags i) := by
  unfold tree.directory at h
  obtain ⟨r1,h1,h⟩ := got h
  obtain ⟨o1,e1,h⟩ := got h
  cases o1 with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some c =>
  have cv := small16 h1 e1 rfl
  simp only [core.option.Try.branch,bind_ok] at h
  obtain ⟨r2,h2,h⟩ := got h
  obtain ⟨o2,e2,h⟩ := got h
  cases o2 with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some n =>
  have nv := small16 h2 e2 rfl
  have top : c.val < 65536 := by scalar_tac
  have wide : (core.convert.num.FromUsizeU16.from c).val = c.val := by
    unfold core.convert.num.FromUsizeU16.from
    exact U16.cast_Usize_val_eq c
  obtain ⟨m,mul,wmul,mv⟩ := Straight.timesSize (core.convert.num.FromUsizeU16.from c) 8#usize (by rw [wide]; simp; scalar_tac)
  rw [wide] at mv
  simp only [UScalar.ofNatCore_val_eq] at mv
  obtain ⟨a,add,wadd,av⟩ := Straight.plusSize 16#usize m (by simp; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at av
  simp only [core.option.Try.branch,lift,bind_ok,bind_tc_ok,mul,wmul,add,wadd] at h
  cases sum : Std.Usize.checked_add (alloc.vec.Vec.len out) a with
  | none => simp [sum,core.option.FromResidual.from_residual] at h
  | some z =>
  have spec := Std.Usize.checked_add_bv_spec (alloc.vec.Vec.len out) a
  rw [sum] at spec
  obtain ⟨zmax,zv,_⟩ := spec
  have lenv : (alloc.vec.Vec.len out).val = out.val.length := by simp [alloc.vec.Vec.len]
  rw [lenv] at zv
  have ztop : z.val ≤ Std.Usize.max := by scalar_tac
  simp only [sum,core.option.Try.branch,bind_ok] at h
  obtain ⟨w1,hw1,h⟩ := got h
  have w1v := resize_run (by omega) hw1
  rw [show z.val - out.val.length = 16+8*c.val by omega] at w1v
  obtain ⟨p12,a12,wa12,v12⟩ := Straight.plusSize (alloc.vec.Vec.len out) 12#usize (by rw [lenv]; simp; omega)
  obtain ⟨p14,a14,wa14,v14⟩ := Straight.plusSize (alloc.vec.Vec.len out) 14#usize (by rw [lenv]; simp; omega)
  rw [lenv] at v12 v14
  simp only [UScalar.ofNatCore_val_eq] at v12 v14
  obtain ⟨d,sub,wsub,dv⟩ := Straight.minus16 c n (by omega)
  have l1 : w1.val.length = out.val.length+(16+8*c.val) := by rw [w1v]; simp
  obtain ⟨r12,run12,are12⟩ := put16_run (alloc.vec.Vec.deref w1) p12 n (by simp [alloc.vec.Vec.deref]; omega)
  have d1 : (alloc.vec.Vec.deref w1).val = w1.val := by simp [alloc.vec.Vec.deref]
  rw [d1] at are12
  have l12 : r12.val.length = w1.val.length := by rw [are12,PeStore.store_length (by simp; omega)]
  obtain ⟨r14,run14,are14⟩ := put16_run r12 p14 d (by omega)
  simp only [a12,wa12,a14,wa14,sub,wsub,alloc.vec.Vec.deref_mut,uncurry,uncurry_apply_pair,bind_ok,bind_tc_ok,lift] at h
  have sliced : w1.slice = alloc.vec.Vec.deref w1 := Slice.ext _ _ (by rw [d1]; rfl)
  rw [sliced,run12] at h
  simp only [bind_ok,run14] at h
  simp at h
  obtain ⟨hk,ho⟩ := h
  have kv : k.val = out.val.length := by rw [← hk]; simp
  let zeros : List Std.U8 := List.replicate (16+8*c.val) 0#u8
  let x := PeStore.store (PeStore.store zeros 12 (le16 n)) 14 (le16 d)
  have zl : zeros.length = 16+8*c.val := by simp [zeros]
  have xl0 : (PeStore.store zeros 12 (le16 n)).length = 16+8*c.val := by rw [PeStore.store_length (by simp; omega),zl]
  have xl : x.length = 16+8*c.val := by simp only [x]; rw [PeStore.store_length (by simp; omega),xl0]
  have full : out'.val = out.val ++ x := by
    rw [← ho]
    change r14.val = _
    rw [are14,are12,w1v,v12,v14,store_append _ _ _ _ (by simp; omega),store_append _ _ _ _ (by rw [xl0]; simp)]
  let own : Nat → Option Tag := fun b => if b < k.val+16 then none else some (tags ((b-(k.val+16))/8))
  refine ⟨s.add x own,by simp only [State.add]; rw [is,full],add_grows _ _ _,by rw [kv,is],by omega,?_,?_,?_⟩
  · rw [← nv,kv,← is]
    refine holds16 (add_has (by simp; omega) (fun i lt => ?_) fun b lo hi => ?_)
    · simp only [le16_length] at lt
      simp only [x]
      rw [PeStore.store_get (by rw [xl0]; simp),ite_eq_right (by omega),PeStore.store_get (by simp [zl]; omega),ite_eq_left (by simp; omega)]
      congr 1; omega
    · simp only [le16_length] at hi
      simp only [own]; rw [ite_eq_left (by rw [kv,← is]; omega)]
  · rw [show count.val-named.val = d.val by omega,kv,← is]
    refine holds16 (add_has (by simp; omega) (fun i lt => ?_) fun b lo hi => ?_)
    · simp only [le16_length] at lt
      simp only [x]
      rw [PeStore.store_get (by rw [xl0]; simp),ite_eq_left (by simp; omega)]
      congr 1; omega
    · simp only [le16_length] at hi
      simp only [own]; rw [ite_eq_left (by rw [kv,← is]; omega)]
  · intro i lt
    rw [show k.val+16+8*i = s.out.length+(16+8*i) by rw [kv,is]; omega]
    refine add_waits (by omega) fun b lo hi => ?_
    simp only [own]
    rw [ite_eq_right (by rw [kv,← is]; omega)]
    congr 2
    rw [kv,← is]; omega

/-! ## Entries -/

/-- The first word of an entry: a number is there for good, and a string waits. -/
def Named (s : State) (k : Nat) (t : Tag) : names.Name → Prop
  | .Id id => Holds s k 4 id.val
  | .String _ => Waits s k 4 t

/-- A field of an entry that leads to a directory. -/
theorem entry_step {s : State} {out out' : Slice Std.U8} {k child : Std.Usize} {n : names.Name} {t : Tag} (is : s.out = out.val) (w : Waits s k.val 8 t)
    (h : tree.entry out k n child = ok (.Ok (),out')) :
    ∃ s', s'.out = out'.val ∧ Grows (· = t) s s' ∧ child.val < 2^31 ∧ Holds s' (k.val+4) 4 (child.val+2^31) ∧ Named s' k.val t n := by
  have room := w.room
  have top : out.val.length ≤ Std.Usize.max := out.property
  rw [is] at room
  unfold tree.entry at h
  obtain ⟨id,hid,h⟩ := got h
  obtain ⟨o1,h1,h⟩ := got h
  obtain ⟨k4,a4,wa4,v4⟩ := Straight.plusSize k 4#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at v4
  simp only [a4,wa4,lift,bind_ok,bind_tc_ok] at h
  obtain ⟨o,ho,h⟩ := got h
  cases o with
  | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
  | some v =>
    obtain ⟨cv,small⟩ := offset_run ho
    simp only [core.option.Option.ok_or,lift,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at h
    obtain ⟨o2,h2,h⟩ := got h
    simp at h
    subst h
    have first : Waits s k.val (le32 id).length t := by rw [le32_length]; exact w.part (Nat.le_refl _) (by omega)
    have second : Waits s (k.val+4) 4 t := w.part (by omega) (by omega)
    have o1v := put32_step is (by simpa using first) h1
    cases n with
    | Id n =>
      simp at hid
      subst hid
      have w4 : Waits (s.put k.val (le32 n) none) k4.val 4 t := by rw [v4]; exact put_beside first second (.inr (by simp))
      have w4' : Waits (s.put k.val (le32 n) none) k4.val (le32 (v ||| 2147483648#u32)).length t := by simpa using w4
      have o2v := put32_step o1v.symm w4 h2
      refine ⟨_,o2v.symm,(put_grows first _).trans (put_grows w4' _) (fun _ h => h) (fun _ h => h),small,?_,?_⟩
      · rw [← v4,← cv,← marked (by omega)]; exact holds32 (put_has w4')
      · exact (holds32 (put_has first)).grow (put_grows w4' _)
    | String cs =>
      have o1v' : (s.put k.val (le32 id) (some t)).out = o1.val := o1v.symm
      have w4 : Waits (s.put k.val (le32 id) (some t)) k4.val 4 t := by rw [v4]; exact put_beside first second (.inr (by simp))
      have w4' : Waits (s.put k.val (le32 id) (some t)) k4.val (le32 (v ||| 2147483648#u32)).length t := by simpa using w4
      have o2v := put32_step o1v' w4 h2
      refine ⟨_,o2v.symm,(put_grows first _).trans (put_grows w4' _) (fun _ h => h) (fun _ h => h),small,?_,?_⟩
      · rw [← v4,← cv,← marked (by omega)]; exact holds32 (put_has w4')
      · refine put_beside w4' ?_ (.inl (by omega))
        have := put_waits (u := t) first
        simpa using this

#print axioms directory_step
#print axioms entry_step
end ResourceSteps
