import InputName
import StubBytes
import Straight

/-! The key of a symbol name. A name read from a string table has the bytes before its NUL, and the same key as those bytes
have on their own. The dependency prefilter compares the two. -/
open Aeneas Aeneas.Std Result
open bald_input_name
namespace NameLookup
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem high32 (x : Std.U64) : x >>> 32#i32 = ok ⟨x.bv >>> 32⟩ := Straight.shr x 32#i32 (by decide)
private theorem low32 (x : Std.U64) : x <<< 32#i32 = ok ⟨x.bv <<< 32⟩ := Straight.shl x 32#i32 (by decide)
private theorem high64 (x : Std.U128) : x >>> 64#i32 = ok ⟨x.bv >>> 64⟩ := Straight.shr x 64#i32 (by decide)

/-- The bytes before the first NUL. -/
def cString (l : List Std.U8) : List Std.U8 := l.takeWhile (fun b => !decide (b.val = 0))

private theorem taken (l : List Std.U8) : l.take (l.findIdx fun b => decide (b.val = 0)) = cString l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases z : a.val = 0
    · simp [cString,List.findIdx_cons,z]
    · simp only [cString,List.findIdx_cons,z,decide_false,Bool.cond_false,List.take_succ_cons,List.takeWhile_cons,Bool.not_false,ite_true]
      exact congrArg (a :: ·) ih

/-- The scan's result, whichever implementation runs. -/
private theorem scanned (s : Slice Std.U8) : ∃ n : Std.Usize, nul_len s = ok n ∧ n.val = s.val.findIdx fun b => decide (b.val = 0) := by
  refine ⟨_,rfl,?_⟩
  exact UScalar.ofNatCore_val_eq _

/-- The sample of no bytes. -/
private theorem blank : 0#u64 ^^^ core.num.U64.rotate_left 0#u64 42#u32 ^^^ core.num.U64.rotate_left 0#u64 21#u32 ^^^
    core.num.U64.wrapping_mul (UScalar.cast .U64 0#usize) NAME_HASH_K = 0#u64 := by
  have product : core.num.U64.wrapping_mul (UScalar.cast .U64 0#usize) NAME_HASH_K = 0#u64 := by
    refine (UScalar.eq_equiv _ _).mpr ?_
    simp [core.num.U64.wrapping_mul_val_eq]
  rw [product]
  rfl

private theorem empty_route (s : Slice Std.U8) (h : s.val = []) : name_route_hash s = name_hash_finish 0#u64 0#usize := by
  have len : Slice.len s = 0#usize := (UScalar.eq_equiv _ _).mpr (by simp [Slice.length,h])
  unfold name_route_hash
  simp only [len,show (0#usize ≥ 8#usize) = False by decide,ite_false,ite_true,lift,uncurry,bind_ok,bind_tc_ok]
  exact congrArg (name_hash_finish · 0#usize) blank

private theorem empty_confirm (keys : NameHashKeys) (s : Slice Std.U8) (h : s.val = []) : name_confirm keys s = short_confirm keys s := by
  have len : Slice.len s = 0#usize := (UScalar.eq_equiv _ _).mpr (by simp [Slice.length,h])
  unfold name_confirm
  simp only [len,show (0#usize < 16#usize) = True by decide,ite_true]

private theorem shift (x : Std.U64) (n : Std.Usize) (h : n.val < 64) : (∃ y, x <<< n = ok y) ∧ ∃ y, x >>> n = ok y := by
  constructor
  · refine ⟨⟨x.bv <<< n.val⟩,?_⟩
    change UScalar.shiftLeft x n.val = _
    simp only [UScalar.shiftLeft,show n.val < UScalarTy.U64.numBits from h,ite_true]; rfl
  · refine ⟨⟨x.bv >>> n.val⟩,?_⟩
    change UScalar.shiftRight x n.val = _
    simp only [UScalar.shiftRight,show n.val < UScalarTy.U64.numBits from h,ite_true]; rfl

private theorem little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
  unfold bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN; rfl

private theorem reads32 (s : Slice Std.U8) (h : 4 ≤ s.val.length) :
    ∃ v, bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError s 0#usize = ok v := by
  obtain ⟨e,add,wrap,ee⟩ := Straight.plusSize 0#usize 4#usize (by scalar_tac)
  have ee : e.val = 4 := by simpa using ee
  obtain ⟨r,cut,val⟩ := Stub.middle s 0#usize e (Nat.zero_le _) (by omega)
  obtain ⟨a,copy,_⟩ := Stub.array (n := 4#usize) r (by rw [val,ee]; simp; omega)
  refine ⟨core.num.U32.from_le_bytes a,?_⟩
  unfold bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    core.slice.index.Slice.index,core.convert.TryInto.Blanket.try_into,Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,add,wrap,lift,cut,copy,
    bind_ok,bind_tc_ok]
  rw [little]; rfl

private theorem reads16 (s : Slice Std.U8) (h : 2 ≤ s.val.length) :
    ∃ v, bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError s 0#usize = ok v := by
  obtain ⟨e,add,wrap,ee⟩ := Straight.plusSize 0#usize 2#usize (by scalar_tac)
  have ee : e.val = 2 := by simpa using ee
  obtain ⟨r,cut,val⟩ := Stub.middle s 0#usize e (Nat.zero_le _) (by omega)
  obtain ⟨a,copy,_⟩ := Stub.array (n := 2#usize) r (by rw [val,ee]; simp; omega)
  refine ⟨core.num.U16.from_le_bytes a,?_⟩
  unfold bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
    core.slice.index.Slice.index,core.convert.TryInto.Blanket.try_into,Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,add,wrap,lift,cut,copy,
    bind_ok,bind_tc_ok]
  rw [little]; rfl

private theorem first_ {n : Std.Usize} (s : Slice Std.U8) (h : n.val ≤ s.val.length) : ∃ a, core.slice.Slice.first_chunk n s = ok (some a) :=
  ⟨_,dite_eq_left h⟩

private theorem last_ {n : Std.Usize} (s : Slice Std.U8) (h : n.val ≤ s.val.length) : ∃ a, core.slice.Slice.last_chunk n s = ok (some a) :=
  ⟨_,dite_eq_left h⟩

private theorem ge_ (a b : Std.Usize) (h : b.val ≤ a.val) : (a ≥ b) = True := eq_true h
private theorem not_ge (a b : Std.Usize) (h : a.val < b.val) : (a ≥ b) = False := eq_false (Nat.not_le.mpr h)

/-- The final one to seven bytes are read without leaving the name. -/
theorem partial_total (s : Slice Std.U8) (k : Std.Usize) (below : k.val < s.val.length) (near : s.val.length < k.val + 8) :
    ∃ w, load_partial_word s k = ok w := by
  have len : (Slice.len s).val = s.val.length := by simp [Slice.length]
  obtain ⟨n,sub,wrap,en⟩ := Straight.minusSize (Slice.len s) k (by omega)
  rw [len] at en
  have pos : (n > 0#usize) = True := eq_true (show 0 < n.val by omega)
  have few : (n < 8#usize) = True := eq_true (show n.val < 8 by omega)
  unfold load_partial_word
  simp only [sub,wrap,lift,pos,few,massert,ite_true,bind_ok,bind_tc_ok]
  by_cases long : 8 ≤ s.val.length
  · obtain ⟨a,last⟩ := last_ (n := 8#usize) s long
    obtain ⟨g,sub',wrap',eg⟩ := Straight.minusSize 8#usize n (by show n.val ≤ 8; omega)
    have eg : g.val = 8 - n.val := eg
    obtain ⟨b,mul,wrapm,eb⟩ := Straight.timesSize g 8#usize (by show g.val * 8 ≤ _; scalar_tac)
    have eb : b.val = g.val * 8 := eb
    obtain ⟨y,shr⟩ := (shift (core.num.U64.from_le_bytes a) b (by omega)).2
    simp only [ge_ _ _ (show (8#usize : Std.Usize).val ≤ (Slice.len s).val by rw [len]; exact long),ite_true,last,core.option.Option.unwrap,ofOption,
      sub',wrap',mul,wrapm,lift,bind_ok,bind_tc_ok]
    first | exact ⟨y,shr⟩ | exact ⟨_,rfl⟩
  · obtain ⟨r,cut,val⟩ := Stub.tail s k (by omega)
    have size : r.val.length = n.val := by rw [val,List.length_drop,en]
    simp only [not_ge _ _ (show (Slice.len s).val < (8#usize : Std.Usize).val by rw [len]; show _ < 8; omega),ite_false,
      core.slice.index.Slice.index,cut,bind_ok,bind_tc_ok]
    by_cases four : 4 ≤ n.val
    · obtain ⟨f,get⟩ := reads32 r (by omega)
      obtain ⟨g,sub',wrap',eg⟩ := Straight.minusSize n 4#usize four
      have eg : g.val = n.val - 4 := eg
      obtain ⟨u,cut',val'⟩ := Stub.tail r g (by omega)
      obtain ⟨a,copy,_⟩ := Stub.array (n := 4#usize) u (by rw [val',List.length_drop]; show _ = 4; omega)
      obtain ⟨b,mul,wrapm,eb⟩ := Straight.timesSize g 8#usize (by show g.val * 8 ≤ _; scalar_tac)
      have eb : b.val = g.val * 8 := eb
      obtain ⟨y,shl⟩ := (shift (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes a)) b (by omega)).1
      simp only [ge_ _ _ (show (4#usize : Std.Usize).val ≤ n.val from four),ite_true,get,sub',wrap',cut',copy,core.result.Result.unwrap,mul,wrapm,lift,shl,
        bind_ok,bind_tc_ok]
      exact ⟨_,rfl⟩
    · simp only [not_ge _ _ (show n.val < (4#usize : Std.Usize).val from Nat.not_le.mp four),ite_false]
      by_cases two : 2 ≤ n.val
      · obtain ⟨f,get⟩ := reads16 r (by omega)
        obtain ⟨g,sub',wrap',eg⟩ := Straight.minusSize n 2#usize two
        have eg : g.val = n.val - 2 := eg
        obtain ⟨u,cut',val'⟩ := Stub.tail r g (by omega)
        obtain ⟨a,copy,_⟩ := Stub.array (n := 2#usize) u (by rw [val',List.length_drop]; show _ = 2; omega)
        obtain ⟨b,mul,wrapm,eb⟩ := Straight.timesSize g 8#usize (by show g.val * 8 ≤ _; scalar_tac)
        have eb : b.val = g.val * 8 := eb
        obtain ⟨y,shl⟩ := (shift (core.convert.num.FromU64U16.from (core.num.U16.from_le_bytes a)) b (by omega)).1
        simp only [ge_ _ _ (show (2#usize : Std.Usize).val ≤ n.val from two),ite_true,get,sub',wrap',cut',copy,core.result.Result.unwrap,mul,wrapm,lift,shl,
          bind_ok,bind_tc_ok]
        exact ⟨_,rfl⟩
      · obtain ⟨x,read,_⟩ := Straight.result (Slice.index_usize_spec r 0#usize (by show 0 < r.val.length; omega))
        simp only [not_ge _ _ (show n.val < (2#usize : Std.Usize).val from Nat.not_le.mp two),ite_false,read,bind_ok,bind_tc_ok]
        exact ⟨_,rfl⟩

private theorem finish_total (h : Std.U64) (n : Std.Usize) : ∃ w, name_hash_finish h n = ok w := by
  unfold name_hash_finish
  simp only [lift,high32,bind_ok,bind_tc_ok]
  exact ⟨_,rfl⟩

/-- The route sample reads only the name's bytes, whatever its length. -/
theorem route_total (s : Slice Std.U8) : ∃ w, name_route_hash s = ok w := by
  have len : (Slice.len s).val = s.val.length := by simp [Slice.length]
  unfold name_route_hash
  by_cases long : 8 ≤ s.val.length
  · obtain ⟨a,first⟩ := first_ (n := 8#usize) s long
    obtain ⟨z,last⟩ := last_ (n := 8#usize) s long
    obtain ⟨c,e,pairs,half⟩ : ∃ c e, core.slice.Slice.as_chunks 2#usize s = ok (c,e) ∧ (Slice.len c).val = s.val.length / 2 := by
      refine ⟨_,_,ite_eq_right (by decide),?_⟩
      simp [Slice.length]
    have bound := s.property
    obtain ⟨lo,cutl,vl⟩ := Stub.head s (Slice.len c) (by omega)
    obtain ⟨x,lastl⟩ := last_ (n := 4#usize) lo (by rw [vl,List.length_take]; show 4 ≤ _; omega)
    obtain ⟨m,mul,wrapm,em⟩ := Straight.timesSize 2#usize (Slice.len c) (by show 2 * _ ≤ _; omega)
    have em : m.val = 2 * (Slice.len c).val := em
    obtain ⟨hi,cuth,vh⟩ := Stub.middle s (Slice.len c) m (by omega) (by omega)
    obtain ⟨y,firsth⟩ := first_ (n := 4#usize) hi (by rw [vh,List.length_take,List.length_drop]; show 4 ≤ _; omega)
    simp only [ge_ _ _ (show (8#usize : Std.Usize).val ≤ (Slice.len s).val by rw [len]; exact long),ite_true,first,last,pairs,cutl,lastl,mul,wrapm,cuth,firsth,
      core.slice.index.Slice.index,core.option.Option.unwrap,ofOption,low32,lift,uncurry,bind_ok,bind_tc_ok]
    exact finish_total _ _
  · simp only [not_ge _ _ (show (Slice.len s).val < (8#usize : Std.Usize).val by rw [len]; exact Nat.not_le.mp long),ite_false]
    by_cases none_ : Slice.len s = 0#usize
    · simp only [none_,ite_true,lift,uncurry,bind_ok,bind_tc_ok]
      exact finish_total _ _
    · have pos : 0 < s.val.length := by
        rw [← len]; exact Nat.pos_of_ne_zero fun z => none_ ((UScalar.eq_equiv _ _).mpr z)
      obtain ⟨w,load⟩ := partial_total s 0#usize pos (by show _ < 0 + 8; omega)
      simp only [none_,ite_false,load,lift,uncurry,bind_ok,bind_tc_ok]
      exact finish_total _ _

private theorem key_read (keys : NameHashKeys) (i : Std.Usize) (h : i.val < 1026) : ∃ x, Array.index_usize keys i = ok x := by
  obtain ⟨x,run,_⟩ := Straight.result (Array.index_usize_spec keys i (by simpa using h))
  exact ⟨x,run⟩

private theorem confirm_total (keys : NameHashKeys) (s : Slice Std.U8) (short : s.val.length < 16) : ∃ w, short_confirm keys s = ok w := by
  have len : (Slice.len s).val = s.val.length := by simp [Slice.length]
  obtain ⟨a,ha⟩ : ∃ a, (if Slice.len s ≥ 8#usize then do
      let o ← core.slice.Slice.first_chunk 8#usize s
      let a ← core.option.Option.unwrap o
      ok (core.num.U64.from_le_bytes a)
    else if Slice.len s != 0#usize then load_partial_word s 0#usize else ok 0#u64) = ok a := by
    by_cases long : 8 ≤ s.val.length
    · obtain ⟨a,first⟩ := first_ (n := 8#usize) s long
      simp only [ge_ _ _ (show (8#usize : Std.Usize).val ≤ (Slice.len s).val by rw [len]; exact long),ite_true,first,core.option.Option.unwrap,ofOption,bind_ok,bind_tc_ok]
      exact ⟨_,rfl⟩
    · simp only [not_ge _ _ (show (Slice.len s).val < (8#usize : Std.Usize).val by rw [len]; exact Nat.not_le.mp long),ite_false]
      by_cases none_ : Slice.len s = 0#usize
      · exact ⟨0#u64,by simp [none_]⟩
      · have pos : 0 < s.val.length := by
          rw [← len]; exact Nat.pos_of_ne_zero fun z => none_ ((UScalar.eq_equiv _ _).mpr z)
        obtain ⟨w,load⟩ := partial_total s 0#usize pos (by show _ < 0 + 8; omega)
        exact ⟨w,by simp only [bne_iff_ne.mpr none_,ite_true]; exact load⟩
  obtain ⟨b,hb⟩ : ∃ b, (if Slice.len s ≤ 8#usize then ok (UScalar.cast .U64 (Slice.len s)) else load_partial_word s 8#usize) = ok b := by
    by_cases le : Slice.len s ≤ 8#usize
    · exact ⟨_,ite_eq_left le⟩
    · have lt : 8 < s.val.length := by rw [← len]; exact Nat.not_le.mp le
      obtain ⟨w,load⟩ := partial_total s 8#usize lt (by show _ < 8 + 8; omega)
      exact ⟨w,by rw [ite_eq_right le]; exact load⟩
  obtain ⟨k0,h0⟩ := key_read keys 0#usize (by decide)
  obtain ⟨k1,h1⟩ := key_read keys 1#usize (by decide)
  obtain ⟨k2,h2⟩ := key_read keys 2#usize (by decide)
  obtain ⟨k3,h3⟩ := key_read keys 3#usize (by decide)
  have few : (Slice.len s < 16#usize) = True := eq_true (show (Slice.len s).val < 16 by rw [len]; exact short)
  unfold short_confirm
  simp only [few,massert,ite_true,bind_ok,bind_tc_ok]
  rw [ha]
  simp only [bind_ok,bind_tc_ok]
  rw [hb]
  simp only [h0,h1,h2,h3,lift,high64,bind_ok,bind_tc_ok]
  split <;> (simp only [high64,bind_ok,bind_tc_ok]; exact ⟨_,rfl⟩)

/-- A name of fewer than sixteen bytes has a key, with its length first. -/
theorem short_exact (keys : NameHashKeys) (s : Slice Std.U8) (short : s.val.length < 16) :
    ∃ route confirm, name_key keys s = ok (UScalar.cast .U32 (Slice.len s),route,confirm) := by
  have len : (Slice.len s).val = s.val.length := by simp [Slice.length]
  obtain ⟨c,hc⟩ := confirm_total keys s short
  obtain ⟨r,hr⟩ := route_total s
  refine ⟨r,c,?_⟩
  unfold name_key
  simp only [show (Slice.len s < 16#usize) = True from eq_true (show (Slice.len s).val < 16 by rw [len]; exact short),ite_true,hc,hr,lift,bind_ok,bind_tc_ok]

/-- A name from any table at any offset has its own bytes and their key. -/
theorem lookup_exact (keys : NameHashKeys) (t : Slice Std.U8) (offset : Std.U32) :
    ∃ found : Slice Std.U8, found.val = cString (t.val.drop offset.val) ∧
      c_str_hash2 keys t offset = (do let (_,route,confirm) ← name_key keys found; ok (found,route,confirm)) := by
  have wide : (UScalar.cast .Usize offset).val = offset.val := by simp
  unfold c_str_hash2
  simp only [lift,bind_ok,bind_tc_ok]
  by_cases h : t.val.length ≤ offset.val
  · have ge : UScalar.cast .Usize offset ≥ Slice.len t := by
      show (Slice.len t).val ≤ (UScalar.cast .Usize offset).val
      rw [wide]; simpa [Slice.length] using h
    obtain ⟨e,cut,val⟩ := Stub.head t 0#usize (Nat.zero_le _)
    have none_ : e.val = [] := by rw [val]; rfl
    refine ⟨e,by rw [none_,List.drop_eq_nil_of_le h]; rfl,?_⟩
    have len : Slice.len e = 0#usize := (UScalar.eq_equiv _ _).mpr (by simp [Slice.length,none_])
    simp only [ge,ite_true,core.slice.index.Slice.index,cut,bind_ok,bind_tc_ok]
    obtain ⟨c,hc⟩ := confirm_total keys e (by rw [none_]; decide)
    obtain ⟨r,hr⟩ := finish_total 0#u64 0#usize
    unfold name_key
    simp only [len,empty_confirm keys e none_,empty_route e none_,show (0#usize < 16#usize) = True by decide,ite_true,hc,hr,lift,uncurry,bind_ok,bind_tc_ok]
  · have ge : ¬ UScalar.cast .Usize offset ≥ Slice.len t := by
      show ¬ (Slice.len t).val ≤ (UScalar.cast .Usize offset).val
      rw [wide]; simpa [Slice.length] using h
    obtain ⟨r,cut,val⟩ := Stub.tail t (UScalar.cast .Usize offset) (by rw [wide]; omega)
    obtain ⟨n,scan,at_⟩ := scanned r
    obtain ⟨e,cut',val'⟩ := Stub.head r n (by rw [at_]; exact List.findIdx_le_length)
    refine ⟨e,by rw [val',at_,taken,val,wide],?_⟩
    simp only [ge,ite_false,core.slice.index.Slice.index,cut,scan,cut',bind_ok,bind_tc_ok]

#print axioms lookup_exact
#print axioms route_total
#print axioms short_exact
end NameLookup
