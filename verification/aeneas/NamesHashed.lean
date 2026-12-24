import InputParse
import NameTotal

/-! The parser hashes a name as [NameTotal](NameTotal.lean) says: each name has a key, whatever its length, and the key depends on
nothing but the bytes of the name. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace bald_input_parse

/-! The parser's copy of each function is the one that NameTotal is about. -/

private theorem little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
  unfold bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN; rfl
private theorem little' : _root_.bald_input_name.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
  unfold _root_.bald_input_name.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN; rfl
theorem word16_same (s i) : bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError s i =
    _root_.bald_input_name.bald_binary_read.endian.ByteOrder.get_at.default (_root_.bald_input_name.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      _root_.bald_input_name.U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError s i := by
  unfold bald_binary_read.endian.ByteOrder.get_at.default _root_.bald_input_name.bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError,_root_.bald_input_name.U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,_root_.bald_input_name.U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,little,little',bind_tc_ok,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.from_bytes,_root_.bald_input_name.U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.from_bytes]
  refine congrArg (bind _) (funext fun n => congrArg (bind _) (funext fun e => congrArg (bind _) (funext fun t => ?_)))
  refine congrArg (bind _) (funext fun r => ?_)
  cases r <;> simp
theorem word32_same (s i) : bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError s i =
    _root_.bald_input_name.bald_binary_read.endian.ByteOrder.get_at.default (_root_.bald_input_name.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      _root_.bald_input_name.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError s i := by
  unfold bald_binary_read.endian.ByteOrder.get_at.default _root_.bald_input_name.bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,_root_.bald_input_name.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,_root_.bald_input_name.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,little,little',bind_tc_ok,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes,_root_.bald_input_name.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]
  refine congrArg (bind _) (funext fun n => congrArg (bind _) (funext fun e => congrArg (bind _) (funext fun t => ?_)))
  refine congrArg (bind _) (funext fun r => ?_)
  cases r <;> simp
theorem word64_same (s i) : bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError s i =
    _root_.bald_input_name.bald_binary_read.endian.ByteOrder.get_at.default (_root_.bald_input_name.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      _root_.bald_input_name.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError s i := by
  unfold bald_binary_read.endian.ByteOrder.get_at.default _root_.bald_input_name.bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError,_root_.bald_input_name.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError,U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,_root_.bald_input_name.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,little,little',bind_tc_ok,U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.from_bytes,_root_.bald_input_name.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.from_bytes]
  refine congrArg (bind _) (funext fun n => congrArg (bind _) (funext fun e => congrArg (bind _) (funext fun t => ?_)))
  refine congrArg (bind _) (funext fun r => ?_)
  cases r <;> simp
theorem k_same : bald_input_name.NAME_HASH_K = _root_.bald_input_name.NAME_HASH_K := by with_unfolding_all rfl
theorem words_same : bald_input_name.NH_CHUNK_WORDS = _root_.bald_input_name.NH_CHUNK_WORDS := by with_unfolding_all rfl
theorem finish_same : @bald_input_name.name_hash_finish = @_root_.bald_input_name.name_hash_finish := by
  funext h len
  unfold bald_input_name.name_hash_finish _root_.bald_input_name.name_hash_finish
  rw [k_same]
theorem partial_same : @bald_input_name.load_partial_word = @_root_.bald_input_name.load_partial_word := by
  funext s i
  unfold bald_input_name.load_partial_word _root_.bald_input_name.load_partial_word
  simp only [word16_same,word32_same]
theorem route_same : @bald_input_name.name_route_hash = @_root_.bald_input_name.name_route_hash := by
  funext s
  unfold bald_input_name.name_route_hash _root_.bald_input_name.name_route_hash
  rw [partial_same,finish_same,k_same]
theorem short_same : @bald_input_name.short_confirm = @_root_.bald_input_name.short_confirm := by
  funext k s
  unfold bald_input_name.short_confirm _root_.bald_input_name.short_confirm
  rw [partial_same]
theorem pair_same : @bald_input_name.nh_chunk.pair = @_root_.bald_input_name.nh_chunk.pair := by
  funext a b
  unfold bald_input_name.nh_chunk.pair _root_.bald_input_name.nh_chunk.pair
  simp only [word64_same]
theorem push_same : @bald_input_name.nh_push = @_root_.bald_input_name.nh_push := rfl
theorem loop0_same : @bald_input_name.nh_chunk_loop0 = @_root_.bald_input_name.nh_chunk_loop0 := by
  funext a b c
  unfold bald_input_name.nh_chunk_loop0 _root_.bald_input_name.nh_chunk_loop0 bald_input_name.nh_chunk_loop0.body _root_.bald_input_name.nh_chunk_loop0.body
  rw [pair_same]
  rfl
theorem loop1_same : @bald_input_name.nh_chunk_loop1 = @_root_.bald_input_name.nh_chunk_loop1 := by
  funext a b
  unfold bald_input_name.nh_chunk_loop1 _root_.bald_input_name.nh_chunk_loop1 bald_input_name.nh_chunk_loop1.body _root_.bald_input_name.nh_chunk_loop1.body
  rw [pair_same]
  rfl
theorem chunk_same : @bald_input_name.nh_chunk = @_root_.bald_input_name.nh_chunk := by
  funext a b c
  unfold bald_input_name.nh_chunk _root_.bald_input_name.nh_chunk
  rw [loop0_same,loop1_same,push_same,partial_same]
  -- Without debug assertions, nothing here names the constant.
  first
    | (rw [words_same]
       rfl)
    | rfl
theorem size_same : bald_input_name.name_confirm.CHUNK = _root_.bald_input_name.name_confirm.CHUNK := by
  unfold bald_input_name.name_confirm.CHUNK _root_.bald_input_name.name_confirm.CHUNK
  rw [words_same]
theorem digests_same : @bald_input_name.name_confirm.digests = @_root_.bald_input_name.name_confirm.digests := by
  funext a b c
  unfold bald_input_name.name_confirm.digests _root_.bald_input_name.name_confirm.digests bald_input_name.name_confirm.digests_loop
    _root_.bald_input_name.name_confirm.digests_loop bald_input_name.name_confirm.digests_loop.body _root_.bald_input_name.name_confirm.digests_loop.body
  rw [chunk_same,size_same]
  rfl
theorem confirm_same : @bald_input_name.name_confirm = @_root_.bald_input_name.name_confirm := by
  funext a b
  unfold bald_input_name.name_confirm _root_.bald_input_name.name_confirm bald_input_name.name_confirm_loop _root_.bald_input_name.name_confirm_loop
    bald_input_name.name_confirm_loop.body _root_.bald_input_name.name_confirm_loop.body
  rw [chunk_same,size_same,digests_same,short_same]
theorem fours_same : @bald_input_name.name_key_loop = @_root_.bald_input_name.name_key_loop := rfl
theorem key_same : @bald_input_name.name_key = @_root_.bald_input_name.name_key := by
  funext a b
  unfold bald_input_name.name_key _root_.bald_input_name.name_key
  rw [confirm_same,short_same,route_same,partial_same,push_same,words_same,fours_same]
  rfl
theorem same_lookup : @bald_input_name.c_str_hash2 = @_root_.bald_input_name.c_str_hash2 := by
  funext a b c
  unfold bald_input_name.c_str_hash2 _root_.bald_input_name.c_str_hash2
  rw [key_same,confirm_same,finish_same]
  rfl

/-- A name from any table at any offset has the bytes before the zero byte, and the key that these bytes have on their own. -/
theorem lookup_ok (keys : bald_input_name.NameHashKeys) (t : Slice Std.U8) (off : Std.U32) : ∃ (found : Slice Std.U8) (route confirm : Std.U64),
    bald_input_name.c_str_hash2 keys t off = ok (found,route,confirm) ∧ found.val = NameLookup.cString (t.val.drop off.val) ∧
      ∃ n, _root_.bald_input_name.name_key keys found = ok (n,route,confirm) := by
  rw [same_lookup]
  exact NameTotal.lookup_total keys t off

#print axioms lookup_ok
end bald_input_parse
