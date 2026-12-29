import WasmLinkStages
import WasmLinkValidFill

/-! The bytes in memory when a module starts, for whoever wrote its data section. -/
namespace WasmLink.Meaning
open CoreLink WasmLink.Tables

/-- If every write leaves the bytes of `mem`, and nothing but zeros is missing, then memory is `mem`. -/
theorem byteAt_eq {m : Module} {mem : Nat → UInt8} (right : ∀ w ∈ writes m, ∀ a v, w.byte? a = some v → v = mem a)
    (all : ∀ a, mem a ≠ 0 → ∃ w ∈ writes m, (w.byte? a).isSome = true) (a : Nat) : byteAt m a = mem a := by
  unfold byteAt
  cases found : (writes m).findSome? (·.byte? a) with
  | some v =>
    obtain ⟨w, mem_, is⟩ := List.exists_of_findSome?_eq_some found
    exact right w mem_ a v is
  | none =>
    refine Decidable.byContradiction fun ne => ?_
    obtain ⟨w, mem_, is⟩ := all a (Ne.symm ne)
    rw [List.findSome?_eq_none_iff.mp found w mem_] at is
    cases is

/-- A data section with these segments reads as them. -/
theorem data_section {ds : List _root_.WasmLink.Data} (few : ds.length < 2^32) (ok : ∀ d ∈ ds, dataEntry.ok d = true) :
    dataSection.get (Codec.u32.put ds.length ++ CoreLink.putAll dataEntry.put ds) = .ok ds.toArray := by
  exact dataSection.exact ds.toArray (by simpa [dataSection, Codec.block, Codec.vec, few] using ok)

/-! ### Constant addresses -/

private theorem list_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [toList_data]

private theorem list_single (x : UInt8) : (single x).toList = [x] := by
  rw [toList_data]; rfl

private theorem expression_list (c : Constant) (tag : UInt8) (v : Int) (h : Tables.constant.put c = single tag ++ putSigned v) :
    (expression [c]).toList = tag :: ((putSigned v).toList ++ [0x0b]) := by
  have : expression [c] = single tag ++ putSigned v ++ single 0x0b := by simp [expression, constants, h]
  rw [this, list_append, list_append, list_single, list_single]
  simp

/-- A signed number of an address reads as the address. -/
private theorem read_address {bits a k : Nat} {rest : Bytes} (wide : (bits+6)/7 = k+1) (small : a < 2^bits) (pos : 0 < bits)
    (fits : 2^(bits-1) ≤ 64*128^k) : (Format.mk .sleb bits).read ((putSigned (Int.bmod a (2^bits))).toList ++ rest) = some (a, rest) := by
  have low := @Int.le_bmod a (2^bits) (by exact Nat.pow_pos (by decide))
  have high := @Int.bmod_lt a (2^bits) (by exact Nat.pow_pos (by decide))
  have back := @Int.bmod_emod a (2^bits)
  have half : 2^bits = 2*2^(bits-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have cast : ((2 : Int)^(bits-1)) = ((2^(bits-1) : Nat) : Int) := by push_cast; rfl
  have cast' : ((2 : Int)^bits) = ((2^bits : Nat) : Int) := by push_cast; rfl
  have power : ((128 : Int)^k) = ((128^k : Nat) : Int) := by push_cast; rfl
  simp only [Format.read, wide]
  generalize 2^(bits-1) = half_ at *
  rw [toList_data, show (putSigned _).data.toList = signedBytes (Int.bmod a (2^bits)) from rfl, sleb_signed (by omega) (by omega), Option.bind_some]
  dsimp only
  rw [cast, cast']
  split
  · rw [back, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  · next h => exact absurd ⟨by omega, by omega⟩ h

private theorem narrow {v : Int} {a : Nat} (h : (Format.mk .sleb 32).read ((putSigned v).toList ++ [0x0b]) = some (a, [0x0b])) :
    constant? (expression [.i32 v]) = some a := by
  unfold constant?
  rw [expression_list _ 0x41 v (by rfl)]
  simp only [h]

private theorem broad {v : Int} {a : Nat} (h : (Format.mk .sleb 64).read ((putSigned v).toList ++ [0x0b]) = some (a, [0x0b])) :
    constant? (expression [.i64 v]) = some a := by
  unfold constant?
  rw [expression_list _ 0x42 v (by rfl)]
  simp only [h]

theorem constant_narrow {a : Nat} (small : a < 2^32) : constant? (expression [.i32 (Int.bmod a (2^32))]) = some a :=
  narrow (read_address (k := 4) (by decide) small (by decide) (by decide))

theorem constant_wide {a : Nat} (small : a < 2^64) : constant? (expression [.i64 (Int.bmod a (2^64))]) = some a :=
  broad (read_address (k := 9) (by decide) small (by decide) (by decide))

/-- The base that a loader gives, from its global. -/
theorem origin_base {m : Module} {g : Nat} {a : Address} (small : g < 2^32) (global : importedGlobal? m g = some a) :
    origin? m (expression [.global g]) = some a.offset := by
  have bytes : (expression [.global g]).toList = 0x23 :: (numberBytes g ++ [0x0b]) := by
    have : expression [.global g] = single 0x23 ++ putUnsigned g ++ single 0x0b := by
      simp [expression, constants]; rfl
    rw [this, list_append, list_append, list_single, list_single, toList_data]
    simp [numberBytes]
  have none_ : constant? (expression [.global g]) = none := by unfold constant?; rw [bytes]; rfl
  have code : instructions? (expression [.global g]).toList = some [.globalGet g] := by
    rw [bytes]
    exact (WritesAll.one (.globalGet small)).go (by simp)
  simp only [origin?, value?, none_, code]
  simp [runOps, global]

theorem origin_constant {m : Module} {e : Expr} {a : Nat} (h : constant? e = some a) : origin? m e = some a := by
  simp [origin?, value?, h]

/-- What `Data` asks of a segment that has no strings. -/
theorem data_placed {l : Link} {m : Module} {im : Image} {f s n : Nat} {info : Segment} {bytes : ByteArray} {fixups : List Fixup} {out : Bytes}
    (segment : l.segment? f s = some (info, bytes, fixups)) (plain : Segment.strings info = false) (place : 0 < n ∨ isMovable m = true)
    (room : n+bytes.size ≤ memorySize m) (aligned : n%2^info.align = 0) (align : isMovable m = true → info.align ≤ memoryAlign m)
    (contents : l.Contents m im false f n bytes.toList fixups out) (length : out.length = bytes.size)
    (here : ∀ i, (lt : i < out.length) → byteAt m (n+i) = out[i]) : l.Placed m im n (.data f s 0) := by
  have size : pieceSize (Segment.strings info) bytes 0 = bytes.size := by simp [pieceSize, plain]
  refine ⟨info, bytes, fixups, segment, ?_⟩
  dsimp only
  rw [size]
  refine ⟨place, room, fun _ => aligned, align, by simp [plain], ?_⟩
  have all : (List.range bytes.size).map (fun i => byteAt m (n+i)) = out := by
    refine List.ext_getElem (by simp [length]) fun i one two => ?_
    simpa using here i two
  rw [all]
  rw [List.drop_zero, List.take_of_length_le (by simp [toList_data])]
  exact contents

/-- **What `Data` asks of a string,** which may be part of a longer one or of a pool. Such segments have no fields. -/
theorem string_placed {l : Link} {m : Module} {im : Image} {f s p n : Nat} {info : Segment} {bytes : ByteArray}
    (segment : l.segment? f s = some (info, bytes, [])) (place : 0 < n ∨ isMovable m = true)
    (room : n+pieceSize (Segment.strings info) bytes p ≤ memorySize m) (aligned : p = 0 → n%2^info.align = 0)
    (align : isMovable m = true → info.align ≤ memoryAlign m)
    (here : ∀ i, i < pieceSize (Segment.strings info) bytes p → bytes.toList[p+i]? = some (byteAt m (n+i))) : l.Placed m im n (.data f s p) := by
  refine ⟨info, bytes, [], segment, place, room, aligned, align, fun _ => rfl, [], ?_, nofun⟩
  have all : (List.range (pieceSize (Segment.strings info) bytes p)).map (fun i => byteAt m (n+i)) =
      (bytes.toList.drop p).take (pieceSize (Segment.strings info) bytes p) := by
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < pieceSize (Segment.strings info) bytes p
    · rw [List.getElem?_take_of_lt lt, List.getElem?_drop, here i lt]
      simp [lt]
    · rw [List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none (by simp; omega)]
  rw [all]
  exact .rest

end WasmLink.Meaning
