import LinkTargetRead
import LinkReferenceTables

/-! Use the same physical file slices in the generated symbol and
string readers and in the executable reference linker. -/
open Aeneas Aeneas.Std Result
open Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects LinkObjects

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def table (b : ByteArray) (t : Section) (size : t.size ≤ Std.Usize.max) : Bytes :=
  Slice.from ((List.range t.size).map fun i => scalar (bytes b (t.start+i))) (by simpa using size)

theorem table_length {b t h} : (table b t h).val.length = t.size := by
  simp [table]

theorem table_byte {b t h} {i : Nat} (lt : i < (table b t h).val.length) :
    (table b t h).val[i].val = bytes b (t.start+i) := by
  simp [table,scalar,UScalar.val]
  unfold bytes
  split
  · exact UInt8.toNat_lt _
  · decide

theorem table_word {b t h pos n} (room : pos + n ≤ t.size) :
    field (table b t h) pos n = number b (t.start+pos) n := by
  have len := table_length (b := b) (t := t) (h := h)
  unfold Relr.Extracted.Reader.field number
  apply congrArg Relr.value
  have nle : n ≤ (table b t h).val.length - pos := by omega
  apply List.ext_getElem (by simp [Relr.Store.read,nle])
  intro i _ _
  simp [Relr.Store.read,table_byte,Nat.add_assoc]

def testNul (x : Std.U8) := decide (x = 0#u8)

private theorem find_name {b t h off xs}
    (nameBytes : StringBytes b (t.start+off) (t.start+t.size) xs) :
    let tail := (table b t h).val.drop off
    xs.length < tail.length ∧ tail.findIdx testNul = xs.length ∧
      (tail.take xs.length).map UScalar.val = xs := by
  intro tail
  obtain ⟨_,limit,nul,prior⟩ := nameBytes
  have enough : xs.length < tail.length := by simp [tail,table_length]; omega
  have same (i : Nat) (lt : i < tail.length) : tail[i].val = bytes b (t.start+off+i) := by
    simp [tail,table_byte,Nat.add_assoc]
  refine ⟨enough,(List.findIdx_eq enough).mpr ⟨?_,?_⟩,?_⟩
  · apply decide_eq_true
    apply UScalar.eq_of_val_eq
    rw [same,nul]
    rfl
  · intro j hj
    obtain ⟨eq,nz⟩ := prior j hj
    apply decide_eq_false
    intro z
    rw [eq,← same j (hj.trans enough),z] at nz
    exact nz rfl
  · apply List.ext_getElem (by simp [enough.le])
    intro j _ hj
    rw [List.getElem_map,List.getElem_take,same,(prior j hj).1]

theorem string_read {b t h xs} (off : Std.U32)
    (nameBytes : StringBytes b (t.start+off.val) (t.start+t.size) xs) :
    ∃ key, bald_elf_replace_elf.string (table b t h) off = ok (some key) ∧
      key.val.map UScalar.val = xs := by
  obtain ⟨enough,find,content⟩ := find_name (h := h) nameBytes
  rw [List.length_drop] at enough
  have room : off.val ≤ (table b t h).val.length := by omega
  have limit := (table b t h).property
  refine ⟨Slice.from (((table b t h).val.drop off.val).take xs.length)
    (by simp; omega),?_,by simpa using content⟩
  simp only [bald_elf_replace_elf.string,core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from,
    bind_ok,core.result.Result.ok,core.option.Try.branch,core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  unfold testNul at find
  simp [-List.findIdx_lt_length,room,Slice.length,Slice.drop,memchr_1.memchr.memchr,find,enough,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,List.slice,enough.le]

end LinkReference.Binding
