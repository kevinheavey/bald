import LinkBatchAbsolute
import LinkScatterMask
import LinkBatchEncounter
import LinkOccStore

/-! Form an occurrence with the translated constructor, preserving
the input symbol number. The worker uses the record's key bit to
skip archive keys and reads the other comparisons from its payload. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3200000

def keyBit (q : Keys.Label) := Scatter.raw q != 0#u32

def packedRow (d : NameData) (n : Std.Usize) (x : InputRow) (pos : Std.U32) : Occ :=
  let bs := x.spelling.bytes
  Occurrence.record pos (Keys.narrow bs.length) (d.confirm bs) (keyBit (d.route n bs))

def makeOccurrence (d : NameData) (n : Std.Usize) (r : Request) (flags : InputRow → Std.U32)
    (x : InputRow) (row : Keys.Row) : Result Occ := do
  let found ← Keys.visit n row
  let k := match found with
    | none => 0#u32
    | some (_,key) => key
  let pos ← symbolIndex r x
  let m := d.meta flags x
  Occ.impl.original pos m.len m.c (k != 0#u32)

def readStamp (x : Occ) : Result (Option Keys.Stamp) := do
  let skip ← Occ.impl.keyed x
  if skip then ok none
  else
    let word ← Occ.impl.name x
    match word with
    | .Wrapped _ => fail .panic
    | .Original len confirm => ok (some ⟨confirm,UScalar.cast .U32 len⟩)

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {x : InputRow}

theorem encoded_length (enc : Encodable r j) (mem : x ∈ activeRows r j) :
    (Keys.narrow x.spelling.bytes.length).val < 2^31-1 := by
  have small := enc x mem
  rwa [Keys.narrow_val (by omega)]

theorem make_row (d : NameData) (n : Std.Usize) (flags : InputRow → Std.U32)
    (fresh : d.Fresh n x) (enc : Encodable r j) (mem : x ∈ activeRows r j)
    (index : x.index < 2^32) {pos : Std.U32} (address : symbolIndex r x = ok pos) :
    makeOccurrence d n r flags x (d.row x) = ok (packedRow d n x pos) := by
  obtain ⟨hit,visit,eq⟩ := NameData.resolves index fresh
  rw [makeOccurrence,visit,bind_ok,address,bind_ok,
    packedRow,← eq]
  cases hit with
  | none => exact (Occurrence.original pos (encoded_length enc mem) _ _).1
  | some k =>
    obtain ⟨_,_⟩ := k
    exact (Occurrence.original pos (encoded_length enc mem) _ _).1

theorem unpack_row (d : NameData) (n : Std.Usize) (enc : Encodable r j)
    (mem : x ∈ activeRows r j) (pos : Std.U32) :
    let bs := x.spelling.bytes
    let occ := packedRow d n x pos
    occ.sym = pos ∧ Occ.impl.keyed occ = ok (keyBit (d.route n bs)) ∧
      Occ.impl.name occ = ok (.Original (Keys.hostIndex bs.length) (d.confirm bs)) := by
  intro bs occ
  have small : bs.length < 2^31-1 := enc x mem
  obtain ⟨_,flag,identity⟩ := Occurrence.original pos (encoded_length enc mem)
    (d.confirm bs) (keyBit (d.route n bs))
  have cast : UScalar.cast .Usize (Keys.narrow bs.length) = Keys.hostIndex bs.length := by
    apply UScalar.eq_of_val_eq
    rw [Keys.wide,Keys.narrow_val (by omega),Keys.host_index (by scalar_tac)]
  refine ⟨rfl,flag,?_⟩
  rw [← cast]
  exact identity

theorem stamp_row (d : NameData) (n : Std.Usize) (enc : Encodable r j)
    (mem : x ∈ activeRows r j) (pos : Std.U32) (legal : Keys.Legal n (d.route n x.spelling.bytes)) :
    readStamp (packedRow d n x pos) = ok (unkeyedStamp (d.route n x.spelling.bytes)) := by
  have bits := unpack_row d n enc mem pos
  rw [readStamp,bits.2.1,bind_ok,bits.2.2]
  have small := enc x mem
  have len : UScalar.cast .U32 (Keys.hostIndex x.spelling.bytes.length) =
      Keys.narrow x.spelling.bytes.length := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,Keys.host_index (by scalar_tac),
      Nat.mod_eq_of_lt (by omega),Keys.narrow_val (by omega)]
  simp only [NameData.route,NameData.symbol] at legal ⊢
  split
  · simp [keyBit,Scatter.raw,unkeyedStamp,NameData.stamp,len]
  · rename_i found
    rw [ite_eq_right found] at legal
    have ne : UScalar.cast .U32 (d.key x.spelling.bytes) ≠ 0#u32 :=
      fun h => (Nat.ne_of_gt legal.1) (congrArg UScalar.val h)
    simp [keyBit,Scatter.raw,unkeyedStamp,ne]

end LinkReference.Batch
