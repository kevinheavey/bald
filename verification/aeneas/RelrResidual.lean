import RelrRelaTags
import RelrOrder
import RelrRelaEncode

/-! Whole-table RELA publication. Sort and serialize the rows, check capacity,
then run the extracted patch and tag writes against the current image. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Edit Reader

namespace Residual

abbrev Output := Option (Area × Queue)

def before (q : Queue) (out : Output) : Output :=
  out.map fun (a, writes) => (a, q ++ writes)

noncomputable def produce (img : Image) (w : Writes) (a : Area) (s : Slice Rela) (k : Std.U32) :
    Result Output := do
  let pair ← Ordered.new s k
  let (r, w') ← publish_whole img w a pair.1
  match r with
  | .Ok next => ok (some (next, queue w'))
  | .Err _ => ok none

def predict (a : Area) (t : Fields) (xs : List Rela) (k : Std.U32) : Output :=
  let n := xs.length * 24
  if n ≤ a.capacity.val then
    let next := resized a n
    some (next, publish t next (xs.filter (first k)).length ((stableRows k xs).flatMap wire))
  else none

end Residual
open Residual

theorem residualWrites (img : Image) (w : Writes) (a : Area) (s : Slice Rela) (k : Std.U32)
    (src : Mixed.Source) (found : Mixed.expected img = some src) (safe : Mixed.TagRoom img)
    (room : s.val.length * 24 ≤ Std.Usize.max) (small : s.val.length * 24 < 2^64)
    (space : w.bytes.val.length + 4 ≤ Std.Usize.max) :
    produce img w a s k = ok (before (queue w) (Residual.predict a src.fields s.val k)) := by
  obtain ⟨⟨o, sorted⟩, run, rows, eq, prefixOk⟩ := returned (orderedRows s k)
  obtain ⟨group, get, prefixEq⟩ := returned prefixOk
  change sorted.val = _ at rows
  change o.records = sorted at eq
  obtain ⟨bs, ser, raw⟩ := returned (serializeEq sorted (by rw [rows, Residual.length]; exact room))
  rw [rows] at raw
  have size := congrArg List.length raw
  simp only [Edit.bytes, List.length_map, wireSize, Residual.length] at size
  let next := resized a (s.val.length * 24)
  have used : next.used.val = s.val.length * 24 := Nat.mod_eq_of_lt small
  have cast : UScalar.cast .U64 bs.len = next.used := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, used]
    simp [size]
    omega
  have fit : group.len.val < 2^64 := by
    simp [prefixEq]
    have := List.length_filter_le (first k) s.val
    omega
  rw [← eq] at ser
  by_cases h : s.val.length * 24 ≤ a.capacity.val
  · have resizedOk : a.with_used (UScalar.cast .U64 bs.len) = ok (some next) := by
      simp [Area.with_used, core.bool.Bool.then_some, cast, used, h]
      rfl
    obtain ⟨out, pub, q⟩ := Mixed.wholeTags img w a o src found safe bs ser next resizedOk
      group get (used.trans size.symm) fit space
    simp [produce, run, pub, before, q, raw, prefixEq, Residual.predict, h, next]
  · have full : a.with_used (UScalar.cast .U64 bs.len) = ok none := by
      simp [Area.with_used, core.bool.Bool.then_some, cast, used, h]
    have failed := Mixed.fullTable img w a o bs src found ser full
    simp [produce, run, failed, before, Residual.predict, h]

#print axioms residualWrites
end Relr.Extracted
