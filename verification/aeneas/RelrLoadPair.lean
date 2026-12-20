import RelrSegment
import RelrLoadMap

/-! Reconnect the replacement linker's two header writes with the next
address lookup. Both offsets and both sizes come from the original
segments. No alignment, ordering or non-overlap premise is required. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

private theorem restore (s : Slice Std.U8) (p : Std.Usize) (r : Segment)
    (a : Std.Array Std.U8 56#usize) (run : r.encode = ok a)
    (stored : (s.val.drop p.val).take 56 = a.val) :
    segment s p.val = r := by
  have len := congrArg List.length stored
  simp at len
  have h := headerRoundTrip s p r a run stored
  rw [segmentRead s p (by omega)] at h
  exact Option.some.inj (Result.ok_injective h)

/-- Also covers the code and data pair used by the old
`emitted_loads_map_file_bytes_and_exclude_bss` proof. The comparisons
include the last file-backed byte and exclude the first BSS byte. -/
theorem emittedPair (s : Slice Std.U8) (p : Std.U64) (a b : Segment)
    (x y : Std.Array Std.U8 56#usize) (off : phoff s = 64) (count : phnum s = 2)
    (first : a.encode = ok x) (second : b.encode = ok y)
    (left : (s.val.drop 64).take 56 = x.val)
    (right : (s.val.drop 120).take 56 = y.val) (room : OffsetRoom [a,b] p) :
    mapped s p ⦃ r => r.map UScalar.val =
      if Mapping.hit p.val (project a) then some (Mapping.translate (project a) p.val)
      else if Mapping.hit p.val (project b) then some (Mapping.translate (project b) p.val)
      else none ⦄ := by
  have len := congrArg List.length right
  simp at len
  have ph : HeaderRoom s := by rw [HeaderRoom, off, count]; omega
  have h1 : segment s 64 = a := by simpa using restore s 64#usize a x first (by simpa using left)
  have h2 : segment s 120 = b := by simpa using restore s 120#usize b y second (by simpa using right)
  have hs : programs s = [a,b] := by
    rw [programs, off, count]
    change [segment s 64, segment s 120] = _
    rw [h1, h2]
  apply WP.spec_mono (firstMapping s p ph (by rw [hs]; exact room))
  intro r hr
  rw [hr, loads, ← programEq _ ph, hs, mapAtEq _ _ room, coversEq, coversEq]
  simp only [List.find?_cons, Mapping.translate, project]
  cases covers p a <;> cases covers p b <;> rfl

#print axioms emittedPair
end Relr.Extracted.Reader
