import RelrMixed
import RelrStreamHistory

/-! Concrete histories matching the production caller tests in
bald-elf-replace-tables. These exercise the executable forecast. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed.Tests
open decode Reader Edit Replay

private def noSlots : Changes.Refills.Plan :=
  ⟨⟨Slice.from [] (by scalar_tac), Slice.from [] (by scalar_tac), [], fun _ _ => none⟩,
    by intro st h; simp [Changes.Refills.actions] at h; subst st; simp [Changes.Refills.edits]⟩

private def noSpace : Changes.Refills.Inputs :=
  ⟨Slice.from [] (by scalar_tac), Slice.from [] (by scalar_tac), [.GeneralDynamic 1#u64],
    fun _ _ => none⟩

private def refusedSlots : Changes.Refills.Plan :=
  ⟨noSpace, by
    intro st h
    have rejected : (Changes.Refills.actions noSpace noSpace.requests {}).isNone := by decide
    rw [h] at rejected
    contradiction⟩

private def base := 2^32

private def input : Bytes :=
  let header := [127, 69, 76, 70, 2, 1, 1] ++ octets 9 0 ++ octets 2 3 ++ octets 2 62 ++
    octets 4 1 ++ octets 8 0 ++ octets 8 64 ++ octets 12 0 ++ octets 2 64 ++
    octets 2 56 ++ octets 2 2 ++ octets 6 0
  let ph := fun kind pos size => octets 4 kind ++ octets 4 6 ++ octets 8 pos ++
    octets 8 (base+pos) ++ octets 8 (base+pos) ++ octets 8 size ++ octets 8 size ++ octets 8 8
  let tag := fun k v => octets 8 k ++ octets 8 v
  let dynamic := tag 7 (base+384) ++ tag 8 0 ++ tag 9 24 ++ tag 0x6ffffff9 0 ++
    tag 36 (base+512) ++ tag 35 0 ++ tag 37 8 ++ tag 0 0
  let bytes := (header ++ ph 1 0 640 ++ ph 2 192 128 ++ octets 16 0 ++ dynamic ++
    octets 64 0 ++ List.replicate 256 90).map (scalar (ty := .U8))
  if h : bytes.length ≤ Std.Usize.max then Slice.from bytes h else Slice.from [] (by scalar_tac)

private def snapshot (file : Bytes) : Snapshot :=
  let zero : Area := ⟨0#u64, 0#u64, 0#u64, 0#u64⟩
  let area := fun pos room => Area.mk (scalar (base+pos)) (scalar pos) 0#u64 room
  ⟨⟨file, zero, zero, zero, area 512 32#u64⟩, area 384 24#u64⟩

private def update (rows : List Rela) : Update :=
  let inputs := (Reader.pack rows).deref
  let request : Request := ⟨_, BuiltinFn _ _, fun _ => ok false, fun _ => false, by intro; rfl,
    inputs, 8#u32, true, InPlace.empty⟩
  ⟨request, ⟨.X86_64, false, false, fun _ => false, noSlots⟩, none⟩

private def packable : Rela := ⟨scalar (base+576), 0#u32, 8#u32, ⟨BitVec.ofNat 64 (2^63)⟩⟩
private def odd : Rela := { packable with offset := scalar (base+577), addend := ⟨BitVec.ofNat 64 (2^64-1)⟩ }
private def patch : Changes.Candidates.Patch :=
  ⟨[], 0#usize, [], [], [], [], none, Slice.from [] (by scalar_tac)⟩

private def summary : Attempt → String × List Nat
  | .invalidElf => ("invalid", [])
  | .rejectedPlan => ("plan", [])
  | .edited _ .rejected => ("refused", [])
  | .edited _ (.packedOnly q) => ("packed", q.map Prod.fst)
  | .edited _ (.written _ q) => ("written", q.map Prod.fst)

private def results (file : Bytes) (edits : List Update) :=
  (Mixed.forecast (snapshot file) edits).1.map summary

#guard input.val.length == 640
#guard results (Slice.from [] (by scalar_tac)) [update []] == [("invalid", [])]
#guard results (Slice.from (input.val.take 63) (by simp)) [update []] == [("invalid", [])]
#guard results (save input [(0, [0])]) [update []] == [("invalid", [])]
#guard results (save input [(40, octets 8 620), (60, [1])]) [update []] == [("invalid", [])]
-- The second program header would end at 641. A large file offset
-- fails on the first field without overflowing the offset calculation.
#guard results (save input [(32, octets 8 529)]) [update []] == [("invalid", [])]
#guard results (save input [(32, octets 8 (2^64-1))]) [update []] == [("invalid", [])]
-- The first tag is zero, but its value is not in the file. A partial
-- last record is ignored if the segment itself promises fewer than 16 bytes.
private def shortDirectory (pos size : Nat) :=
  save input [(128, octets 8 pos), (152, octets 8 size), (632, octets 8 0)]
#guard results (shortDirectory 632 16) [update []] == [("invalid", [])]
#guard results (shortDirectory 641 16) [update []] == [("invalid", [])]
#guard decide (OpenOK (shortDirectory 632 8))
#guard results (save input [(224, octets 8 0x6000000f)]) [update []] == [("invalid", [])]
#guard results (save input [(224, octets 8 0x60000011)]) [update []] == [("invalid", [])]
#guard decide (OpenOK (save input [(224, octets 8 0), (240, octets 8 0x60000011)]))

-- A missing symbol section lets Rust skip the rebuild. A present one
-- with a bad span, link, extended index or name must refuse the patch.
private def symbols : Bytes :=
  let record := Changes.DirectoryTests.record
  let directory := record 0 0 0 0 0 ++ record 0 11 320 24 2 ++ record 0 3 344 3 0
  let bytes := save input [(40, octets 8 640), (58, [64]), (60, [3]), (344, [0, 97, 0])]
  (Reader.pack (bytes.val ++ directory.map (scalar (ty := .U8)))).deref

private def rebuildRequest := { update [odd] with exports := some { patch with imported := 1#usize } }
#guard results input [rebuildRequest] == [("written", [264, 280, 384, 216, 248])]
#guard results symbols [rebuildRequest] == [("written", [264, 280, 384, 200, 216, 248])]
#guard results (save symbols [(704+24, octets 8 832)]) [rebuildRequest] == [("plan", [])]
#guard results (save symbols [(704+40, [99])]) [rebuildRequest] == [("plan", [])]
#guard results (save symbols [(326, [255, 255])]) [rebuildRequest] == [("plan", [])]
#guard results (save symbols [(320, [3])]) [rebuildRequest, update [odd]] ==
  [("plan", []), ("written", [264, 280, 384, 216, 248])]

-- The rebuild is valid, but the requested symbol index has no new number.
-- Discard even the packed prefix, then accept a corrected edit.
private def badIndex := { update [packable, { odd with sym := 7#u32, kind := 1#u32 }] with
  exports := rebuildRequest.exports }
#guard results symbols [badIndex, rebuildRequest] ==
  [("refused", []), ("written", [264, 280, 384, 200, 216, 248])]
#guard field (Mixed.forecast (snapshot symbols) [badIndex]).2.packed.input 576 8 == field symbols 576 8

-- A write from an earlier phase of a successful edit changes the next
-- dynamic scan. The second edit must now be refused before RELR runs.
private def insertAndroid := { update [odd] with
  prior := ⟨Reader.pack [(224#u64, Reader.pack ((octets 8 0x60000011).map (scalar (ty := .U8))))]⟩ }
#guard results input [insertAndroid, update []] ==
  [("written", [224, 264, 280, 384, 216, 248]), ("invalid", [])]

-- The first request stages two rows and fails at capacity. The next
-- request still sees the original count, size and reservation.
#guard results input [update [odd, { odd with offset := scalar (base+593) }], update [odd]] ==
  [("refused", []), ("written", [264, 280, 384, 216, 248])]
#guard results (save input [(240, octets 8 9)]) [update [odd]] ==
  [("written", [264, 280, 384, 200, 216])]

-- The residual row prevents a packed-only commit. Retrying without it
-- keeps the packed addend and table while leaving the RELA area alone.
private def missing := save input [(192, [9])]
private def retry := [update [packable, odd], update [packable]]
#guard results missing retry == [("refused", []), ("packed", [576, 264, 280, 512])]
#guard (Mixed.forecast (snapshot missing) retry).2.area.used.val == 0
#guard field (Mixed.forecast (snapshot missing) retry).2.packed.input 576 8 == 2^63

-- An unmapped address or a size extending beyond the file also has no
-- usable whole table. A rejected allocator must not commit a packed edit.
#guard results (save input [(208, octets 8 9)]) retry ==
  [("refused", []), ("packed", [576, 264, 280, 512])]
#guard results (save input [(200, octets 8 (base+641))]) retry ==
  [("refused", []), ("packed", [576, 264, 280, 512])]
#guard results (save input [(216, octets 8 257)]) retry ==
  [("refused", []), ("packed", [576, 264, 280, 512])]
-- Matching tags and a valid reservation suffice on the sparse path,
-- even when the address would fail the whole-table lookup.
private def unmapped : Snapshot :=
  let b := snapshot (save input [(200, octets 8 (base+641))])
  { b with area := { b.area with vaddr := scalar (base+641) } }
#guard (Mixed.forecast unmapped [update [odd]]).1.map summary ==
  [("written", [264, 280, 384, 216, 248])]

private def failed := { update [packable] with
  settings := { (update []).settings with refills := refusedSlots, template := true } }
#guard results missing [failed, update [packable]] == [("plan", []), ("packed", [576, 264, 280, 512])]

-- X129–X132. The watched site is inside a contiguous load segment.
-- Bias one wraps the all-ones addend. Only a packed suffix overwrites it.
private def negative : Rela := { packable with addend := odd.addend }
private def symbolic : Rela := { packable with sym := 1#u32 }
private def watched (room : Nat) (batches : List (List Rela)) :=
  let b := (snapshot input).packed
  let layout := { b.layout with relr := { b.layout.relr with capacity := scalar room } }
  let after := (Replay.forecast { b with layout } (batches.map fun rs => (update rs).toRequest)).2
  (tableBytes after, loaded after (base+576) 576 1)

private def single := octets 8 (base+576)
#guard watched 8 [[packable, negative, symbolic]] == (single, 0)
#guard watched 8 [[negative, packable, symbolic]] == (single, 2^63 + 1)
#guard watched 8 [[negative, packable, negative]] == (single, 0)
#guard watched 8 [[packable, negative, negative]] == (single, 0)
#guard watched 7 [[negative]] == watched 7 []
#guard watched 8 [[negative], [packable, { packable with offset := scalar (base+584) }]] == (single, 0)
#guard watched 8 [[negative], [packable, { packable with offset := scalar (base+640) }]] == (single, 0)

-- Both application words fit in the final page. Their bitmap's next
-- cursor does not. The loader sees the committed word even though a
-- subsequent well-mapped request must roll back.
private def top := 2^64 - 32
private def high (a b : Rela) (again : Bool) :=
  let img := (snapshot input).packed
  let area : Area := ⟨scalar top, 576#u64, 16#u64, 16#u64⟩
  let layout := { img.layout with data := area }
  let rows := [{ a with offset := scalar top }, { b with offset := scalar top },
    { packable with offset := scalar (top+8) }]
  let retry := (update [{ packable with offset := scalar top }]).toRequest
  let steps := [(update rows).toRequest] ++ if again then [retry] else []
  let after := (Replay.forecast { img with layout } steps).2
  (tableBytes after, loaded after top 576 1)

#guard high packable negative false == (octets 8 top ++ octets 8 3, 0)
#guard high negative packable false == (octets 8 top ++ octets 8 3, 2^63 + 1)
#guard (readIncremental (high packable negative false).1).isNone
#guard high packable negative true == high packable negative false

-- A padded 32-bit placement commits. An equal-sized table still has
-- to retry if some other section moves. Its candidate value is ignored.
private def stream32 :=
  let old : Placement := ⟨(Reader.pack [4096#u64]).deref, 32#u64, 8#u64, true⟩
  let next := { old with sites := (Reader.pack [4096#u64, 4100#u64]).deref, otherFit := false }
  let actions : List Attempts.Action := [.layout input old 4294967295#u64, .layout input next 123#u64]
  let result := Attempts.forecast .Four 4096 (⟨false, 0⟩, 0) actions
  (result.1, Published.expected 4 1 result.2.1)

#guard stream32 == ([(true, 8), (false, 8)], 0)

-- Start with a present but empty reservation, then reject a pair at
-- capacity and accept a duplicate update. The old size hint survives.
private def stream64 :=
  let empty : Placement := ⟨(Reader.pack []).deref, 512#u64, 0#u64, true⟩
  let b := (snapshot input).packed
  let area := { b.layout.relr with capacity := 8#u64 }
  let image := { b with layout := { b.layout with relr := area } }
  let attempt := fun rs => Attempts.Action.edit image (update rs).toRequest 576
  let value : Std.U64 := scalar (field input 576 8)
  let pair := [packable, { packable with offset := scalar (base+584) }]
  let actions : List Attempts.Action := [.layout input empty value, attempt pair, attempt [packable, negative, symbolic]]
  let result := Attempts.forecast .Eight (base+576) (⟨false, value.val⟩, 16) actions
  (result.1, Published.expected 8 1 result.2.1)

#guard stream64 == ([(true, 0), (false, 0), (true, 0)], 0)

end Relr.Extracted.Mixed.Tests
