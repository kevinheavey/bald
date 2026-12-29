import DriverProductionObserveCalls
import DriverWriterSeparation

/-! The static PC32 writer on the final layout. Only the projection of
the returned stores is needed here. In particular neither disjointness
nor equality of the final bytes can justify a dropped out-of-range write. -/
namespace DriverStoreBounds
open LinkRoutes DriverWriters DriverWriters.Separation
open LinkReference.Equivalence.DriverProductionObserve

/-- One copied share followed by its relative Apply edits. In
DriverProductionPublish.contribution these are the source slice bytes and
the pieces of Apply.Stores.puts. Keep every overwrite in issue order. -/
structure Share where
  start : Nat
  source : ByteArray
  edits : Pieces

def Share.trace (j : Share) : Stores :=
  emit j.start j.source.data.toList ++
    (stores j.edits).map fun x => (j.start + x.1,x.2)

/-- For a single PC32 field use the section-relative relocation offset
and share base, as in DriverProductionPublish.pc32. The subtraction
cannot saturate a relocation preceding this share to offset zero. -/
theorem Share.pc32 {j : Share} {base off : Nat} {field : ByteArray}
    (edit : j.edits = [(off - base,field)]) (width : field.size = 4)
    (lo : base ≤ off) (hi : off + 4 ≤ base + j.source.size) :
    ∃ out, CoreLink.Patch.puts j.source j.edits = .ok out := by
  have room : off - base + field.size ≤ j.source.size := by omega
  have one : CoreLink.Patch.put j.source (off - base) field =
      .ok (field.copySlice 0 j.source (off - base) field.size) := ite_eq_left room
  rw [edit]
  exact ⟨field.copySlice 0 j.source (off - base) field.size,by
    simp only [CoreLink.Patch.puts,List.foldlM_cons,one] <;> rfl⟩

theorem Share.interval {j : Share} {out : ByteArray}
    (ok : CoreLink.Patch.puts j.source j.edits = .ok out) {x} (hit : x ∈ j.trace) :
    j.start ≤ x.1 ∧ x.1 < j.start + j.source.size := by
  rcases List.mem_append.mp hit with copy | patch
  · simpa only [Array.length_toList,ByteArray.size] using emit_range copy
  · obtain ⟨y,m,rfl⟩ := List.mem_map.mp patch
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left ((puts ok).2 y m) _⟩

variable {T : Types} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {b : T.Binding} {f : T.Shape} {a : T.Addresses}

/-- Match the reached writer returns to the pieces of the same layout.
The table split is computed from file_data_end. Empty symbol and string
tables are allowed for stripped output. -/
structure Evidence (w : Writers c x us b f a) where
  plan : Plan
  unloaded : Nat
  tail : Tail
  shares : List Share
  notes : Pieces
  elf : ByteArray
  phdr : ByteArray
  layout : DriverExtent.Checked plan.image plan.rooms
  split : plan.base = DriverExtent.base plan.image (tail.extra unloaded)
  extent : c.extent x us b (c.sections f) a =
    DriverExtent.extent plan.image (tail.extra unloaded)
  copies : Placed plan unloaded .inputs (shares.map fun j => (j.start,j.source))
  applied : ∀ j ∈ shares, ∃ out, CoreLink.Patch.puts j.source j.edits = .ok out
  placed : Placed plan unloaded .notes notes
  eh : elf.size = 64
  ph : phdr.size = plan.image.table.2
  inputs : w.one.inputs = shares.flatMap Share.trace
  note : w.one.notes = stores notes
  tables : w.four = stores (tail.pieces plan.base)
  headers : w.five = stores [(0,elf),(64,phdr)]

variable {w : Writers c x us b f a}

private theorem piece {p : Plan} {u n : Nat} {t : Tail} {g ps q}
    (size : DriverExtent.Bounds p.image p.rooms (t.extra u) n)
    (placed : Placed p u g ps) (mem : q ∈ ps) : q.1 + q.2.size ≤ n := by
  rcases placed q mem with ⟨r,z,m,init,_,_,hi⟩ | ⟨_,_,hi⟩
  · have := size.roomsFit r z m init
    have := DriverExtent.fits_iff.mp size.unloaded
    omega
  · exact Nat.le_trans hi (DriverExtent.fits_iff.mp size.unloaded)

/-- The size is selected by Writers.extent, independently of mapping
capacity. No Plan.Facts.fits, trace replay or schedule premise. -/
theorem bounded (e : Evidence w) (staticImage : w.two = []) (noFrames : w.three = []) :
    DriverFreshZeros.Bounded w.size
      [w.one.inputs,w.two,w.three,w.one.notes,w.four,w.five] := by
  have size := DriverExtent.bounds e.layout (e.extent.symm.trans w.extent)
  have tail := e.tail.inside (base := e.plan.base) (n := w.size) (unloaded := e.unloaded)
    (by rw [e.split]; exact size.exactSize)
  have front : Plan.Inside 0 (64 + e.plan.image.table.2) [(0,e.elf),(64,e.phdr)] := by
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · simp [e.eh]
    · obtain rfl := List.mem_singleton.mp m
      simp [e.ph]
  rw [staticImage,noFrames,e.inputs,e.note,e.tables,e.headers]
  intro job mem x hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨j,m,h⟩ := List.mem_flatMap.mp hit
    obtain ⟨out,ok⟩ := e.applied j m
    exact Nat.lt_of_lt_of_le (Share.interval ok h).2
      (piece size e.copies (List.mem_map_of_mem m))
  · contradiction
  · contradiction
  · obtain ⟨q,m,_,hi⟩ := range hit
    exact Nat.lt_of_lt_of_le hi (piece size e.placed m)
  · exact (tail.bounds hit).2
  · exact Nat.lt_of_lt_of_le (front.bounds hit).2 (by
      simpa using DriverExtent.fits_iff.mp size.headers)

#print axioms Share.pc32
#print axioms Share.interval
#print axioms bounded
end DriverStoreBounds
