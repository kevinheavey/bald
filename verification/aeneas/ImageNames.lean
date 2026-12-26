import LayoutLinkerNames
import LinkReferenceLldEdgeExamples

/-! The values that Bald gives names such as `_end`: which edge of the image each name
stands for, and when the reference accepts the edges. -/
open Aeneas Aeneas.Std Result bald_layout_linker_names
namespace ImageNames
open LinkObjects LinkPlan LinkReference
set_option maxRecDepth 4096

/-- The edge for a name of the reference. -/
def place (e : ImageEdges) (s : Boundaries.Symbol) : Std.U64 :=
  match s.kind with
  | .memoryEnd => e.end
  | .dataEnd => e.file_backed_end
  | .textEnd => e.exec_end
  | .bssStart => e.bss_start
  | .header => bif e.lld || s.name.bytes == LinkReserved.ascii "__ehdr_start" then core.option.Option.unwrap_or e.header 0#u64 else e.base
  | _ => 0#u64

private theorem compare {s : Slice Std.U8} {n : Std.Usize} (size : Slice.len s = n) (a : Std.Array Std.U8 n) :
    core.intrinsics.slice_prefix_mismatch s a.to_slice n =
      ok (if s.val.map (·.val) = a.val.map (·.val) then 0#i32 else 1#i32) := by
  have same : s.val.map (·.val) = a.val.map (·.val) ↔ s.val = a.val :=
    List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h)
  have len : s.val.length = n.val := by rw [← size]; simp
  unfold core.intrinsics.slice_prefix_mismatch
  simp [Slice.length,len,Array.val_to_slice,List.take_of_length_le len.le,List.take_of_length_le (le_of_eq a.property),same]

private theorem short {s : Slice Std.U8} (is : s.val.map (·.val) = LinkReserved.ascii "end") :
    Slice.index_usize s 0#usize = ok 101#u8 ∧ Slice.index_usize s 1#usize = ok 110#u8 ∧ Slice.index_usize s 2#usize = ok 100#u8 := by
  have : s.val = [101#u8,110#u8,100#u8] := List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h) |>.mp (is.trans (by decide))
  simp [Slice.index_usize,this]

/-- Each traditional name of the reference has its edge. -/
theorem value_exact (e : ImageEdges) {n : Slice Std.U8} {s : Boundaries.Symbol} (mem : s ∈ Boundaries.names)
    (is : n.val.map (·.val) = s.name.bytes) : ImageEdges.value e n = ok (some (place e s)) := by
  have size : (Slice.len n).val = s.name.bytes.length := by simpa using congrArg List.length is
  have at_ (k : Std.Usize) : Slice.len n = k ↔ s.name.bytes.length = k.val :=
    ⟨fun h => by rw [← size,h],fun h => UScalar.eq_of_val_eq (size.trans h)⟩
  unfold ImageEdges.value
  simp only [Boundaries.names,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (decide := true) only [at_,ite_true,ite_false,lift,bind_ok]
    first
    | (obtain ⟨a,b,c⟩ := short (is.trans (by decide))
       simp only [a,b,c,bind_ok]
       rfl)
    | (rw [compare ((at_ _).mpr (by decide)),is]
       simp (decide := true) only [ite_true,bind_ok]
       first | rfl | (cases h : e.lld <;> simp only [place,h] <;> decide +revert) | (cases h : e.lld <;> (unfold place; rw [h]; rfl)))
    | (rw [compare ((at_ _).mpr (by decide)),is]
       simp (decide := true) only [ite_false,bind_ok]
       rw [compare ((at_ _).mpr (by decide)),is]
       simp (decide := true) only [ite_true,bind_ok]
       first | rfl | (cases h : e.lld <;> simp only [place,h] <;> decide +revert) | (cases h : e.lld <;> (unfold place; rw [h]; rfl)))

/-- What the edges have to be. `prepare_globals` takes them from the output sections. -/
structure Edges (e : ImageEdges) (j : Job) (l : Layout) (ps : List Program) : Prop where
  code : Named.Past j l true e.exec_end.val ∧ e.exec_end.val ≤ Boundaries.value ps .textEnd
  data : Named.Divides j l ps e.file_backed_end.val ∧ e.file_backed_end.val ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  bss : Named.Divides j l ps e.bss_start.val ∧ e.bss_start.val ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  last : Named.Past j l false e.end.val ∧ e.end.val ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  /-- Names for the header are used only if a segment loads it. -/
  header : (EmptyArrays.headerLoad ps).isSome → e.base.val = Boundaries.value ps .header ∧
    ∃ h, e.header = some h ∧ h.val = Boundaries.value ps .header

/-- The untranslated preparation and by-name lookups must deliver the
four computed fields. The header is independent of those searches. -/
theorem lld_edges {j l ps image names} {head : Option Std.U64} {base text data bss last : Std.U64}
    (placed : LldEdges.Placed j l image) (ordinary : LldEdges.Ordinary j ps image names)
    (prepared : LldEdges.values image names = ⟨text.val,data.val,bss.val,last.val⟩)
    (header : (EmptyArrays.headerLoad ps).isSome → base.val = Boundaries.value ps .header ∧
      ∃ h, head = some h ∧ h.val = Boundaries.value ps .header) :
    Edges ⟨head,base,text,data,bss,last,true⟩ j l ps := by
  have h := LldEdges.edges placed ordinary
  rw [prepared] at h
  exact ⟨h.code,h.data,h.bss,h.last,header⟩

open LldEdges.Examples in
theorem lld_gap :
    Edges ⟨some 0x200000#u64,0x200000#u64,0x201179#u64,0x20217c#u64,0x202200#u64,0x202205#u64,true⟩
      full places loads := by
  exact lld_edges placed ordinary rfl (fun _ => ⟨rfl,_,rfl,rfl⟩)

/-- With such edges, each name serves its purpose. -/
theorem serves {e : ImageEdges} {j l ps} (edges : Edges e j l ps) {s : Boundaries.Symbol} (mem : s ∈ Boundaries.names)
    (used : Boundaries.defined ps s = true) : Named.Serves j l ps s.kind (place e s).val := by
  have kinds : s.kind = .header ∨ s.kind = .textEnd ∨ s.kind = .dataEnd ∨ s.kind = .bssStart ∨ s.kind = .memoryEnd := by
    simp only [Boundaries.names,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) |
        exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr rfl)))
  unfold place Named.Serves
  rcases kinds with k | k | k | k | k <;> simp only [k]
  · unfold Boundaries.defined at used
    simp only [k] at used
    obtain ⟨base,h,some_,at_⟩ := edges.header used
    cases e.lld || s.name.bytes == LinkReserved.ascii "__ehdr_start"
    · exact base
    · rw [some_]; exact at_
  · exact .inr edges.code
  · exact edges.data
  · exact edges.bss
  · exact ⟨.inr edges.last.1,edges.last.2⟩

#print axioms value_exact
#print axioms serves
#print axioms lld_edges
#print axioms lld_gap
end ImageNames
