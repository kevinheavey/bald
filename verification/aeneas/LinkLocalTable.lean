import LinkLocalRead
import LinkNativeSections
import LinkBatchLookup

/-! Reconstruct the local inputs from the ELF symbol table and the
packed section map. Each file occupies position zero in its temporary
view. Section indices are shared across files. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types
open LinkPlan LinkObjects LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private structure Unused where
  object : ObjectFile
  layout : LocalLayout
  output : OutputSection

private def empty : Unused := by
  repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!

private def read (b : ByteArray) (f : FileInfo) (i : Nat) : bald_elf_abi.Sym :=
  match (Binding.rowAt b f i).match with
  | .ok (some (s,_)) => symbol s
  | _ => ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩

def source (b : ByteArray) (f : FileInfo) : ObjectFile :=
  { empty.object with
    elf32 := false
    shndx_ext := Binding.extra b f
    symbols := .from ((List.range (Batch.count f)).map (read b f)) (by simp [Batch.count]) }

def sectionCount (f : FileInfo) := min 0xffffffff f.sections.size

def tabulate {α} (f : FileInfo) (g : Nat → α) : Slice α :=
  .from ((List.range (sectionCount f)).map g) (by
    simp only [List.length_map,List.length_range]
    exact Nat.le_trans (Nat.min_le_left ..) (by scalar_tac))

def placement (t : Native.SectionMap) (l : Layout) (idx i : Nat) : Locals.bald_layout_placement.Placement :=
  let e := t.entry l idx i
  ⟨Native.encode e.output,scalar e.offset⟩

private def output (addr : Nat) : OutputSection :=
  { empty.output with addr := scalar addr }

private def sections (t : Native.SectionMap) : Slice OutputSection :=
  .from (t.addresses.map output) (by
    rw [List.length_map]
    exact (Native.width t).trans (by scalar_tac))

def layoutFor (t : Native.SectionMap) (l : Layout) (idx : Nat) (f : FileInfo) : LocalLayout :=
  { empty.layout with
    placements := ⟨1,.cons (Locals.bald_layout_placement.Placements.pack (tabulate f (placement t l idx))) .nil,by scalar_tac⟩
    outsecs := sections t }

variable {idx i : Nat} {f : FileInfo} {b : ByteArray} {l : Layout}

theorem loaded {s : Binding.Sym} {key : Binding.Bytes}
    (readAt : Binding.Reads b f i s key) (valid : i < Batch.count f) :
    (source b f).symbols.val[i]? = some (symbol s) := by
  simp [source, valid, read, readAt.rowAt_ok]

theorem atPos {α} (g : Nat → α) (valid : i < sectionCount f) :
    (tabulate f g).val[i]? = some (g i) := by
  simp [tabulate, valid]

theorem output_at {t : Native.SectionMap} (map : t.Valid l) (idx i : Nat) (f : FileInfo) :
    let p := placement t l idx i
    2 < p.out_sec.val ∧ ∃ o, (layoutFor t l idx f).outsecs.val[(~~~ p.out_sec).val]? = some o ∧
      ((atId l (i + LinkIndex.stride * idx)).address < 2^64 →
        o.addr.val + p.offset.val = (atId l (i + LinkIndex.stride * idx)).address) := by
  obtain ⟨addr,read,total⟩ := Native.lookup map idx i
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  have limit := Native.width t
  obtain ⟨live,decoded⟩ := Native.encode_ok (Nat.lt_trans bound (show t.addresses.length < 0xfffffffd by omega))
  refine ⟨live,output addr,?_,?_⟩
  · change (sections t).val[(~~~ (Native.encode (t.entry l idx i).output)).val]? = _
    rw [decoded]
    simp [sections,read]
  · intro small
    have fit : (t.entry l idx i).offset < 2^64 := by omega
    simp [output,placement,Batch.scalar64 fit,Batch.scalar64 (show addr < 2^64 by omega),total]

theorem placed {t : Native.SectionMap} (map : t.Valid l)
    (inside : i < f.sections.size) (lim : f.sections.size < 2^32)
    (small : (atId l (i + LinkIndex.stride * idx)).address < 2^64) :
    Placed (layoutFor t l idx f) 0#usize i (atId l (i + LinkIndex.stride * idx)).address := by
  have valid : i < sectionCount f := by unfold sectionCount; omega
  obtain ⟨live,out,read,addr⟩ := output_at map idx i f
  exact ⟨_,placement t l idx i,out,rfl,atPos (placement t l idx) valid,live,read,addr small⟩

end LinkReference.LocalValue
