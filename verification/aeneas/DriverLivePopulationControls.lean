import DriverLivePopulationIntake
import SystemExampleReadSecond

/-! A nonempty instantiation of the generated calls on the two real
buffers. Only fields observed at this cut are populated. Reader success
below is for the reference reader, not a claim that the Rust parser
produces the placeholder section and symbol tables. -/
namespace DriverLivePopulation.Controls
open Aeneas Aeneas.Std Result bald_input_materialize
open LinkReference.Equivalence.DriverPositiveExample
open DriverEagerPopulation (prepareLoaded)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance : Foreign Unit := { SharedTypes.units Unit with type0 := Unit, type1 := Unit, type2 := Unit }
local instance : Calls Unit := ⟨fun _ => ok (), fun _ _ _ _ => fail .undef⟩

private def empty {α : Type} : Slice α := Slice.from [] (by simp)

private def data (d : ByteArray) (h : d.size ≤ Usize.max) : Slice Std.U8 :=
  Slice.from (d.data.toList.map fun b => ⟨b.toBitVec⟩) (by rw [List.length_map,Array.length_toList]; exact h)

private def file (path : Str) (rank : Std.U32) (d : Slice Std.U8) :
    bald_input_types.ObjectFile (σ := Unit) where
  «name» := path
  cache_record := none
  data := d
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨0#u32,rank,0#u32⟩
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := empty
  shstrtab := empty
  symbols := empty
  strtab := empty
  shndx_ext := empty
  first_global := 0#usize
  local_frames := none
  relas := ⟨empty,empty,false,empty⟩
  lazy_relas := empty
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := empty
  comdat_order := empty
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := empty
  gsym_meta := empty
  sec_name_lens := empty
  sec_class := empty
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := empty
  version_codes := empty
  place_hints := empty
  decompressed := none

private def v := DriverLoadedObjects.files Unit
private def a := file (toStr "a.o") 0#u32 (data PC.first (by
  rw [← PC.one_is,PC.one_size]; scalar_tac))
private def b := file (toStr "b.o") 1#u32 (data LinkShared.second (by
  rw [← LinkShared.Run.two_is,LinkShared.Run.two_size]; scalar_tac))
private def flags : DriverQuietReports.Flags := { entry := some "_start" }
private def n : Names := ⟨[],[],by scalar_tac⟩
private def par := bald_par.Par.alone
private noncomputable def run := calls v par () n flags

private theorem back (path : Str) (rank : Std.U32) (d : ByteArray) (h : d.size ≤ Usize.max) :
    buffer v (file path rank (data d h)) = d := by
  change ByteArray.mk ((data d h).val.map fun x => x.val.toUInt8).toArray = d
  rw [data,Slice.from_val,List.map_map]
  have same : (fun x : UInt8 => (⟨x.toBitVec⟩ : Std.U8).val.toUInt8) = id := by
    funext x
    cases x
    simp [UScalar.val,UInt8.ofNat]
  simp only [Function.comp_def,same,List.map_id]

private theorem direct : Direct v [a,b] := by
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> exact .inl rfl

private theorem silent : DriverQuietReports.Quiet flags := by constructor <;> rfl

theorem witness :
    SystemLink.ObjectFile.read "a.o" PC.first = .ok PC.a ∧
    SystemLink.ObjectFile.read "b.o" LinkShared.second = .ok SystemExample.b ∧
    buffer v a = PC.first ∧ buffer v b = LinkShared.second ∧
    (files v [a,b]) = [.file a,.file b] ∧
    run.select [a,b] = some { live := [true,true], whyRecords := [] } ∧
    prepareLoaded run [a,b] = some ⟨[a,b],[0,1],[],[],none,[],none,[],none,[],none⟩ :=
  ⟨PC.read_a,SystemExample.read_b,back _ _ _ _,back _ _ _ _,rfl,
    picked v par () n direct (by scalar_tac),
    population v par () n silent direct (by scalar_tac)⟩

theorem reject_options :
    (calls v par () n {flags with whyExtract := some "why.txt"}).writeExtractionReports
      [true,true] [] = none ∧
    (calls v par () n {flags with traceSymbols := ["f"]}).traceReturns [a,b] [true,true] = false :=
  ⟨rfl,rfl⟩

/-- The unsupported I/O arm blocks the composed observation even
though the real selector still returns the same empty why vector. -/
theorem reject_why :
    prepareLoaded (calls v par () n {flags with whyExtract := some "why.txt"}) [a,b] = none := by
  have sel : (calls v par () n {flags with whyExtract := some "why.txt"}).select [a,b] =
      some { live := [true,true], whyRecords := [] } := picked v par () n direct (by scalar_tac)
  unfold prepareLoaded
  rw [sel]
  rfl

/-- Extraction-only names never escape as forced, including duplicates. -/
theorem keep_names :
    let roots : Names := ⟨[3,1,3],[2,3],by scalar_tac⟩
    prepareLoaded (calls v par () roots flags) [a,b] =
      some ⟨[a,b],[0,1],[],[],none,[],none,[3,1,3],none,[],none⟩ := by
  intro roots
  exact population v par () roots silent direct (by scalar_tac)

/-- A mask-only comparison would miss this swap. -/
theorem reject_swap :
    prepareLoaded run [b,a] ≠ prepareLoaded run [a,b] := by
  have swapped : Direct v [b,a] := by
    intro u mem
    exact direct u (by simpa [or_comm] using mem)
  have eq := population v par () n silent swapped (by scalar_tac)
  intro same
  have objects := congrArg DriverEagerPopulation.Prepared.files
    (Option.some.inj (eq.symm.trans (same.trans witness.2.2.2.2.2.2)))
  have different : (1 : Nat) = 0 := congrArg (fun f => f.origin.rank.val) (List.cons.inj objects).1
  contradiction

#print axioms witness
#print axioms reject_options
#print axioms reject_why
#print axioms keep_names
#print axioms reject_swap
end DriverLivePopulation.Controls
