import DriverLoadedObjectsJoin

/-! Exercise both generated calls together. The original materializer is
unusable. The first and third files have identical origin and payload. -/
open Aeneas Aeneas.Std Result bald_input_materialize
namespace DriverLoadedObjects.Controls
open DriverEagerPopulation (Ordinary allLive prepareLoaded Fresh)
local instance : Foreign Unit := { SharedTypes.units Unit with type0 := Unit, type1 := Unit, type2 := Unit }
local instance : Calls Unit := ⟨fun _ => ok (), fun _ _ _ _ => fail .undef⟩

private def empty {α : Type} : Slice α := Slice.from [] (by simp)

private def file (rank : Std.U32) : bald_input_types.ObjectFile (σ := Unit) where
  «name» := toStr "lib.a(foo.o)"
  cache_record := none
  data := empty
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨5#u32,rank,11#u32⟩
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

private def batch := [file 7#u32,file 9#u32,file 7#u32]

private def calls : DriverEagerPopulation.Calls (File Unit) where
  select := fun xs => some { live := allLive xs }
  writeExtractionReports := fun live _ => some [live.length]
  commandLineOK := true
  traceReturns := fun xs live => xs.length == live.length
  materializePreIndexed := fun _ _ _ => none
  pre := true

theorem ordinary : Ordinary calls batch := by
  constructor
  · decide
  all_goals first | rfl | exact ⟨[],[3],rfl,rfl⟩

private def actual := production (files Unit) .alone () .Relocatable calls

theorem inhabited : Fresh actual batch := by
  refine ⟨?_,live (files Unit) .alone () .Relocatable (c := calls) ?_⟩
  · have h := ordinary
    cases h
    constructor <;> assumption
  · simp [batch]
    scalar_tac

theorem rejected :
    prepareLoaded calls batch = none ∧
    prepareLoaded { actual with lld := true } batch = none ∧
    prepareLoaded { actual with writeExtractionReports := fun _ _ => none } batch = none ∧
    recover (files Unit) batch batch [0,1] = none ∧
    recover (files Unit) batch batch [0,1,3] = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def observe (live : List Bool) : Option (List Nat × List Nat × List Nat × List Nat) := do
  let m ← actual.materializePreIndexed batch live actual.pre
  return (m.files.map (fun (f : File Unit) => f.origin.rank.val),m.fileIndices,m.dsos,m.dsoIndices)

#guard observe [true,true,true] == some ([7,9,7],[0,1,2],[],[])
#guard observe [true,false,true] == some ([7,7],[0,2],[],[])

open DriverPrepareLoaded

private def dispatch (kind : OutputKind) (raw : List (RawInput (File Unit))) :
    Option (List Nat × List Nat × Unclaimed) := do
  let f : Frame Unit := ⟨(),(),(),(),(),(),(),(),false,kind⟩
  let d := prepare_link_expanded f raw
  let result := response (files Unit) (fun _ => .alone) (fun _ => ()) d
  let prepared := consume (files Unit) (fun _ => .alone) (fun _ => ()) f calls batch (some [42]) result
  let p ← atJoin d result prepared
  return (p.rest.files.map (fun (a : File Unit) => a.origin.rank.val),p.rest.fileIndices,p.unclaimed_ir)

#guard dispatch .Executable (batch.map .Object) == some ([7,9,7],[0,1,2],none)
#guard dispatch .Relocatable (batch.map .Object) == some ([7,9,7],[0,1,2],none)
#guard dispatch .Executable (batch.map .Lto) == none
#guard dispatch .Executable (batch.map .Dso) == none

#print axioms ordinary
#print axioms inhabited
#print axioms rejected
end DriverLoadedObjects.Controls
