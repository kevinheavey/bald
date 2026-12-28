import ReaderJoin79
import ObjectWitness

/-! A witness for the joint foreign-call assumptions. ObjectModel leaves
e_flags free. Complete just that field of each successful ELF header cast,
retaining its other fields, the whole-slice test and all failure paths. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.ReaderJoin79.Model
open Stub (field unsigned)
open bald_elf_abi (Ehdr)
open ParseReturns (Returns)
open Sample (recEhdr triedOf pick Same)
set_option maxRecDepth 8192

private noncomputable def fill (s : Slice Std.U8) (t : Slice Ehdr) : Slice Ehdr :=
  .from (t.val.mapIdx fun i h =>
    { h with e_flags := (Sample.word (ty := .U32) (field s.val (i*64) 64) 48 4 rfl).choose })
    (by rw [List.length_mapIdx]; exact t.property)

private theorem filled {s : Slice Std.U8} {t : Slice Ehdr}
    (rows : Rows 64 EhdrOf s.val t.val) :
    Rows 64 (fun l h => EhdrOf l h ∧ h.e_flags.val = unsigned (field l 48 4)) s.val (fill s t).val := by
  simp only [fill,Slice.from_val]
  refine ⟨by rw [List.length_mapIdx]; exact rows.1,?_⟩
  intro i h at_
  rw [List.getElem?_mapIdx,Option.map_eq_some_iff] at at_
  obtain ⟨x,here,rfl⟩ := at_
  have old := rows.2 i x here
  exact ⟨⟨old.ident,old.kind,old.machine⟩,(Sample.word (ty := .U32) _ 48 4 rfl).choose_spec⟩

open Classical in
private noncomputable def complete {A T : Type} (s : Slice A) (t : Slice T) : Slice T :=
  if a : A = Std.U8 then
    if b : T = Ehdr then
      cast (congrArg Slice b.symm) (fill (cast (congrArg Slice a) s) (cast (congrArg Slice b) t))
    else t
  else t

private theorem complete_header (s : Slice Std.U8) (t : Slice Ehdr) : complete s t = fill s t := by
  simp [complete]

private noncomputable def tried {A T : Type} (tag : String) (s : Slice A) :
    Result (core.result.Result (Slice T) bytemuck.PodCastError) :=
  if tag = recEhdr.tag then do
    let r ← triedOf (T := T) tag s
    match r with
    | .Ok t => ok (.Ok (complete s t))
    | .Err e => ok (.Err e)
  else triedOf tag s

private noncomputable def casted {A T : Type} (tag : String) (s : Slice A) : Result (Slice T) :=
  if tag = recEhdr.tag then do
    let t ← pick (Same (T := T) tag s)
    ok (complete s t)
  else pick (Same tag s)

/-- A separate instance for this decoder, with the same foreign types. -/
def World := Sample.World
scoped instance : Foreign World := (inferInstance : Foreign Sample.World)

noncomputable scoped instance : Calls World :=
  { (inferInstance : Calls Sample.World) with
    function52 := fun _ pattern s => tried pattern.zeroableZeroableInst.tag s
    function53 := fun _ pattern s => casted pattern.zeroableZeroableInst.tag s }

private theorem header {R : List Std.U8 → Ehdr → Prop}
    (project : ∀ l h, EhdrOf l h → h.e_flags.val = unsigned (field l 48 4) → R l h) :
    Casts World bald_elf_abi.Ehdr.Insts.BytemuckPodPod 64 R := by
  have lift {s : Slice Std.U8} {t : Slice Ehdr} (rows : Rows 64 EhdrOf s.val t.val) :
      Rows 64 R s.val (complete s t).val := by
    rw [complete_header]
    have both := filled (s := s) (t := t) rows
    exact ⟨both.1,fun i x at_ => (both.2 i x at_).elim (project _ _)⟩
  obtain ⟨⟨size,tryLaw,castLaw⟩,_,_,_⟩ := Sample.layouts
  refine ⟨size,?_,?_⟩
  · intro s t h
    change tried recEhdr.tag s = _ at h
    rw [tried,ite_eq_left rfl] at h
    obtain ⟨r,run⟩ := Sample.tried_returns (tag := recEhdr.tag) (T := Ehdr) s
    rw [run,bind_ok] at h
    cases r with
    | Err => cases ParseRun.same h
    | Ok x =>
      cases ParseRun.same h
      exact lift (s := s) (t := x) (tryLaw s x run)
  · intro s t h
    change casted recEhdr.tag s = _ at h
    rw [casted,ite_eq_left rfl] at h
    peel h with x run
    cases ParseRun.same h
    exact lift (s := s) (t := x) (castLaw s x run)

theorem flags : ReaderFlags.FlagCast World := header fun _ _ _ eq => eq

theorem layouts : Layouts World where
  ehdr := header fun _ _ old _ => old
  shdr := by obtain ⟨_,⟨s,t,c⟩,_,_⟩ := Sample.layouts; exact ⟨s,t,c⟩
  sym := by obtain ⟨_,_,⟨s,t,c⟩,_⟩ := Sample.layouts; exact ⟨s,t,c⟩
  word := by obtain ⟨_,_,_,⟨s,t,c⟩⟩ := Sample.layouts; exact ⟨s,t,c⟩

theorem quiet : Quiet World where
  bald_input_name_NameHashContext_keys := Sample.quiet.bald_input_name_NameHashContext_keys
  bald_input_parse_groups_is_aligned := Sample.quiet.bald_input_parse_groups_is_aligned
  bald_input_parse_tables_advise_heap := Sample.quiet.bald_input_parse_tables_advise_heap
  byte_search := Sample.quiet.byte_search
  bald_input_parse_tables_SymbolRules_error := Sample.quiet.bald_input_parse_tables_SymbolRules_error
  bald_input_storage_native_names_LinkStorage_has_native_name := Sample.quiet.bald_input_storage_native_names_LinkStorage_has_native_name
  probe_hash := Sample.quiet.probe_hash
  lookup := Sample.quiet.lookup
  record := Sample.quiet.record
  classifier := Sample.quiet.classifier
  class_of := Sample.quiet.class_of
  address := Sample.quiet.address
  stream := Sample.quiet.stream
  relocation_threads := Sample.quiet.relocation_threads
  size_of := Sample.quiet.size_of
  try_cast {T} pod s := by
    let tag := (bytemuck.anybitpattern.AnyBitPattern.Blanket pod).zeroableZeroableInst.tag
    change Returns (tried (T := T) tag s)
    obtain ⟨r,eq⟩ := Sample.tried_returns (tag := tag) (T := T) s
    unfold tried
    rw [eq,bind_ok]
    split
    · cases r <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  cast {T} pod s whole := by
    let tag := (bytemuck.anybitpattern.AnyBitPattern.Blanket pod).zeroableZeroableInst.tag
    change Returns (casted (T := T) tag s)
    obtain ⟨r,eq⟩ := Sample.quiet.cast pod s whole
    change pick (Same (T := T) tag s) = ok r at eq
    unfold casted
    rw [eq,bind_ok]
    split <;> exact ⟨_,rfl⟩
  cast_ids := Sample.quiet.cast_ids
  cast_symbols := Sample.quiet.cast_symbols

theorem contracts (wide : System.Platform.numBits = 64) (par origin) :
    DriverReadJoin.Contracts (reader (σ := World) par Sample.storage origin) := by
  obtain ⟨whole,stream,expanded⟩ := Sample.blames wide
  obtain ⟨size,tried_,cast_⟩ := Sample.relas
  exact ⟨wide,rfl,layouts,⟨size,tried_,cast_⟩,
    Sample.ids,⟨whole,stream,expanded⟩⟩

#print axioms flags
#print axioms layouts
#print axioms quiet
#print axioms contracts
end LinkReference.Equivalence.ReaderJoin79.Model
