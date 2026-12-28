import DriverRefusalTablesFiles
import DriverRefusalTablesSlots
import DriverRefusalReturns

/-! GNU header guards. Non-allocated sections on this pair have structural
types. is_stripped returns before calling section_disposition on them. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalTables
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive
open bald_input_types (ObjectFile)
open DriverProductionRefusal DriverRefusalRows DriverRefusalReturns
open DriverRefusalJoined (Seen)
open DriverReadJoin (Reader)
open DriverGnuDomain.MissingPair (first)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def classes (f : Relr.Elf.Objects.FileInfo) : Bool :=
  f.sections.toList.all fun s => s.flags == 3 || s.flags == 6 ||
    [0,2,3,4].contains s.kind

private theorem providerClasses : classes LinkShared.info₂ = true := by
  have h : (Relr.Elf.Objects.readInfoAs 8 1 LinkShared.second).toOption.map classes =
      some true := by kernel_rfl
  rw [LinkShared.read₂.1] at h
  exact Option.some.inj h

variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {r : Reader ρ α} {j : Job σ} {p : BaldStage.Program α} {a : Access σ}

/-- The external Option predicate is the standard function-item adapter,
for arbitrary argument type and callback, including failing callbacks. -/
def Adapter (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ T : Type, (P.Insts.CoreOpsFunctionFnMutTupleShared0OptionBool (σ := σ) T).call_mut =
    (BuiltinFnMut (Option T) Bool).call_mut

theorem mask (law : Adapter σ) : MaskCall σ := by
  intro x
  rw [law]
  simp [BuiltinFnMut,core.option.Option.is_some]

theorem other (parsed : ParsedFiles r p.files) (copy : Handoff r a p j)
    (k : Nat) o (here : j.args.files.val[k]? = some o) (sec : Std.Usize)
    (inside : sec.val < o.sections.val.length) (away : k ≠ 0 ∨ sec.val ≠ 1) :
    (∃ result, ObjectFile.relas_for o sec = ok result) ∧
      DriverRefusalRows.rows a.toIteratorLaws o sec.val = [] := by
  obtain ⟨u,atU,_,_,_,secs⟩ := copy.same.slot _ _ here
  obtain ⟨raw,stamp,_,empty,_⟩ := parsed _ _ atU
  have bridge := copy.foreign k raw o (atU.trans (congrArg some stamp)) here
  rw [← secs,List.length_map] at inside
  have run := bridge.lookup _ _ (empty sec inside away)
  exact ⟨⟨_,run⟩,(looked a.toIteratorLaws run).trans ((convert_rows a _).trans rfl)⟩

theorem names (parsed : ParsedFiles r p.files) (copy : Handoff r a p j)
    {o} (mem : o ∈ j.args.files.val) {h} (atH : h ∈ o.sections.val) :
    ∃ s, ObjectFile.section_name o h = ok s ∧
      bald_input_storage.LinkStorage.lld_input_validation o.storage = ok false ∧
      bald_section_class.is_eh_frame (σ := σ) s false = ok false := by
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,atU,_,_,_,secs⟩ := copy.same.slot _ _ here
  obtain ⟨raw,stamp,valid,_,spell⟩ := parsed _ _ atU
  have bridge := copy.foreign k raw o (atU.trans (congrArg some stamp)) here
  have mapped := atH
  rw [← secs,List.mem_map] at mapped
  obtain ⟨sh,memSh,rfl⟩ := mapped
  obtain ⟨s,spelled,ordinary⟩ := spell sh memSh
  exact ⟨s,bridge.names _ atH s spelled,bridge.validation.trans valid,(a.classify s false).trans ordinary⟩

omit [Calls σ] in
private theorem classOf (seen : Seen r p.files) (same : Projection p j)
    {o} (mem : o ∈ j.args.files.val) {h} (atH : h ∈ o.sections.val) :
    h.sh_flags = 3#u64 ∨ h.sh_flags = 6#u64 ∨ h.sh_type.val ∈ [0,2,3,4] := by
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,atU,_,_,_,secs⟩ := same.slot _ _ here
  rw [← secs,List.mem_map] at atH
  obtain ⟨sh,memSh,rfl⟩ := atH
  obtain ⟨x,y,both,⟨src⟩,provider⟩ := seen
  have input : ∃ f b, BaldStage.Reads u b f ∧ classes f = true := by
    have member := List.mem_of_getElem? atU
    rw [both] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨_,_,src.read,by decide⟩
    · exact ⟨_,_,provider,providerClasses⟩
  obtain ⟨f,b,read,checked⟩ := input
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp memSh
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨len,get⟩ := List.forall₂_iff_get.mp read.sections
  have lt' := len ▸ lt
  have row := get i lt lt'
  simp only [List.get_eq_getElem,eq] at row
  have cl := List.all_eq_true.mp checked _ (List.getElem_mem lt')
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,← row.flags,← row.kind] at cl
  rcases cl with (three | six) | struc
  · exact .inl (UScalar.eq_of_val_eq three)
  · exact .inr (.inl (UScalar.eq_of_val_eq six))
  · exact .inr (.inr struc)

/-- Only four outcomes of the foreign type test are needed. -/
def Structural (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ t : Std.U32, t.val ∈ [0,2,3,4] →
    bald_layout_bin_names.name_irrelevant_type (σ := σ) t = ok true

theorem guards (seen : Seen r p.files) (parsed : ParsedFiles r p.files)
    (copy : Handoff r a p j) (structural : Structural σ)
    {inputs : Inputs (σ := σ)} (gnu : inputs.ld_lld = false)
    {o} (mem : o ∈ j.args.files.val) {sec : Std.Usize} {h}
    (atH : o.sections.val[sec.val]? = some h) :
    is_eh_frame o sec = ok false ∧ ∃ b, is_unallocated inputs none o sec = ok b := by
  have member := List.mem_of_getElem? atH
  obtain ⟨s,named,valid,plain⟩ := names parsed copy mem member
  refine ⟨by simp [is_eh_frame,indexed atH,named,ObjectFile.is_eh_frame,valid,plain],?_⟩
  have alloc := a.alloc.trans bald_input_parse.loads_flag
  have exclude : bald_elf_types.SHF_EXCLUDE (σ := σ) = ok 0x80000000#u64 := by
    rw [a.exclude]; unfold bald_input_parse.bald_elf_types.SHF_EXCLUDE; rfl
  simp only [is_unallocated,indexed atH,exclude,alloc,lift,bind_ok,gnu,Bool.false_eq_true,ite_false]
  rcases classOf seen copy.same mem member with flags | flags | kind
  · rw [flags];exact ⟨false,rfl⟩
  · rw [flags];exact ⟨false,rfl⟩
  have skip : is_stripped inputs o sec = ok false := by
    simp [is_stripped,indexed atH,structural _ kind]
  split
  · exact ⟨_,rfl⟩
  · split
    · rw [skip,bind_ok];exact ⟨false,rfl⟩
    · exact ⟨_,rfl⟩

#print axioms mask
#print axioms other
#print axioms names
#print axioms guards
end LinkReference.Equivalence.DriverRefusalTables
