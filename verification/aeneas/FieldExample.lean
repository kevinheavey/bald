import FieldHome
import FieldLanded
import FieldMeant
import ByName

/-! **A section of an import library in an x64 program**, for which all that [FieldLanded](FieldLanded.lean) assumes holds: four bytes with the address of a label
behind them, as `.idata$5` has. The label is at 4 in the section, and the field already holds 8. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open PeLink PeLink.Meaning
open LinkBytes (bytes)
namespace FieldExample
-- Each step below is needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

by_name Foreign Unit where
  | bald_coff_index.symbols.Symbols := List bald_coff_types.Symbol
  | bald_pe_placements.Placements := List bald_pe_write_plan.Placement
  | bald_pe_names.names.NameMap := fun V => List Std.U8 → Option V
  | bstr.bstring.BString := Slice Std.U8
  else by intros; exact Unit

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

/-- A relocation of type ADDR32NB to symbol 0. -/
def reloc : bald_coff_types.Reloc := ⟨0#u32,0#u32,3#u16⟩
def header : bald_coff_types.SectionHeader := by blank
def data : Slice Std.U8 := slice [8#u8,0#u8,0#u8,0#u8]

by_name bald_pe_image_relocations.Calls Unit where
  | bald_coff.CoffObject.symbol_name := fun _ _ => ok (slice [108#u8])
  | bald_coff.CoffObject.section_data := fun _ _ => ok data
  | bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref := fun _ => ok (slice [header])
  | bald_coff_index.symbols.Symbols.get := fun (l : List bald_coff_types.Symbol) i => ok l[i.val]?
  | bald_pe_placements.Placements.get := fun (l : List bald_pe_write_plan.Placement) i => ok l[i.val]?
  | bald_pe_names.names.NameMap.get := fun _ m n => ok (m n.val)
  | std.collections.hash.set.HashSet.is_empty := fun s => ok s.keys.isEmpty
  | P.Insts.CoreOpsFunctionFnOnceTupleShared0PlacementBool.call_once := fun f p => f p
  | bald_pe_write_plan.Def.Insts.CoreCloneClone.clone := fun d => ok d
  | P.Insts.CoreOpsFunctionFnOnceTupleNonZeroT.call_once := fun _ f x => f x
  | relocations.Decide.without_target := fun _ _ => ok none
  | bald_pe_pseudo_reloc.Table.apply_narrow_address := fun _ _ _ _ _ => fail .panic
  else by intros; first | (refine ok ?_; blank) | exact fail .panic

/-- Section 0 is at 4 of an output section at 4096 in memory and at 8 in the file. -/
def place : bald_pe_write_plan.Placement := ⟨0#u32,0#u32,4#u64,.Retained,false,false⟩
def output_ : bald_pe_write_plan.OutSec :=
  let s : bald_pe_write_plan.OutSec := by blank
  let one : core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner := ⟨⟨1#u16,by decide⟩⟩
  {s with rva := 4096#u64, file_off := 8#u64, has_raw := true, number := some one}

def label : bald_coff_types.Symbol := ⟨Array.make 8#usize [108#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8],0#u32,4#u32,1#i32,0#u16,3#u8,0#u8⟩
def object : bald_coff.CoffObject :=
  let o : bald_coff.CoffObject := by blank
  {o with symbols := [label], header := {o.header with machine := 0x8664#u16}}

def inputs : relocations.RelocationInputs :=
  let i : relocations.RelocationInputs := by blank
  {i with
    opts := {i.opts with image_base := 0x400000#u64}
    prepared := {i.prepared with
      outsecs := .from [output_] (by simp; scalar_tac)
      placements := .from [([place] : List bald_pe_write_plan.Placement)] (by simp; scalar_tac)
      comdats := .from [alloc.vec.Vec.new _] (by simp; scalar_tac)}}

def job : relocations.SectionJob := ⟨⟨0#u32,0#u32⟩,⟨12#usize,16#usize⟩,4100#u64⟩

/-! The numbers of a machine word don't compute by themselves, since they may have 32 bits. -/

theorem start : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from 12#u64 = ok (.Ok 12#usize) := by
  obtain ⟨r,go,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec 12#u64)
  obtain ⟨v,rfl,is⟩ := yes (by simp; scalar_tac)
  have : v = 12#usize := UScalar.eq_of_val_eq (by simpa using is)
  rw [go,this]

theorem stop : Std.Usize.checked_add 12#usize (Slice.len data) = some 16#usize := by
  have spec := Std.Usize.checked_add_bv_spec 12#usize (Slice.len data)
  have four : (Slice.len data).val = 4 := by simp [data,slice]
  cases e : Std.Usize.checked_add 12#usize (Slice.len data) with
  | none => rw [e] at spec; simp only at spec; scalar_tac
  | some m =>
    rw [e] at spec
    have : m = 16#usize := UScalar.eq_of_val_eq (by rw [spec.2.1,four]; rfl)
    rw [this]

theorem kept_ : bald_pe_write_plan.Placement.dropped place = ok false := by
  simp [bald_pe_write_plan.Placement.dropped,place,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq]

theorem input_ : bald_pe_write_types.InputSectionRef.from_indices_unchecked 0#usize 0#usize = ok ⟨0#u32,0#u32⟩ := by
  have a : UScalar.cast .U32 0#usize = 0#u32 := UScalar.eq_of_val_eq (by simp)
  simp [bald_pe_write_types.InputSectionRef.from_indices_unchecked,bald_pe_write_types.ObjectId.from_usize_unchecked,bald_pe_write_types.InputSectionId.from_usize_unchecked,
    bald_pe_write_types.InputSectionRef.new,lift,massert,a]

/-- Bald puts the section at 12 in a file of 16 bytes. -/
theorem placed : relocations.section_job 0#usize 0#usize object place inputs.prepared 16#usize = ok (.Ok (some job)) := by
  have c1 : Std.U64.checked_add 8#u64 4#u64 = some 12#u64 := by with_unfolding_all rfl
  have c5 : Std.U64.checked_add 4096#u64 4#u64 = some 4100#u64 := by with_unfolding_all rfl
  have d : bald_pe_write_plan.Placement.dropped place = ok false := kept_
  have e1 : bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok (slice [header]) := by with_unfolding_all rfl
  have e2 (r) : bald_coff.CoffObject.section_data object r = ok data := by with_unfolding_all rfl
  have e3 : data.val = [8#u8,0#u8,0#u8,0#u8] := rfl
  have e4 : inputs.prepared.outsecs.val = [output_] := rfl
  have e5 : output_.has_raw = true ∧ output_.file_off = 8#u64 ∧ output_.rva = 4096#u64 := ⟨rfl,rfl,rfl⟩
  have e6 : place.folded = false ∧ place.off = 4#u64 ∧ place.out = 0#u32 := ⟨rfl,rfl,rfl⟩
  unfold relocations.section_job
  simp [d,e1,e2,e3,e4,e5,e6,lift,core.option.Option.Insts.AnyhowContextTNever.with_context,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
    bald_pe_write_types.OutputSectionId.index,core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,Slice.index_usize,slice,c1,c5,start,stop,core.result.Result.map_err]
  rw [input_,bind_ok]
  rfl

def after : Slice Std.U8 := slice [16#u8,16#u8,0#u8,0#u8]

theorem then_ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β} (h : x = ok a) (g : f a = y) : (do let z ← x; f z) = y := by rw [h,bind_ok]; exact g

theorem zero : (UScalar.cast .Usize 0#u32 : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)

abbrev rvas : bald_pe_local_rvas.Locals := .Placed [label] [place] (slice [4096#u64]) none
theorem label_at : bald_coff_index.symbols.Symbols.get object.symbols 0#usize = ok (some label) := by
  show ok ([label][(0#usize : Std.Usize).val]?) = _
  simp

theorem there : bald_pe_local_rvas.Locals.placed rvas 0#usize label place = ok (some 4104#u64) := by
  have c1 : (4096#u64 : Std.U64) + 4#u64 = ok 4100#u64 := by with_unfolding_all rfl
  have c2 : (4100#u64 : Std.U64) + 4#u64 = ok 4104#u64 := by with_unfolding_all rfl
  have c3 : bald_pe_local_rvas.value label = ok 4#u64 := by with_unfolding_all rfl
  unfold bald_pe_local_rvas.Locals.placed
  refine then_ (a := false) rfl ?_
  refine then_ (congrArg ok zero) ?_
  refine then_ (a := 4096#u64) (by simp [Slice.index_usize,slice]) ?_
  exact then_ c1 (then_ c3 (then_ c2 rfl))

theorem section_one : Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from 1#i32 = ok (.Ok 1#usize) := by
  have : ∃ v : Std.Usize, Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from 1#i32 = ok (.Ok v) ∧ v.val = 1 := ⟨_,rfl,by simp⟩
  obtain ⟨v,h1,is⟩ := this
  obtain rfl : v = 1#usize := UScalar.eq_of_val_eq (by simpa using is)
  exact h1

theorem less : Std.Usize.checked_sub 1#usize 1#usize = some 0#usize := by
  have spec := Std.Usize.checked_sub_bv_spec 1#usize 1#usize
  cases e : Std.Usize.checked_sub 1#usize 1#usize with
  | none => rw [e] at spec; simp at spec
  | some m =>
    rw [e] at spec
    have : m = 0#usize := UScalar.eq_of_val_eq (by simpa using spec.2.1)
    rw [this]

theorem out_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_write_plan.OutSec) inputs.prepared.outsecs 0#usize = ok output_ := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize]
  have : inputs.prepared.outsecs.slice[0#usize]? = some output_ := by show inputs.prepared.outsecs.val[(0#usize : Std.Usize).val]? = _; simp [inputs]
  rw [this]

theorem small : core.convert.num.TryFromU32U64.try_from 4104#u64 = ok (.Ok 4104#u32) := by
  obtain ⟨r,go,yes,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec 4104#u64)
  obtain ⟨w,rfl,is⟩ := yes (by simp; scalar_tac)
  rw [go,show w = 4104#u32 from UScalar.eq_of_val_eq (by simpa using is)]

theorem in_image : bald_pe_local_rvas.Locals.in_image rvas 0#usize label [place] = ok (some (4104#u64,place)) := by
  unfold bald_pe_local_rvas.Locals.in_image
  refine then_ section_one (then_ (a := some 1#usize) rfl (then_ rfl (then_ (congrArg ok less) (then_ rfl ?_))))
  refine then_ (a := some place) (by show ok ([place][(0#usize : Std.Usize).val]?) = _; simp) ?_
  refine then_ (a := some place) (by unfold core.option.Option.filter; exact then_ (a := true) (then_ kept_ rfl) rfl) (then_ rfl ?_)
  refine then_ there (then_ (a := some 4104#u64) ?_ (then_ rfl rfl))
  unfold core.option.Option.filter
  exact then_ (a := true) (by with_unfolding_all rfl) rfl

def tables : bald_pe_resolve_target.RelocTargetContext := by blank

/-- Where Bald looks for the targets of this section. -/
def decide_ : relocations.Decide where
  inputs := inputs
  object := object
  «section» := 0#usize
  machine := 0x8664#u16
  dwarf := false
  stage_debug := false
  discarded_local := .Forbid
  placements := [place]
  context := {tables with objects := inputs.objects, local_rvas := rvas, placements := [place]}

theorem target : bald_pe_resolve_target.resolve_target object label 0#u32 decide_.context .Forbid = ok (.Ok ⟨4104#u64,.Image (some 0#u32)⟩) := by
  unfold bald_pe_resolve_target.resolve_target
  exact then_ (congrArg ok zero) (then_ in_image (then_ rfl rfl))

def plan : relocations.Plan where
  target := ⟨4104#u64,.Image (some 0#u32)⟩
  gnu_unresolved := false
  gnu_section_relative := false
  target_section_offset := some 8#u64
  target_section_number := some 1#u16
  unresolved_base := none
  absolute_section := false
  debug_target := false
  defers := false
  code := false
  fast := .Rva32 4104#u32

/-- The label is at 8 of the output section, which has the number one. -/
theorem section_ (kind : Std.U16) : bald_pe_relocation_routing.target_section ⟨4104#u64,.Image (some 0#u32)⟩ inputs.prepared 0x8664#u16 kind = ok (.Ok (some 8#u64,some 1#u16)) := by
  unfold bald_pe_relocation_routing.target_section
  refine then_ rfl ?_
  refine then_ (a := some 0#u32) (by unfold core.option.Option.filter; exact then_ (a := true) (by with_unfolding_all rfl) rfl) ?_
  refine then_ (a := some 0#u32) (by with_unfolding_all rfl) ?_
  refine (then_ (a := 0#u32) ?_ ?_ : (do let out1 ← bald_pe_write_prepare.Prepared.canonical inputs.prepared 0#u32; _) = _)
  · unfold bald_pe_write_prepare.Prepared.canonical
    refine then_ (congrArg ok zero) ?_
    refine then_ (a := none) (by simp [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,inputs]) ?_
    exact then_ rfl (then_ rfl rfl)
  refine then_ rfl ?_
  refine then_ (a := none) rfl ?_
  refine then_ (a := 4096#u64) (then_ (congrArg ok zero) (then_ out_ rfl)) ?_
  refine (ite_eq_right (by with_unfolding_all decide)).trans ?_
  refine then_ (a := some 8#u64) (by with_unfolding_all rfl) ?_
  refine then_ rfl (then_ rfl ?_)
  refine then_ (congrArg ok zero) (then_ out_ ?_)
  exact then_ (a := 1#u16) (by with_unfolding_all rfl) (then_ (a := some 1#u16) (by with_unfolding_all rfl) rfl)

theorem planned : relocations.Decide.step decide_ reloc = ok (.Ok (.Apply plan)) := by
  unfold relocations.Decide.step
  refine then_ (congrArg ok zero) ?_
  refine then_ label_at ?_
  refine then_ (a := .Ok label) rfl ?_
  refine then_ rfl ?_
  refine then_ target ?_
  refine then_ (a := false) (by with_unfolding_all rfl) ?_
  refine then_ (a := .Ok plan) ?_ (by unfold core.result.Result.map; exact then_ rfl rfl)
  unfold relocations.Decide.plan
  refine then_ rfl ?_
  refine then_ (a := (⟨4104#u64,.Image (some 0#u32)⟩,false)) rfl ?_
  refine then_ rfl ?_
  refine then_ (a := some output_) (by unfold core.option.Option.map; exact then_ (then_ (congrArg ok zero) out_) rfl) ?_
  refine then_ (a := false) rfl ?_
  refine then_ (a := false) (by
    show relocations.Decide.plan.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3OutSecBool.call_once () output_ = _
    exact then_ (a := 0#u32) (by with_unfolding_all rfl) (by with_unfolding_all rfl)) ?_
  refine then_ (a := false) rfl ?_
  refine (ite_eq_right (by simp)).trans ?_
  refine then_ (section_ _) (then_ rfl ?_)
  refine then_ (a := false) rfl ?_
  refine then_ (a := false) rfl ?_
  refine then_ (a := false) (then_ (a := true) rfl rfl) (then_ (a := false) rfl ?_)
  refine (ite_eq_right (by simp)).trans ?_
  refine (ite_eq_right (by with_unfolding_all decide)).trans ?_
  refine (ite_eq_right (by simp [decide_])).trans ?_
  refine (ite_eq_right (by simp)).trans ?_
  refine then_ (a := .Rva32 4104#u32) ?_ rfl
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.loaded_amd64
  refine (ite_eq_right (by with_unfolding_all decide)).trans ?_
  refine then_ small ?_
  refine then_ (a := ⟨4#u16,9#u16,false⟩) (by with_unfolding_all rfl) ?_
  refine then_ (a := false) ?_ ?_
  · unfold core.ops.range.RangeInclusive.contains
    exact then_ (a := false) (by with_unfolding_all rfl) rfl
  · refine (ite_eq_right (by simp)).trans ?_
    exact (ite_eq_left (by with_unfolding_all rfl)).trans rfl

/-! The same in the claim. -/

def fixup : Fixup := ⟨0,3,0,0⟩
def part : Section := {(default : Section) with «name» := ".idata$5", flags := 0xc0000040, size := 4, data := bytes data.val, fixups := #[fixup]}
def symbol : Symbol := ⟨"l",.inside 0,4,3,false,none⟩
def file : ObjectFile := {(default : ObjectFile) with machine := some .x64, sections := #[part], symbols := #[symbol]}
/-- File 0 is the linker's own, and the object is file 1. -/
def link : Link :=
  {(default : Link) with options := {job := {(default : PeLink.Link.Job) with style := .microsoft, machine := some .x64}}, resolved := {files := #[.object default,.object file]}}
def selected : Selected := ⟨fun f => if f = 1 then some 0 else none,fun j => if j = 0 then some file else none,fun _ => none⟩
def assigned : Assigned := ⟨fun _ _ => some 4100,fun _ _ => none,fun _ => none,fun _ => none,fun _ => none,fun _ => none,fun _ => none,[]⟩
/-- Sixteen bytes of a file, with an output section of eight from byte 8 on. -/
def region : CoreLink.Region := ⟨".idata",4096,8,8,8,true,true,false⟩
def out : Output where
  bytes := bytes ((List.replicate 12 0#u8)++after.val)
  view := {(default : View) with machine := .x64, base := 0x400000, regions := #[region]}
  relocations := {}
  imports := {}
  rows := {}
  functions := {}
  handlers := []
  resources := []

/-- No name means anything here, since the program has none. -/
theorem silent (n : String) : Tables.means assigned selected n = none := rfl

theorem stands (s : bald_coff_types.Symbol) (t : bald_pe_write_types.RelocTarget) (row : FieldSection.Row decide_ reloc s)
    (found : bald_pe_resolve_target.resolve_target decide_.object s reloc.symbol decide_.context decide_.discarded_local = ok (.Ok t)) :
    FieldSection.Stands t (.address 4104) ∧ t.rva.val < 2^32 := by
  refine FieldMeant.meant (x := selected) (a := assigned) (j := 0) (k := 0) (b := file) (t := symbol) (m := .address 4104) rfl rfl rfl ?_ (by decide) s t row found
  intro s row
  obtain ⟨i,index,row⟩ := row
  obtain rfl : 0#usize = i := by rw [← zero]; exact WriteRun.ok_inj index
  cases WriteRun.ok_inj (label_at.symm.trans row)
  have sole (q) (h : bald_coff_types.SymbolId.index reloc.symbol = ok q) : q = 0#usize := by rw [← zero]; exact (WriteRun.ok_inj h).symm
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_,?_,nofun,nofun,?_⟩
    · intro n h
      cases WriteRun.ok_inj (show ok (slice [108#u8]) = ok n from h)
      with_unfolding_all rfl
    · with_unfolding_all decide
    · intro n h; cases h; with_unfolding_all rfl
    · intro h; exact absurd h (by with_unfolding_all decide)
  · refine ⟨?_,nofun,?_,?_,?_,⟨_,rfl⟩,rfl,?_,?_,?_⟩
    · intro q r p h kept put _ n v loc at_
      cases sole q h
      cases loc; cases at_
      obtain ⟨⟨k,one,is⟩,_⟩ := kept
      obtain rfl : k = 0#usize := UScalar.eq_of_val_eq (by
        have : label.section_number.val = 1 := by with_unfolding_all rfl
        rw [this] at one; simp; omega)
      have : ([place] : List _)[(0#usize : Std.Usize).val]? = some p := WriteRun.ok_inj is
      cases (show some place = some p by simpa using this)
      cases WriteRun.ok_inj (there.symm.trans put)
      with_unfolding_all rfl
    · intro _ q n v h _ _ no
      cases sole q h
      cases WriteRun.ok_inj (in_image.symm.trans no)
    · intro q r h no
      cases sole q h
      cases WriteRun.ok_inj (in_image.symm.trans no)
    · intro f n is
      unfold bald_pe_resolve_target.defined at is
      have none_ : bald_pe_names.names.NameMap.id_table bald_pe_write_plan.Def.Insts.CoreMarkerCopy decide_.context.definitions = ok none := by with_unfolding_all rfl
      simp [none_,core.option.Try.branch,core.option.FromResidual.from_residual] at is
    · exact ⟨nofun,nofun,fun n => by
        have empty (s) : std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow (Slice U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) decide_.context.unresolved s = ok false := by
          with_unfolding_all rfl
        simp only [ResolveName.tables,ResolveName.has,ResolveName.ask,empty,bind_ok]
        split <;> rfl,nofun,nofun,nofun,nofun,nofun⟩
    · intro _ _ _ _ _ _ _ _ no; cases no
    · intro _ _ _ _ no; cases no

/-- The section's fields, as `apply_section` goes through them. -/
def fields : relocations.Fields :=
  let f : relocations.Fields := by blank
  {f with inputs, job, object, machine := 0x8664#u16, local_rvas := rvas, decide := decide_}

theorem loaded : FieldSection.Loaded fields where
  inputs := rfl
  machine := rfl
  mapped := rfl
  without := by intro s p no; cases WriteRun.ok_inj (show ok none = ok (some _) from no)

/-- **The field is ready**: whatever Bald writes for it from its plan is what the claim asks for (`section_filled`). -/
theorem readied : FieldSection.Ready link out {} 1 4100 fields data 0 reloc fixup (.address 4104) := by
  refine FieldSection.ready_of loaded ⟨plan,planned⟩ rfl rfl rfl nofun stands (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide) (by decide) (by decide) ?_
    ⟨rfl,rfl⟩ (.inr fun _ _ _ _ _ no => ?_) nofun
  · intro _ _ _ _ _ _ _ _ rule known counts
    cases known
    cases counts
  · have no : (fail .panic : Result _) = ok _ := no
    simp at no

/-- What the layout and the other writers owe holds of this file. -/
theorem owed : FieldLanded.Owed link out 1 0 4100 part output_ place.off.val job.file.start.val (bytes after.val) region where
  region := by with_unfolding_all rfl
  access := by unfold Link.flags; split <;> with_unfolding_all rfl
  address := rfl
  offset := rfl
  place := rfl
  fits := by with_unfolding_all decide
  stored := by with_unfolding_all decide
  alone := by
    intro j lt _
    have lt : j < 4 := lt
    interval_cases j <;> with_unfolding_all rfl
  zeros := by with_unfolding_all rfl

theorem same : bytes data.val = part.data := rfl

/-- **A file with the section where Bald puts it has it where the claim wants it.** -/
theorem finished : Landed link out 1 0 4100 part (bytes after.val) region :=
  FieldLanded.landed (FieldPlace.job_placed placed) (sec := output_) rfl (rows := slice [header]) (row := header) (data := data) (by with_unfolding_all rfl)
    (by simp [Slice.index_usize,slice]) (by with_unfolding_all rfl) same owed

/-! ## An offset in the section

Code for thread-local variables and debug information have fields of type SECREL, which hold the offset of the label in its output section. -/

def offset : Fixup := ⟨0,11,0,0⟩
def image : Image := {place := (∅ : Std.HashMap Thing Nat).insert (.part 1 0) 4100}
def near : Link := {link with resolved := {files := #[.object default,.object {file with sections := #[{part with «name» := ""}]}]}}

theorem at_part : image.at (.part 1 0) = some 4100 := Std.HashMap.getElem?_insert_self

theorem leads : near.referent 1 0 = .ok (.place (.part 1 0) 4) := by
  have d : near.resolved.definition 1 0 = some (1,0) := by with_unfolding_all rfl
  have u : near.resolved.unmet 1 0 = false := by with_unfolding_all rfl
  simp only [Link.referent,d,u]
  refine (ite_eq_right (by simp)).trans ?_
  have there : near.resolved.discarded 1 file 0 = false := by with_unfolding_all rfl
  have slot : near.slotOf 1 0 = none := by with_unfolding_all rfl
  with_unfolding_all rfl
theorem reaches : near.reach image 1 0 (.part 1 0) 4 = some 4104 := by
  have w : near.whole 1 0 = false := by with_unfolding_all rfl
  have r : image.reach (.part 1 0) 4 = (image.at (.part 1 0)).map (·+4) := by simp [Image.reach,image]
  simp only [PeLink.Meaning.Link.reach,w]
  exact r.trans (by rw [at_part]; rfl)

/-- The label at 4104, with the section around `e`. -/
def counts (e : Nat) : Reloc.Target := {rva := 4104, origin := (out.origin e).map (Int.ofNat ·), number := (out.around e).map (·.1)}

/-- **The claim counts from the start of the output section**, as Bald does. -/
theorem counted : ∃ u, near.target out image 1 offset = .ok (u,none) ∧ u.origin = some 4096 ∧ u.number = some 1 := by
  have there : near.target out image 1 offset = .ok (counts 4100,none) := by
    unfold Link.target
    rw [show near.referent 1 offset.target = _ from leads]
    change Except.bind (Except.bind (must (near.reach image 1 0 (.part 1 0) 4) _) _) _ = _
    rw [reaches]
    change Except.ok (counts (if image.at (.part 1 0) = some 4100 then 4100 else 4104),none) = _
    rw [at_part]
    rfl
  have rule : near.rule? offset = .ok (some ⟨.sectionOffset,.bytes 4 .either⟩) := by with_unfolding_all rfl
  have laid : ∀ o place sec e, (⟨4104#u64,.Image (some 0#u32)⟩ : bald_pe_write_types.RelocTarget).kind = .Image (some o) →
      bald_pe_write_prepare.Prepared.canonical inputs.prepared o = ok place → inputs.prepared.outsecs.val[place.val]? = some sec → FieldHome.Spot near image 1 offset e →
      FieldHome.Laid out inputs.prepared 4104 e sec := by
    intro o place sec e is _ at_ spot
    have : sec = output_ := by
      match h : place.val with
      | 0 => rw [h] at at_; cases at_; rfl
      | n+1 => rw [h] at at_; cases at_
    subst this
    obtain ⟨t,off,a,to_,reach,rfl⟩ := spot
    rcases to_ with to_ | ⟨to_,_⟩
    swap
    · cases leads.symm.trans to_
    cases leads.symm.trans to_
    cases reaches.symm.trans reach
    rw [show (if image.at (.part 1 0) = some (4104-4) then 4104-4 else 4104) = 4100 from by rw [at_part]; rfl]
    exact {
      around := ⟨1#u16,region,by with_unfolding_all rfl,by simp,by with_unfolding_all rfl,rfl⟩
      template := nofun
      outside := by rintro _ s ⟨t,no,_⟩; cases no}
  obtain ⟨o,n⟩ := FieldHome.sections_right (p := inputs.prepared) (target := ⟨4104#u64,.Image (some 0#u32)⟩) rfl (fun _ _ _ => ⟨by simp,_,rfl⟩)
    (fun _ n _ _ no => by cases leads.symm.trans no) laid (section_ 11#u16) _ rule rfl _ _ there
  exact ⟨_,there,o.symm,n.symm⟩

#print axioms readied
#print axioms finished
#print axioms counted
end FieldExample
