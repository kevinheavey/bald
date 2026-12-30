import Evaluate
import HeaderClaims
import LayoutRows
import SectionBytesExample
import StageExamples

/-! The claim about the headers for the link of `OutputWitness`: `HeaderClaims.Supplied` holds for stages that use Bald's translated functions, with a section
table behind the contents of `.data`. -/
open Aeneas Aeneas.Std Result
namespace HeaderClaimExample
noncomputable section
open LinkObjects LinkReference BaldStage HeaderStage HeaderImage HeaderClaims
open ArrangeWitness PlacedWitness LinkShared SharedObjects
open LinkResolve hiding Common Demand
set_option maxRecDepth 100000

/-! ## The notes -/

/-- A property is written with its size. This link has none. -/
def Notes : Type := Unit
instance : bald_output_notes.Foreign Notes where
  function0 v p _ _ := if h : v.val.length + NoteBytes.wide p ≤ Std.Usize.max then
    ok (.from (v.val ++ List.replicate (NoteBytes.wide p) 0#u8) (by simpa using h)) else fail .panic

theorem grows : NoteBytes.Grows Notes := by
  intro v p h
  refine ⟨.from (v.val ++ List.replicate (NoteBytes.wide p) 0#u8) (by simpa using h),?_,by rw [show (alloc.vec.Vec.from _ _).val = _ from alloc.vec.Vec.from_val _ _]; simp⟩
  show (if h : v.val.length + NoteBytes.wide p ≤ Std.Usize.max then _ else _) = _
  rw [dite_eq_left h]

/-! ## The tables of the link -/

/-- The output sections in the three translations. -/
def noted (o : bald_output_apply_types.bald_layout_merge_types.OutputSection) : bald_output_notes.bald_layout_merge_types.OutputSection :=
  { «name» := o.name, flags := o.flags, sh_type := o.sh_type, script_command := o.script_command, align := o.align, size := o.size,
    entsize := o.entsize, addr := o.addr, lma := o.lma, offset := o.offset, rank := o.rank, mbind_node := o.mbind_node,
    inputs := o.inputs, script_name_primary := o.script_name_primary, backend_metadata := o.backend_metadata,
    script_input_policy := o.script_input_policy }
def headed_ (o : bald_output_apply_types.bald_layout_merge_types.OutputSection) : bald_output_program_headers.bald_layout_merge_types.OutputSection :=
  { «name» := o.name, flags := o.flags, sh_type := o.sh_type, script_command := o.script_command, align := o.align, size := o.size,
    entsize := o.entsize, addr := o.addr, lma := o.lma, offset := o.offset, rank := o.rank, mbind_node := o.mbind_node,
    inputs := o.inputs, script_name_primary := o.script_name_primary, backend_metadata := o.backend_metadata,
    script_input_policy := o.script_input_policy }
def listed_ (o : bald_output_apply_types.bald_layout_merge_types.OutputSection) : bald_output_section_headers.bald_layout_merge_types.OutputSection :=
  { «name» := o.name, flags := o.flags, sh_type := o.sh_type, script_command := o.script_command, align := o.align, size := o.size,
    entsize := o.entsize, addr := o.addr, lma := o.lma, offset := o.offset, rank := o.rank, mbind_node := o.mbind_node,
    inputs := o.inputs, script_name_primary := o.script_name_primary, backend_metadata := o.backend_metadata,
    script_input_policy := o.script_input_policy }

def notes : bald_output_notes.NoteLayout :=
  { lld := false, outsecs := .from (outputs_.map noted) (by simp [outputs_]; scalar_tac), gnu_property := none, riscv_attributes := none, package := none, memtag := none,
    build_id := none, arch := .X86_64 }

def segments_ : List bald_output_program_headers.bald_layout_placement.Segment :=
  [⟨5#u32,0#usize,0#usize,4198400#u64,4198400#u64,4096#u64,2#u64,2#u64,4096#u64⟩,⟨6#u32,0#usize,0#usize,4202496#u64,4202496#u64,8192#u64,2#u64,24#u64,4096#u64⟩]

def layout : HeaderStage.Layout :=
  { paged := true, arch := .X86_64, output_machine := 62#u16, osabi := 0#u8, abi_version := 0#u8, lld := false, pie := false,
    gnu_pie_executable := false, entry_addr := 4198400#u64, e_flags := 0#u32, phnum := 2#u64, spare_program_headers := 0#u64,
    script_phdrs := none, dynamic := none, base := 0x400000#u64, outsecs := .from (outputs_.map headed_) (by simp [outputs_]; scalar_tac)
    segments := .from segments_ (by simp [segments_]; scalar_tac), load_align := 0x1000#u64, phdr := false, relro := none, gnu_property_sec := none
    note_segments := .from [] (by simp), eh_hdr_sec := none, sframe_sec := none, tls := none
    stack_exec := false, gnu_stack := none, openbsd_nobtcfi := false, openbsd_wxneeded := false, s390_pgste := false }

theorem outsecs : layout.outsecs.val = outputs_.map headed_ := Slice.from_val _ _
theorem segments : layout.segments.val = segments_ := Slice.from_val _ _
theorem runs : layout.note_segments.val = [] := Slice.from_val _ _

/-- The section table lists the three sections and the names. There are no symbol tables. -/
def tail_ : bald_output_section_headers.TailLayout :=
  { arch := .X86_64, lld := false, dynamic_tables := none, plt_relocations := none, outsecs := .from (outputs_.map listed_) (by simp [outputs_]; scalar_tac),
    order := .from [0#u32,1#u32,2#u32] (by simp; scalar_tac), emit_relocs := .from [] (by simp), link_order_targets := .from [] (by simp), verneed_count := 0#usize, verdef_count := 0#usize }
def none_ : bald_output_section_headers.SymbolTables := { symtab_off := 8194#u64, symtab_size := 0#u64, strtab_off := 8194#u64, strtab_size := 0#u64, first_global := 0#u32 }

run_def names_ : bald_output_section_headers.section_names tail_.outsecs tail_.order false
run_def plan_ : bald_output_section_headers.SectionNames.headers names_ 8194#u64 0#u64 false
run_def count_ : bald_output_section_headers.SectionHeaderPlan.count plan_ (Slice.len tail_.order)
run_def size_ : bald_output_section_headers.SectionHeaderPlan.file_size plan_ tail_.arch 8194#u64 (Slice.len tail_.order)

def work : Work := ⟨notes,.from [] (by simp),layout,plan_.shoff,count_,8194#u64,tail_,plan_,none_⟩

theorem fixed : HeaderRows.Static layout where
  arch := rfl
  script := rfl
  phdr := by rintro ⟨⟩
  pgste := rfl
  align := ⟨12,by decide,by decide⟩
  loads := by
    rw [segments]
    simp only [segments_,List.forall_mem_cons]
    refine ⟨?_,?_,by simp⟩ <;> exact ⟨by trivial,by decide,by decide,by decide,12,by decide,.inr (by decide)⟩
  relro := by rintro r ⟨⟩
  tls := by rintro t ⟨⟩
  present := by rintro id (h|h|h) <;> cases h
  sorted := by rw [segments]; decide
  small := by rw [segments,runs,outsecs]; decide
  fixed := ⟨rfl,rfl⟩
  dynamic := rfl
  stack := rfl

theorem two : HeaderRows.count layout = 2 := by
  unfold HeaderRows.count HeaderRows.nodes
  rw [segments,runs,outsecs]
  decide +kernel

theorem described : Described layout addresses where
  static := fixed
  gnu := rfl
  machine := rfl
  segments := by rw [segments]; rfl
  page := rfl
  tls := rfl
  index := .inl ⟨rfl,rfl⟩
  entry := rfl
  planned := by rw [two]; rfl
  few := by decide
  headers := by decide

theorem no_notes {id k} : ¬NoteBytes.Meta notes id k := by rintro ⟨⟩ <;> contradiction

theorem given_ : Given work sections addresses size_.val where
  described := described
  room := ⟨rfl,fun _ _ h => absurd h no_notes,fun _ h => nomatch h⟩
  sections k x at_ := by
    rw [show work.notes.outsecs.val = outputs_.map noted from Slice.from_val _ _,List.getElem?_map] at at_
    obtain ⟨o,here,rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨o,here,rfl,rfl,rfl,rfl⟩
  metadata _ _ h := absurd h no_notes
  identity _ h := nomatch h
  sorted := by decide +kernel
  shape := by decide +kernel

theorem listing : tail_.outsecs.val = outputs_.map listed_ ∧ tail_.order.val = [0#u32,1#u32,2#u32] ∧ tail_.emit_relocs.val = [] := ⟨Slice.from_val _ _,Slice.from_val _ _,Slice.from_val _ _⟩

theorem shaped : HeaderPlan.Shaped work size_.val where
  arch := rfl
  valid := by rw [show work.tail = tail_ from rfl,listing.1,listing.2.1]; decide +kernel
  few := by rw [show work.tail = tail_ from rfl,listing.2.1]; decide
  sources := by simp [work,tail_]
  short := by rw [show work.tail = tail_ from rfl,listing.1,listing.2.1]; decide +kernel
  planned := ⟨false,names_,8194#u64,0#u64,8194#u64,size_,Nat.le_refl _,by decide,names__run,plan__run,count__run,size__run,rfl⟩
  shoff := rfl
  ends := by
    rw [show work.tail = tail_ from rfl,listing.1,listing.2.1,listing.2.2]
    decide +kernel

theorem ready : Ready Unit settings work sections addresses size_.val where
  given := given_
  shaped := shaped
  rowed := LayoutRows.rowed (l := layout) described (by rw [outsecs,List.map_map]; rfl) (by rintro r ⟨⟩) (by rintro id x (h|h|h) <;> cases h)
    (by rw [outsecs]; decide +kernel) (by rw [runs]; simp) (by rintro t ⟨⟩) (by decide +kernel)
  labelled := ⟨by rw [show work.tail = tail_ from rfl,listing.2.1]; decide +kernel,(fun _ h => nomatch h),(fun _ h => nomatch h)⟩
  returns := ⟨fun _ => ⟨_,rfl⟩,fun _ _ _ => ⟨_,rfl⟩⟩
  mapped := Nat.le_trans (show size_.val ≤ 10000 by decide +kernel) (by scalar_tac)
  known := ⟨StageExamples.rows_numbered.few,fun _ h => nomatch h⟩

/-! ## The stages -/

section
variable (par : bald_output_program_headers.bald_par.Par)

open Classical in
/-- The stages of `PlacedWitness`. The headers are a file that Bald's writers make. -/
def full : Stages Unit := {stages with
  extent := fun _ _ _ => some size_.val
  headers := fun _ _ _ old => if h : ∃ y x, BaldStage.bytesOf x = old ∧ Made Notes Unit par work x y then some (BaldStage.bytesOf h.choose) else none
  identify := fun _ own => some own}

open Classical in
theorem supplied : Supplied Notes Unit (full par) par fun _ _ _ => work where
  grows := grows
  ready files args d xs raw m p sizes o a t g placed := by
    obtain ⟨n,-,-,arranged,assigned⟩ := placed.ran
    obtain rfl : sections = o := Option.some.inj arranged
    obtain rfl : addresses = a := Option.some.inj assigned
    obtain rfl : program_ = p := Option.some.inj (understood.ran.symm.trans placed.understood.ran)
    exact ⟨_,rfl,ready⟩
  headers _ _ _ _ _ _ _ _ _ _ _ _ _ old _ _ _ _ made := by
    obtain ⟨x,y,same,made⟩ := made
    have h : ∃ y x, BaldStage.bytesOf x = old ∧ Made Notes Unit par work x y := ⟨y,x,same,made⟩
    obtain ⟨x',same',made'⟩ := h.choose_spec
    refine ⟨x',h.choose,same',?_,made'⟩
    show (if h : ∃ y x, BaldStage.bytesOf x = old ∧ Made Notes Unit par work x y then some (BaldStage.bytesOf h.choose) else none) = _
    rw [dite_eq_left h]
  identify _ _ _ _ _ _ _ _ _ _ _ _ _ _ own _ _ _ _ _ := ⟨own,rfl,.inl ⟨rfl,rfl⟩⟩

/-- **Bald's writers give an empty file of this size the headers that the reference asks for.** -/
theorem headed_file : ∃ t own, Selects demand t ∧ (full par).headers program_ sections addresses (BaldStage.zeros size_.val) = some own ∧
    Headed match_ sections addresses t (PlacedWitness.plan t) (BaldStage.zeros size_.val) own := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have p := placed_at knows scanned every
  have placed : Placed (full par) LinkShared.Run.files LinkShared.Run.args demand SharedCommand.files_ [first,second] match_ program_ [] sections addresses t (PlacedWitness.plan t) :=
    ⟨⟨p.understood.asks,p.understood.readable,p.understood.ran,p.understood.arguments,p.understood.extracted,p.understood.read,p.understood.bound,p.understood.owns,p.understood.live⟩,p.linked,p.ran,p.planned,p.addressed⟩
  have claim := HeaderClaims.claim (supplied par)
  have size : (BaldStage.zeros size_.val).size = size_.val := by simp [BaldStage.zeros,ByteArray.size]
  have blank : Blank sections addresses (BaldStage.zeros size_.val) := fun _ h => nomatch h
  obtain ⟨own,_,run,_⟩ := claim.complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed rfl size blank
  exact ⟨t,own,knows.selects,run,claim.sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed rfl size blank run⟩

end

#print axioms headed_file
end
end HeaderClaimExample
