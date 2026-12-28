import HeaderFits125Finished
import HeaderFits125Driver
import DriverHeaderRowsBase
import LayoutExample

/-! Exercise the translated layout and program header calls on four active
special sections. The room numbers, seat order and file order all differ.
Unrelated layout fields come from the existing empty layout fixture. -/
open Aeneas Aeneas.Std Result
namespace HeaderFits125.Example
open SystemLink.Stages (LayoutInput LayoutResult LayoutImage)
open LoadStage HeaderHandover LayoutFinished
open DriverHeaderRows.Controls (base)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private def make (r : Role) (flags : Std.U64) (ty : Std.U32) (size align addr : Std.U64) : Step.Section :=
  let label : Slice Std.U8 := .from (LayoutSeats.text r.title) (by
    have few : (LayoutSeats.text r.title).length ≤ 20 := by cases r <;> decide
    scalar_tac)
  { LayoutExample.made label flags ty size align with addr, offset := addr }

private def interp := make .interpreter 2#u64 1#u32 28#u64 1#u64 512#u64
private def tags := make .dynamic 3#u64 6#u32 64#u64 8#u64 4096#u64
private def note := make .properties 2#u64 7#u32 32#u64 8#u64 544#u64
private def index := make .frameIndex 2#u64 1#u32 20#u64 4#u64 576#u64
private def sections : Slice Step.Section := .from [tags,index,interp,note] (by scalar_tac)

private def host (s : Step.Section) : From.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
    s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

private def info : bald_output_header_layout.bald_layout_types.DynInfo (σ := Unit) := by
  repeat' first
    | exact () | exact false | exact none | exact [] | exact alloc.vec.Vec.new _
    | exact 0#u64 | exact 0#u32 | constructor!

private def image : Layout (σ := Unit) :=
  { base with
    target := {base.target with arch := .X86_64}
    sections := {base.sections with
      outsecs := ⟨over host sections⟩
      order := ⟨.from [2#u32,3#u32,1#u32,0#u32] (by scalar_tac)⟩}
    dynamic := {base.dynamic with info := some {info with layout :=
      {info.layout with dynamic_sec := 0#u32, interp_phdr := some 2#u32}}}
    synthetic := {base.synthetic with interp_phdr := some 2#u32, eh_hdr_sec := some 1#u32}
    metadata := {base.metadata with gnu_property := some ⟨3#u32,alloc.vec.Vec.new _⟩}
    image := {base.image with
      pie := true, paged := true, load_align := 4096#u64, phnum := 8#u64, phdr := true
      segments := ⟨.from [⟨4#u32,0#usize,3#usize,0#u64,0#u64,0#u64,596#u64,596#u64,4096#u64⟩,
        ⟨6#u32,3#usize,4#usize,4096#u64,4096#u64,4096#u64,64#u64,64#u64,4096#u64⟩] (by scalar_tac)⟩
      note_segs := ⟨.from [⟨544#u64,544#u64,32#u64,8#u64⟩] (by scalar_tac)⟩} }

private def input : LayoutInput :=
  ⟨⟨false,true,4096,false,false,false,none⟩,[],
   [⟨.properties,32,8⟩,⟨.dynamic,64,8⟩,⟨.frameIndex,20,4⟩,⟨.interpreter,28,1⟩],[]⟩

private def result : LayoutResult := ⟨#[],[],[(3,0),(0,0),(1,0),(2,0)],⟨#[],[],4160,0⟩,[]⟩
private def l := writer image (some 3#u32)

/-- The two special tables of the small PIE move from positions 0 and 8
to 2 and 0. Compare against the actual call, separately from the proofs
below about the final layout. -/
private def moved (swap : Bool) (i : Std.U32) : Option Std.U32 :=
  if i.val = 0 then some (if swap then 0#u32 else 2#u32)
  else if i.val = 8 then some (if swap then 2#u32 else 0#u32)
  else none

section
open DynDriverExample bald_layout_dyn
local instance : Foreign World := DynDriverExample.instForeignWorld
local instance : Calls World := DynDriverExample.instCallsWorld

private def matchesDriver (swap : Bool) : Bool :=
  match (bald_layout_dyn_sections.configure_dynamic_sections (σ := World)
      metadata nothing resolution got iplt plan opts).match with
  | .ok (.Ok (info,_),out,_) =>
    let kept (id : Std.U32) := (out.secs.val[id.val]?).any fun s =>
      ((moved swap id).bind fun j => (rows image)[j.val]?).any fun t =>
        t.label == NameBytes.bytes s.name && t.flags.testBit 1 == s.flags.val.testBit 1
    info.layout.interp_phdr.any (fun i => kept i && moved swap i == image.synthetic.interp_phdr) &&
      kept info.layout.dynamic_sec && moved swap info.layout.dynamic_sec == HeaderSections.dynamic image
  | _ => false

#guard matchesDriver false
#guard !matchesDriver true
end

theorem accepted : valid image input result := by decide +kernel

theorem absent : valid base {input with extras := []} {result with seats := []} := by decide +kernel

theorem whole : HeaderSections.Whole image where
  script := rfl
  inside := by
    intro id h
    change id ∈ [2#u32,3#u32,1#u32,0#u32] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  dynamic := by
    intro i h
    cases Option.some.inj h
    decide +kernel

theorem finished : bald_output_header_layout.of image = ok (HeaderSections.passed image (some 3#u32)) ∧
    Fits sections sections l (result.lead input) := by
  refine ⟨identity whole accepted,fits (before := sections) (final_ := sections) ⟨rfl,fun _ _ h _ => h⟩ accepted ?_⟩
  change Limits l
  refine ⟨⟨12,by decide,rfl⟩,?_,?_,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · intro s mem
    have : s ∈ l.segments.val := mem
    rw [show l.segments.val = [l.segments.val[0]'(by decide +kernel),l.segments.val[1]'(by decide +kernel)] from rfl] at this
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl <;>
      exact ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,12,by decide,.inr rfl⟩
  · intro r h; cases h
  · intro t h; cases h
  · intro id h; cases h

private def addresses : BaldStage.Addresses :=
  ⟨l.outsecs.val.map LayoutRows.out,l.segments.val.map HeaderStage.segment,4096,none,none,512,4160,fun _ _ => 0,0⟩

private def view (ph : List HeaderRows.Phdr) : LayoutImage :=
  ⟨(addresses.outputs.map LayoutPlaces.place).toArray,ph.map LayoutHeaders.shown,4160,0⟩

/-- Exercise the real writer and the claim's special-header check, including
the covering note. No premise about a successful run or its bytes. -/
theorem written :
    ∃ ph, bald_output_program_headers.program_headers l = ok (.Ok ph) ∧
      ph.val.length = 8 ∧ (view ph.val).special (result.lead input) = true := by
  have f := finished.2
  have usual : HeaderRows.Usual l := {
    arch := rfl, script := rfl, pgste := rfl, align := f.align, loads := f.loads
    relro := f.relro, tls := f.tls, small := f.small
    phdr := fun _ => ⟨l.segments.val[0]'(by decide +kernel),List.getElem_mem _,by decide +kernel,by decide +kernel⟩
    present := by
      intro id h
      change some 3#u32 = some id ∨ some 1#u32 = some id ∨ none = some id at h
      rcases h with h|h|h <;> cases h <;> decide +kernel
    sorted := by
      rw [show l.segments.val = [l.segments.val[0]'(by decide +kernel),l.segments.val[1]'(by decide +kernel)] from rfl]
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨fun _ h => by subst_vars; decide +kernel,fun _ h => False.elim h,.nil⟩ }
  have present : HeaderKinds.Present l := by
    intro id h
    change some 2#u32 = some id ∨ some 0#u32 = some id at h
    rcases h with h|h <;> cases h <;> decide +kernel
  obtain ⟨ph,run,kinds,count⟩ := HeaderKinds.usual_headers usual present f.few f.planned
  have w : LayoutImages.Written l addresses ph.val (view ph.val) :=
    ⟨usual,kinds,rfl,rfl,rfl,dvd_refl 4096,rfl,rfl,rfl,rfl⟩
  refine ⟨ph,run,count,LayoutHeaders.special w.shows_ kinds (LayoutLeads.leads w f.named ?_ ?_)⟩
  · intro kind known id picked t get
    obtain ⟨s,hs,on⟩ := f.live kind known id picked
    have same : l.outsecs.val = sections.val.map (given_section ∘ host) := rfl
    rw [same,List.getElem?_map,hs,Option.map_some] at get
    cases get
    exact (allocated_bit s).mp on
  · intro id picked t get
    change some 3#u32 = some id at picked
    cases picked
    have hit : l.outsecs.val[(3#u32).val]? = some (given_section (host note)) := rfl
    rw [hit] at get
    cases get
    exact ⟨0,⟨544#u64,544#u64,32#u64,8#u64⟩,⟨544#u64,544#u64,32#u64,8#u64⟩,
      rfl,rfl,by decide +kernel,by decide +kernel,rfl⟩

private def zeroDynamic : Layout (σ := Unit) :=
  {image with sections.outsecs := ⟨.from [host {tags with size := 0#u64},host index,host interp,host note] (by scalar_tac)⟩}

/-- A section ID survives, but the empty table must lose its program header. -/
theorem emptyTable :
    (requests zeroDynamic).dynamic = none ∧ valid zeroDynamic input result = false ∧
    valid zeroDynamic {input with extras := input.extras.eraseIdx 1}
      {result with seats := result.seats.eraseIdx 1} := by decide +kernel

private def changed (p : Step.Section) : Layout (σ := Unit) :=
  {image with sections.outsecs := ⟨.from [host tags,host index,host interp,host p] (by scalar_tac)⟩}

/-- A bad index can still be in range and loaded. The missing and
duplicate checks also guard against truncation by zip. -/
theorem reject :
    valid {image with synthetic.interp_phdr := some 1#u32} input result = false ∧
    valid {image with synthetic.eh_hdr_sec := none} input result = false ∧
    valid {image with metadata.gnu_property := some ⟨1#u32,alloc.vec.Vec.new _⟩} input result = false ∧
    valid {image with sections.order := ⟨.from [2#u32,1#u32,0#u32] (by scalar_tac)⟩} input result = false ∧
    valid {image with sections.outsecs := ⟨.from [host tags,host index,host interp,host note,host note] (by scalar_tac)⟩} input result = false ∧
    valid {image with metadata.gnu_property := none} input result = false ∧
    valid image input {result with seats := [(3,0),(2,0),(1,0),(0,0)]} = false ∧
    valid image input {result with seats := result.seats.take 3} = false ∧
    valid image {input with extras := ⟨.dynamic,64,8⟩ :: input.extras}
      {result with seats := (0,0) :: result.seats} = false ∧
    valid (changed {note with flags := 0#u64}) input result = false ∧
    valid (changed {note with sh_type := 1#u32}) input result = false ∧
    valid (changed {note with align := 4#u64})
      {input with extras := ⟨.properties,32,4⟩ :: input.extras.tail} result = false ∧
    valid (changed {note with size := 0#u64})
      {input with extras := ⟨.properties,0,8⟩ :: input.extras.tail} result = false := by decide +kernel

/-- These mutations also falsify the corresponding original Fits field.
Swapping two loaded rooms evades a check of bounds and allocation alone. -/
theorem wrongSeat :
    ¬ Fits sections sections l (({result with seats := [(3,0),(2,0),(1,0),(0,0)]} : LayoutResult).lead input) := by
  intro bad
  exact absurd (bad.named 2 (by decide)) (by decide +kernel)

private def replaced (s : Step.Section) : Slice Step.Section :=
  .from [tags,index,interp,s] (by scalar_tac)

theorem lostLoad :
    ¬ Fits sections (replaced {note with flags := 0#u64}) l (result.lead input) := by
  intro bad
  obtain ⟨s,at_,live⟩ := bad.live 0x6474e553 (by decide) 3#u32 rfl
  change some {note with flags := 0#u64} = some s at at_
  cases at_
  exact absurd ((allocated_bit _).mp live) (by decide +kernel)

theorem wrongNote :
    ¬ Fits (replaced {note with align := 4#u64}) sections l (result.lead input) := by
  intro bad
  obtain ⟨s,at_,_,_,align⟩ := bad.property 3#u32 rfl
  change some {note with align := 4#u64} = some s at at_
  cases at_
  exact absurd align (by decide +kernel)

#print axioms wrongSeat
#print axioms lostLoad
#print axioms wrongNote
#print axioms emptyTable
#print axioms absent
#print axioms accepted
#print axioms finished
#print axioms written
#print axioms reject
end HeaderFits125.Example
