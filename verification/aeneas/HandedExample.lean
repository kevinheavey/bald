import StepExample
import LayoutHanded
import LayoutFinished
import NoteStage

/-! What the drivers pass from the address stage to the writer of the headers, for the places of `PlacesExample`. -/
open Aeneas Aeneas.Std Result
set_option maxRecDepth 100000
namespace HandedExample
open LoadStage LayoutStage LayoutHanded Sample PlacesExample
open Relr.Dynamic.Place

/-- The three LOADs, with the numbers of their sections. -/
def segments : Slice DefaultCalls.Given.Segment := .from
  [⟨4#u32,0#usize,1#usize,4194304#u64,4194304#u64,0#u64,600#u64,600#u64,4096#u64⟩,⟨5#u32,1#usize,2#usize,4198400#u64,4198400#u64,4096#u64,100#u64,100#u64,4096#u64⟩,
    ⟨6#u32,2#usize,5#usize,4206584#u64,4206584#u64,12280#u64,32#u64,4136#u64,4096#u64⟩] (by simp; scalar_tac)
def numbers : Slice SegmentNumbers.Id := .from [0#u32,1#u32,2#u32,3#u32,4#u32] (by simp; scalar_tac)

/-- **No section leaves the order**, so the writer gets the three segments. -/
theorem example_segments : ∃ moved last, bald_layout_segment_numbers.renumber_segments (over numbered segments) numbers numbers = ok moved ∧
    bald_layout_assign_finish.pages.stated (over finished moved) 4096#u64 false false .X86_64 = ok (4096#u64,last) ∧
    last.val.map out = segments.val.map fun g => final (DefaultCalls.mapped g) :=
  segments_on (fun _ => true) segments numbers numbers (by decide) (by simp) (by show 5 < _; scalar_tac) 4096#u64 false (.inr rfl)

theorem example_paged : Paged addresses 4096 := paged (page := 4096#u64) rfl (by decide) (by decide)

/-- There is room for the six headers, and the program keeps its PT_PHDR. -/
theorem example_table : (∃ b n, bald_layout_section_overlap.header_table (over mapped (over numbered segments)) (64#u64,400#u64) (true,true) 6#u64 = ok (b,n) ∧ 64 + 56 * n.val ≤ 400 ∧ b = true) ∧
    ∃ phdr, bald_layout_section_overlap.bald_layout_segments.headers.has_phdr_header (some ()).isSome false .Normal false = ok phdr ∧
      bald_layout_section_overlap.header_table (over mapped (over numbered segments)) (64#u64,400#u64) (phdr,!(!false && true && ((some ()).isNone || false && false))) 6#u64 = ok (true,6#u64) := by
  obtain ⟨b,n,run,small,kept,-⟩ := room (over numbered segments) 400#u64 true true 6#u64 (by decide) (by decide +kernel) (by decide)
  exact ⟨⟨b,n,run,small,kept rfl⟩,told (some ()) (by simp) .Normal false false true false _ _ _⟩

/-! ## Notes -/

def before_ : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSection := over (fun s => NoteStage.noted (staged s)) outs
def after_ : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSection := over (fun s => NoteStage.noted (staged s)) outs'
def names_ : Slice NoteId := .from [0#u32,1#u32,2#u32,3#u32,4#u32] (by simp; scalar_tac)

/-- **The segment of the note lies in the file**, wherever empty sections leave the order. -/
theorem example_notes : ∃ v, bald_layout_note_groups.note_groups before_ names_ (none,.from [] (by scalar_tac)) (.from [] (by scalar_tac)) = ok v ∧
    ∀ g ∈ v.val, ∃ s, bald_layout_note_groups.note_segment after_ names_ g = ok s ∧ s.offset.val + s.size.val ≤ 12312 := by
  have p : NoteStage.Placed before_ names_ (outs.val.map staged) := rfl
  have q : NoteStage.Placed after_ names_ addresses.outputs := rfl
  exact NoteStage.inside laid p q _ _ (by simp)

theorem example_kept : ∃ ends moved, bald_layout_segment_numbers.note_ends (.from [(0#usize,0#usize,4#u64)] (by simp; scalar_tac)) names_ = ok ends ∧
    bald_layout_segment_numbers.renumber_notes ends.slice (.from [0#u32,1#u32,3#u32] (by simp; scalar_tac)) = ok moved := by
  obtain ⟨ends,moved,run,run',-⟩ := notes_on (outsecs := after_) (.from [(0#usize,0#usize,4#u64)] (by simp; scalar_tac)) names_ (.from [0#u32,1#u32,3#u32] (by simp; scalar_tac)) (fun g m => by
    obtain rfl := List.mem_singleton.mp (by simpa using m)
    exact ⟨⟨0#u32,by simp,rfl⟩,0#u32,by simp,rfl⟩)
  exact ⟨ends,moved,run,run'⟩

/-! ## The whole layout -/

instance : bald_output_header_layout.Foreign Unit := by constructor <;> intros <;> exact Unit

/-- A layout of nothing. -/
noncomputable def blank : HeaderHandover.Layout (σ := Unit) := by
  repeat' first
    | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8
    | exact 0#usize | exact none | exact []
    | exact alloc.vec.Vec.new _
    | constructor!

def finished_ (s : Step.Section) : HeaderHandover.From.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := none, align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank
    mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

def vec {α : Type} (l : List α) (h : l.length ≤ 5 := by simp) : alloc.vec.Vec α := .from l (by scalar_tac)

/-- What the drivers have stored at the end of the link of `PlacesExample`. `n` is the segment of the note. -/
noncomputable def stored (n : bald_layout_note_groups.bald_layout_records.NoteSegment) : HeaderHandover.Layout (σ := Unit) :=
  { blank with
    target := {blank.target with arch := .X86_64,output_machine := 62#u16,lld := false}
    script := {blank.script with script_phdrs := none}
    sections := {blank.sections with outsecs := vec (placed.map finished_) (by simp [PlacesExample.placed]), order := vec [0#u32,1#u32,2#u32,3#u32,4#u32]}
    synthetic := {blank.synthetic with interp_phdr := none, eh_hdr_sec := none, tls := some ⟨4206584#u64,4206584#u64,12280#u64,8#u64,8#u64,8#u64⟩}
    dynamic := {blank.dynamic with info := none, relro_addr := 4206584#u64, relro_offset := 12280#u64, relro_size := 8#u64, shared := false}
    image := {blank.image with
      paged := true, base := 4194304#u64, pie := false, phnum := 7#u64, spare_program_headers := 0#u64, stack_exec := false, note_segs := vec [⟨n.offset,n.address,n.size,n.align⟩], gnu_stack := some 0#u64
      s390_pgste := false, openbsd_nobtcfi := false, openbsd_wxneeded := false, load_align := 4096#u64, phdr := false
      segments := vec [⟨4#u32,0#usize,1#usize,4194304#u64,4194304#u64,0#u64,600#u64,600#u64,4096#u64⟩,⟨5#u32,1#usize,2#usize,4198400#u64,4198400#u64,4096#u64,100#u64,100#u64,4096#u64⟩,
        ⟨6#u32,2#usize,5#usize,4206584#u64,4206584#u64,12280#u64,32#u64,4136#u64,4096#u64⟩]}
    metadata := {blank.metadata with gnu_property := none, sframe := none} }

/-- The options of the link, with `-z now`. -/
def options_ : bald_layout_default_addresses.Options :=
  {base := 4194304#u64,headers := 568#u64,pages := ⟨4096#u64,4096#u64⟩,separate := .Code,relro := true,lazy := 0#u64,word := 8#u64,apart := false,now := true}

/-- The note is a group of its own. -/
theorem one_group : ∃ g n, bald_layout_note_groups.note_groups (over LayoutOrdinary.grouped_ outs) names_ (none,.from [] (by scalar_tac)) (.from [] (by scalar_tac)) = ok (vec [g]) ∧
    bald_layout_note_groups.note_segment (over LayoutOrdinary.grouped_ outs') names_ g = ok n := by
  have p : NoteStage.Placed (over LayoutOrdinary.grouped_ outs) names_ (outs.val.map staged) := rfl
  have q : NoteStage.Placed (over LayoutOrdinary.grouped_ outs') names_ addresses.outputs := rfl
  obtain ⟨v,run,G⟩ := NoteGroups.grouped (over LayoutOrdinary.grouped_ outs) names_ p.valid (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (by simp)
  obtain ⟨w,run',each_⟩ := NoteStage.inside laid p q (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (by simp)
  obtain rfl : v = w := by simpa using run.symm.trans run'
  have first {k : Nat} {x} (h : NoteGroups.At (over LayoutOrdinary.grouped_ outs) names_ k x) (n : NoteGroups.Note x) : k = 0 := by
    obtain ⟨s,f,rfl⟩ := p.at.mp h
    have only_ : ∀ k : Fin 5, ((outs.val.map staged)[k.val]'k.isLt).sh_type = 7#u32 → k.val = 0 := by decide +kernel
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp f
    exact only_ ⟨k,lt⟩ n.1
  have low : ∀ g ∈ v.val, g.1.val = 0 ∧ g.2.1.val = 0 := fun g m => by
    have r := (G.runs g m).1
    obtain ⟨x,a,n,-⟩ := r.each _ (Nat.le_refl _) r.range
    obtain ⟨y,b,n',-⟩ := r.each _ r.range (Nat.le_refl _)
    exact ⟨first a n,first b n'⟩
  obtain ⟨g,m,-⟩ := G.every 0 _ (by decide) (p.at.mpr ⟨_,rfl,rfl⟩) ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨n,one,-⟩ := each_ g m
  refine ⟨g,n,run.trans (congrArg ok (alloc.vec.Vec.ext _ _ ?_)),one⟩
  have sorted := G.sorted
  match e : v.val with
  | [] => rw [e] at m; cases m
  | [a] => rw [e] at m; rw [List.mem_singleton.mp m]; simp [vec]
  | a :: b :: l =>
    rw [e] at sorted low
    have := List.rel_of_pairwise_cons sorted List.mem_cons_self
    have := low b (by simp)
    omega

theorem thread_ : ∃ (t : Option bald_layout_segments.bald_layout_types.TlsInfo × Std.U64), bald_layout_segments.tls_layout_in (over grouped outs') .X86_64 4096#u64 (false,.from [] (by scalar_tac)) = ok t ∧
    TlsStage.Kept addresses (t.1.filter fun _ => true) ∧ t.2.val = 4206592 := by
  obtain ⟨t,run,-⟩ := Relr.Dynamic.TlsLayout.Extracted.result (Relr.Dynamic.TlsLayout.Extracted.segment (over grouped outs') false (.from [] (by scalar_tac)) 4096#u64 fun x mx => by
    have those : Relr.Dynamic.TlsLayout.Extracted.selectedSections false (.from [] (by scalar_tac)) (over grouped outs').val = [grouped (settled tdata 4206584#u64 12280#u64)] := by
      rw [Relr.Dynamic.TlsLayout.Extracted.selectedSections,Relr.Dynamic.TlsLayout.Extracted.indices,Slice.from_val]; rfl
    rw [those] at mx
    obtain rfl := List.mem_singleton.mp mx
    exact ⟨by show 4206584 + 8 ≤ U64.max; scalar_tac,.inr ⟨3,by decide +kernel⟩⟩)
  obtain ⟨same,pointer⟩ := TlsStage.header (a := addresses) rfl (by simp) run (fun no => nomatch no) (by decide +kernel) (by decide +kernel)
  have block : addresses.block = Relr.Dynamic.TlsLayout.Mir.layout false (addresses.outputs.map TlsStage.view) := by decide +kernel
  refine ⟨t,run,?_,?_⟩
  · have : t.1.filter (fun _ => true) = t.1 := by cases t.1 <;> rfl
    rw [this]
    exact block.trans same.symm
  · exact (pointer _ (block.symm.trans rfl)).trans (by decide +kernel)

theorem carried_ (n : bald_layout_note_groups.bald_layout_records.NoteSegment) (found : ∃ g, bald_layout_note_groups.note_groups (over LayoutOrdinary.grouped_ outs) names_ (none,.from [] (by scalar_tac)) (.from [] (by scalar_tac)) = ok (vec [g]) ∧
    bald_layout_note_groups.note_segment (over LayoutOrdinary.grouped_ outs') names_ g = ok n) : LayoutFinished.Carried setting options_ ⟨4206584#u64,12280#u64,8#u64⟩ outs outs' names_ (stored n) addresses image := by
  obtain ⟨g,run,one⟩ := found
  obtain ⟨t,runT,kept,pointer⟩ := thread_
  have both : List.Forall₂ (fun g n => bald_layout_note_groups.note_segment (over LayoutOrdinary.grouped_ outs') names_ g = ok n) (vec [g]).val [n] := .cons one .nil
  exact {
    gnu := rfl, machine := rfl, pgste := rfl, asked := rfl, free := fun h => (nomatch h)
    stack := fun _ h => by cases h; exact ⟨rfl,rfl⟩, relro := ⟨rfl,rfl,rfl⟩
    outputs := rfl, segments := rfl, page := rfl, loaded := by simp [addresses], places := rfl, finish := rfl, heads := by show 64 + 56 * 7 ≤ 568; decide
    thread := ⟨over grouped outs',4096#u64,_,t,true,rfl,by simp,runT,StepExample.example_reserved,kept,fun _ => pointer.symm⟩
    block := rfl
    notes := ⟨_,_,vec [g],[n],by simp,run,both,.cons ⟨rfl,rfl,rfl⟩ .nil,.cons rfl .nil⟩
    told := fun _ h => absurd rfl h }

theorem alone_ : Alone addresses :=
  ⟨laid.pages,laid.extent,fun _ => ⟨_,List.mem_cons_self,by decide +kernel,by decide +kernel⟩,by decide +kernel,fun o m l => laid.wide o m l.1 l.2.1 l.2.2⟩

/-- No section has merged properties. -/
theorem untitled : ∀ s ∈ placed.map finished_, NameBytes.bytes s.name ≠ ".note.gnu.property".toUTF8.data.toList.map (·.toNat) := by decide +kernel

theorem fits_ (n : bald_layout_note_groups.bald_layout_records.NoteSegment) : LayoutFinished.Fits outs outs' (LayoutFinished.writer (stored n) none) [] := by
  have no (kind : Nat) (m : kind ∈ SystemLink.Stages.LayoutImage.leading) : LayoutHeaders.leader (LayoutFinished.writer (stored n) none) kind = none := by
    have each : ∀ k ∈ SystemLink.Stages.LayoutImage.leading, k = 2 ∨ k = 3 ∨ k = 0x6474e553 ∨ k = 0x6474e550 := by decide
    rcases each kind m with rfl | rfl | rfl | rfl <;> rfl
  exact {
    align := ⟨12,by decide,rfl⟩
    loads := by
      show ∀ s ∈ (over (fun g : bald_output_header_layout.bald_layout_placement.Segment => (⟨g.flags,g.first,g.last,g.vaddr,g.paddr,g.offset,g.filesz,g.memsz,g.align⟩ : bald_output_program_headers.bald_layout_placement.Segment)) (stored n).image.segments.slice).val, _
      have three : ∀ s ∈ (stored n).image.segments.val, s.paddr = s.vaddr ∧ s.vaddr.val + s.memsz.val < 2^47 ∧ s.filesz.val ≤ s.memsz.val ∧ s.offset.val < 2^47 ∧ s.align.val = 2^12 := by
        show ∀ s ∈ [_,_,_], _
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        decide +kernel
      intro s m
      obtain ⟨g,mg,rfl⟩ : ∃ g ∈ (stored n).image.segments.slice.val, _ = s := by simpa [over] using m
      obtain ⟨a,b,c,d,e⟩ := three g mg
      exact ⟨a,b,c,d,12,by decide,.inr e⟩
    relro := fun r h => by cases h; exact (by decide : 12280 < 2^47 ∧ 4206584 + 8 < 2^47)
    tls := fun t h => by cases h; rfl
    frames := fun _ h => nomatch h
    small := by show 3 + 1 + 5 < _; decide
    planned := by
      have none_ : (((placed.map finished_).map HeaderHandover.given_section).filter (HeaderRows.bound true)).length = 0 := by decide +kernel
      have none_ : HeaderRows.nodes (LayoutFinished.writer (stored n) none) = 0 := none_
      show 7 = 3 + 1 + 1 + 0 + 0 + 0 + 1 + 0 + HeaderRows.nodes (LayoutFinished.writer (stored n) none) + 1 + 0 + 0 + 0 + 0
      rw [none_]
    few := by show 7 < _; decide
    named := fun kind m => by rw [no kind m]; rfl
    live := fun kind m id h => by rw [no kind m] at h; cases h
    property := fun _ h => nomatch h }

/-- **The writer of the headers returns the seven rows of this link**: three LOADs, the note, the thread-local block, the stack and RELRO. -/
theorem example_written : ∃ x found rows, bald_output_header_layout.of (σ := Unit) x = ok (HeaderSections.passed x found) ∧
    bald_output_program_headers.program_headers (LayoutFinished.writer x found) = ok (.Ok rows) := by
  obtain ⟨g,n,run,one⟩ := one_group
  have whole : HeaderSections.Whole (stored n) := ⟨rfl,by show ∀ id ∈ (stored n).sections.order.val, _ < 5; exact (by decide : ∀ id ∈ [0#u32,1#u32,2#u32,3#u32,4#u32], id.val < 5),fun i h => nomatch h⟩
  obtain ⟨found,run,p,rest⟩ := LayoutFinished.carried whole (carried_ n ⟨g,run,one⟩) (final_ := outs') rfl alone_ example_paged
  obtain rfl : found = none := by
    cases found with
    | none => rfl
    | some id =>
      obtain ⟨-,o,at_,-,named⟩ := p id rfl
      have here : o ∈ placed.map finished_ := by
        have m := List.mem_of_getElem? at_
        rwa [show (stored n).sections.outsecs.val = placed.map finished_ from rfl] at m
      exact absurd named (untitled o here)
  obtain ⟨rows,ran,-⟩ := rest [] (fits_ n)
  exact ⟨_,none,rows,run,ran⟩

#print axioms example_written
#print axioms example_segments
#print axioms example_paged
#print axioms example_table
#print axioms example_notes
#print axioms example_kept
end HandedExample
