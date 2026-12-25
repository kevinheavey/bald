import Addressed
import FinishPages
import LayoutOrdinary
import SegmentNumbers

/-! **From the address stage to the writer of the headers.** Between the two, `prepare` and `finish` pass on the segments and notes through small functions. In an
ordinary x86-64 link these only change the numbers of the sections, so `LayoutOrdinary.claimed` holds for what the writer gets. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
set_option linter.unusedSimpArgs false
namespace LayoutHanded
open LoadStage

/-! ## The same structures -/

def numbered (g : DefaultCalls.Given.Segment) : SegmentNumbers.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset, filesz := g.filesz, memsz := g.memsz, align := g.align }

def finished (g : SegmentNumbers.Segment) : FinishPages.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset, filesz := g.filesz, memsz := g.memsz, align := g.align }

def mapped (g : SegmentNumbers.Segment) : bald_layout_section_overlap.bald_layout_placement.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset, filesz := g.filesz, memsz := g.memsz, align := g.align }

/-- What the claim reads of a segment. -/
def out (g : FinishPages.Segment) : Out.Segment :=
  { flags := g.flags, first := 0#usize, last := 0#usize, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset, filesz := g.filesz, memsz := g.memsz, align := g.align }

/-! ## Segments -/

/-- **The writer gets the segments of the address stage and the page that they were placed with.** Only the numbers of their sections change.
The link names the page itself, or it is the default one. -/
theorem segments_on (keep : SegmentNumbers.Id → Bool) (segments : Slice DefaultCalls.Given.Segment) (before order : Slice SegmentNumbers.Id) (nodup : before.val.Nodup)
    (is : order.val = before.val.filter keep) (small : before.val.length < Std.Usize.max) (page : Std.U64) (asked : Bool) (own : asked = true ∨ page = 4096#u64) :
    ∃ moved last, bald_layout_segment_numbers.renumber_segments (over numbered segments) before order = ok moved ∧
      bald_layout_assign_finish.pages.stated (over finished moved) page false asked .X86_64 = ok (page,last) ∧
      last.val.map out = segments.val.map fun g => final (DefaultCalls.mapped g) := by
  obtain ⟨moved,run,kept⟩ := SegmentNumbers.segments_kept keep (over numbered segments) before order nodup is small
  obtain ⟨n,last,run',e,l⟩ := FinishPages.stated_page (over finished moved) page asked
  obtain rfl : n = page := by
    rcases own with rfl | rfl
    · exact e
    · cases asked <;> exact e
  rw [ite_eq_right (Nat.lt_irrefl _)] at l
  refine ⟨moved,last,run,run',?_⟩
  rw [l]
  simp only [over,Slice.from_val,List.map_map] at kept ⊢
  rw [List.forall₂_map_left_iff] at kept
  symm
  rw [← List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine kept.imp fun g h k => ?_
  have s := k.same
  show final (DefaultCalls.mapped g) = out (finished h)
  rw [s]; rfl

/-- The page that the headers state is one that the placement kept. -/
theorem paged {a : BaldStage.Addresses} {page : Std.U64} (is : a.page = page.val) (power : valid page.val) (large : 4096 ≤ page.val) : Paged a page.val where
  small := by
    obtain ⟨k,e⟩ := two power
    have : 12 ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (e ▸ large)
    rw [is,e]
    exact Nat.pow_dvd_pow 2 this
  divides := by rw [is]
  valid := by rw [is]; exact power

/-! ## The number of headers -/

/-- **There is room for the headers.** The address stage keeps room for `phnum` of them, and the writer gets at most as many. -/
theorem room (segments : Slice SegmentNumbers.Segment) (headers : Std.U64) (phdr required : Bool) (phnum : Std.U64) (some_ : phdr = true → 1 ≤ phnum.val)
    (fits : ∀ s ∈ segments.val, s.offset.val + s.filesz.val < 2 ^ 64) (size : headers.val = 64 + 56 * phnum.val) :
    ∃ b n, bald_layout_section_overlap.header_table (over mapped segments) (64#u64,headers) (phdr,required) phnum = ok (b,n) ∧ 64 + 56 * n.val ≤ headers.val ∧
      -- A program that needs its PT_PHDR keeps it. Those with a loader do, and `told` proves that they have one.
      (required = true → b = phdr) ∧
      -- Any other PT_PHDR describes headers that a LOAD holds.
      (b = true → required = false → ∃ s ∈ segments.val, s.offset.val ≤ 64 ∧ headers.val ≤ s.offset.val + s.filesz.val) := by
  obtain ⟨b,n,run,count,is⟩ := Addressed.table_mapped (over mapped segments) 64#u64 headers phdr required phnum some_ (by
    simp only [over,Slice.from_val,List.mem_map]
    rintro _ ⟨s,mem,rfl⟩
    exact fits s mem)
  refine ⟨b,n,run,by rw [size,count]; omega,fun need => Bool.eq_iff_iff.mpr (is.trans ⟨And.left,fun h => ⟨h,.inl need⟩⟩),fun yes free => ?_⟩
  obtain ⟨-,h⟩ := is.mp yes
  rcases h with h | ⟨s,mem,m⟩
  · rw [free] at h; cases h
  · simp only [over,Slice.from_val,List.mem_map] at mem
    obtain ⟨s,mem,rfl⟩ := mem
    exact ⟨s,mem,m⟩

/-- **A program with a loader has a PT_PHDR.** `prepare` asks `has_phdr_header`, and `finish` requires the header if there is a loader and the link is in GNU mode,
whether a script names the headers (`scripted`), whether the count holds a PT_PHDR (`counted`), and whether there is a script at all (`script`).
This is what `LayoutOrdinary.Passed` assumes as `told`. -/
theorem told {α : Type} (loader : Option α) (there : loader ≠ none) (magic : bald_layout_section_overlap.bald_args_elf.Magic) (headerless scripted counted script : Bool)
    (segments : Slice bald_layout_section_overlap.bald_layout_placement.Segment) (ends : Std.U64 × Std.U64) (phnum : Std.U64) :
    ∃ phdr, bald_layout_section_overlap.bald_layout_segments.headers.has_phdr_header loader.isSome false magic headerless = ok phdr ∧
      bald_layout_section_overlap.header_table segments ends (phdr,!(!scripted && counted && (loader.isNone || false && script))) phnum = ok (true,phnum) := by
  obtain ⟨x,rfl⟩ := Option.ne_none_iff_exists'.mp there
  obtain ⟨a,b⟩ := Addressed.loader_kept magic headerless segments ends phnum
  exact ⟨true,a,by simpa using b⟩

/-! ## Notes -/

abbrev NoteId := bald_layout_note_groups.bald_layout_merge_types.OutputSectionId

private theorem after_ {α β : Type} (x : Result α) {f g : α → Result β} (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) := by
  rw [funext h]

private theorem same_note {outsecs : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSection} {before after : Slice NoteId} {g h : NoteGroups.Group}
    (m : SegmentNumbers.Moved before.val after.val g h) : bald_layout_note_groups.note_segment outsecs after h = bald_layout_note_groups.note_segment outsecs before g := by
  obtain ⟨a,b,c⟩ := g
  obtain ⟨a',b',c'⟩ := h
  obtain ⟨⟨x,x1,x2⟩,⟨y,y1,y2⟩,e⟩ := m
  obtain rfl : c' = c := e
  have p : after.index_usize a' = ok x := LoopRun.peek x2
  have p' : before.index_usize a = ok x := LoopRun.peek x1
  have q : after.index_usize b' = ok y := LoopRun.peek y2
  have q' : before.index_usize b = ok y := LoopRun.peek y1
  unfold bald_layout_note_groups.note_segment
  refine (Straight.pass p _).trans (Eq.trans ?_ (Straight.pass p' _).symm)
  refine after_ _ fun i => after_ _ fun start => ?_
  refine (Straight.pass q _).trans (Eq.trans ?_ (Straight.pass q' _).symm)
  rfl

/-- **The notes keep their places** when empty sections leave the order, if their first and last sections stay. -/
theorem notes_on {outsecs : Slice bald_layout_note_groups.bald_layout_merge_types.OutputSection} (groups : Slice NoteGroups.Group) (before after : Slice NoteId)
    (stay : ∀ g ∈ groups.val, (∃ x ∈ after.val, before.val[g.1.val]? = some x) ∧ ∃ x ∈ after.val, before.val[g.2.1.val]? = some x) :
    ∃ ends moved, bald_layout_segment_numbers.note_ends groups before = ok ends ∧ bald_layout_segment_numbers.renumber_notes ends.slice after = ok moved ∧
      ∀ ns, List.Forall₂ (fun g n => bald_layout_note_groups.note_segment outsecs after g = ok n) moved.val ns →
        List.Forall₂ (fun g n => bald_layout_note_groups.note_segment outsecs before g = ok n) groups.val ns := by
  obtain ⟨ends,moved,run,run',all_⟩ := SegmentNumbers.notes_kept groups before after stay
  refine ⟨ends,moved,run,run',fun ns made => ?_⟩
  refine List.forall₂_iff_get.mpr ⟨all_.length_eq.trans made.length_eq,fun x hx hy => ?_⟩
  have mid : x < moved.val.length := by have := all_.length_eq; omega
  exact (same_note ((List.forall₂_iff_get.mp all_).2 x hx mid)).symm.trans ((List.forall₂_iff_get.mp made).2 x mid hy)

#print axioms segments_on
#print axioms paged
#print axioms room
#print axioms told
#print axioms notes_on
end LayoutHanded
