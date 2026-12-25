import HeaderSections
import LayoutHanded

/-! **From the finished layout to the claim about it.** The drivers store what the proved functions return in `Layout`, and `bald_output_header_layout::of` gives
the header writer its part of that. So `LayoutOrdinary.Passed` holds if each field has the result that belongs there (`Carried`), and the rest fits (`Fits`). -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace LayoutFinished
open LoadStage LayoutStage LayoutImages OrdinaryStage LayoutOrdinary
open LayoutHeaders (leader)
open SystemLink.Stages (LayoutImage Setting)
open HeaderHandover (From.Id given)
open HeaderSections (Whole)
variable {σ : Type} [bald_output_header_layout.Foreign σ]

/-- What the header writer gets of a finished layout. -/
abbrev writer (x : HeaderHandover.Layout (σ := σ)) (found : Option From.Id) := given (HeaderSections.passed x found)

/-- **One line for each value that the drivers store.** `t` is the result of `tls_layout_in`, `ns` those of `note_segment`. -/
structure Carried (q : Setting) (o : bald_layout_default_addresses.Options) (r : bald_layout_default_addresses.Relro)
    (outs' final_ : Slice Step.Section) (order : Slice LoadBody.Id) (x : HeaderHandover.Layout (σ := σ)) (a : BaldStage.Addresses) (i : LayoutImage) : Prop where
  /-- The options. -/
  gnu : x.target.lld = false
  machine : x.target.arch = .X86_64
  pgste : x.image.s390_pgste = false
  asked : q.relro = o.relro
  free : q.moves = true → x.image.pie = true ∧ UScalar.val (ty := .U64) o.base = 0
  stack : ∀ code, q.stack = some code → x.image.gnu_stack.isSome ∧ x.image.stack_exec = code
  /-- The address stage. `prepare` stores zero as the size if `has_relro` finds nothing to protect, so the stage has to agree with that. -/
  relro : x.dynamic.relro_addr = r.address ∧ x.dynamic.relro_offset = r.offset ∧ x.dynamic.relro_size = r.size
  outputs : a.outputs = (writer x none).outsecs.val.map LayoutRows.out
  segments : a.segments = (writer x none).segments.val.map HeaderStage.segment
  page : a.page = x.image.load_align.val
  loaded : a.segments ≠ []
  places : i.places = (a.outputs.map LayoutPlaces.place).toArray
  finish : i.finish = a.finish
  /-- The number of headers, for which `header_table` leaves room. -/
  heads : 64 + 56 * x.image.phnum.val ≤ a.headers
  /-- The thread-local block. -/
  thread : ∃ (placed_ : Slice TlsStage.Seg) (page : Std.U64) (none_ : Slice Std.Usize) (t : Option bald_layout_segments.bald_layout_types.TlsInfo × Std.U64) (has : Bool),
    a.outputs = placed_.val.map TlsStage.out ∧ none_.val = [] ∧ bald_layout_segments.tls_layout_in placed_ .X86_64 page (false,none_) = ok t ∧
      bald_layout_segments.has_tls_sections_in (over grouped outs') false = ok has ∧ TlsStage.Kept a (t.1.filter fun _ => has) ∧ (q.shared = false → i.pointer = t.2.val)
  block : a.block = (writer x none).tls.map HeaderStage.threadHeader
  notes : ∃ (anchors : Slice Std.I64) (starts : Slice (String × Std.U64)) (v : alloc.vec.Vec NoteGroups.Group) (ns : List bald_layout_note_groups.bald_layout_records.NoteSegment),
    starts.val = [] ∧ bald_layout_note_groups.note_groups (over grouped_ outs') order (none,anchors) starts = ok v ∧
      List.Forall₂ (fun g n => bald_layout_note_groups.note_segment (over grouped_ final_) order g = ok n) v.val ns ∧
      List.Forall₂ LayoutNotes.Same ns (writer x none).note_segments.val ∧ List.Forall₂ (fun n m => m.align = n.align) ns (writer x none).note_segments.val
  /-- `LayoutHanded.told` proves this for the calls of `has_phdr_header` and `header_table`. -/
  told : q.shared = false → x.synthetic.interp_phdr ≠ none → x.image.phdr = true

/-- What is left: limits, the number of headers, and the sections of the special headers. -/
structure Fits (outs' final_ : Slice Step.Section) (l : bald_output_program_headers.ElfHeaderLayout) (lead : List (Nat × Nat)) : Prop where
  align : ∃ k < 47, l.load_align.val = 2 ^ k
  loads : ∀ s ∈ l.segments.val, s.paddr = s.vaddr ∧ s.vaddr.val + s.memsz.val < 2 ^ 47 ∧ s.filesz.val ≤ s.memsz.val ∧
    s.offset.val < 2 ^ 47 ∧ ∃ k < 47, s.align.val = 0 ∨ s.align.val = 2 ^ k
  relro : ∀ r, l.relro = some r → r.offset.val < 2 ^ 47 ∧ r.addr.val + r.size.val < 2 ^ 47
  tls : ∀ t, l.tls = some t → t.paddr = t.vaddr
  frames : ∀ id : Std.U32, l.sframe_sec = some id → id.val < l.outsecs.val.length
  small : l.segments.val.length + l.note_segments.val.length + l.outsecs.val.length < 2 ^ 31
  planned : l.phnum.val = HeaderKinds.total l + l.spare_program_headers.val
  few : l.phnum.val < 2 ^ 16
  named : ∀ kind ∈ LayoutImage.leading, (lead.filter (·.1 == kind)).map (·.2) = (leader l kind).toList.map (·.val)
  live : ∀ kind ∈ LayoutImage.leading, ∀ id, leader l kind = some id → ∃ s, final_.val[id.val]? = some s ∧ loaded s
  property : ∀ id, l.gnu_property_sec = some id → ∃ s, outs'.val[id.val]? = some s ∧ s.sh_type.val = 7 ∧ 0 < s.size.val ∧ s.align.val = 8

/-- **The finished layout of an ordinary link has what `LayoutOrdinary.claimed` assumes of the drivers.** -/
theorem carried {q : Setting} {o : bald_layout_default_addresses.Options} {r : bald_layout_default_addresses.Relro}
    {outs' final_ : Slice Step.Section} {order : Slice LoadBody.Id} {x : HeaderHandover.Layout (σ := σ)} {a : BaldStage.Addresses} {i : LayoutImage}
    (w : Whole x) (c : Carried q o r outs' final_ order x a i) (same : a.outputs = final_.val.map staged)
    (alone : Alone a) {page : Nat} (paged : Paged a page) :
    ∃ found, bald_output_header_layout.of x = ok (HeaderSections.passed x found) ∧ HeaderHandover.Property x.sections.order.val x.sections.outsecs.val found ∧
      ∀ lead, Fits outs' final_ (writer x found) lead → ∃ rows, bald_output_program_headers.program_headers (writer x found) = ok (.Ok rows) ∧
        (LayoutHeaders.Shows i rows.val → Passed q o r outs' final_ order (writer x found) a rows.val i lead) := by
  obtain ⟨found,run,-,p,-⟩ := HeaderSections.all w
  refine ⟨found,run,p,fun lead f => ?_⟩
  have size : (writer x found).outsecs.val.length = final_.val.length := by
    have : ((writer x found).outsecs.val.map LayoutRows.out).length = _ := congrArg List.length (c.outputs.symm.trans same)
    simpa using this
  have there (kind : Nat) (known : kind ∈ LayoutImage.leading) (id : Std.U32) (h : leader (writer x found) kind = some id) :
      id.val < (writer x found).outsecs.val.length := by
    obtain ⟨s,e,-⟩ := f.live kind known id h
    rw [size]; exact (List.getElem?_eq_some_iff.mp e).1
  have present : HeaderKinds.Present (writer x found) := fun id h => by
    rcases h with h | h
    · exact there 3 (by decide) id (by simpa [leader] using h)
    · exact there 2 (by decide) id (by simpa [leader] using h)
  have usual : HeaderRows.Usual (writer x found) := {
    arch := by show HeaderHandover.arch x.target.arch = _; rw [c.machine]; rfl
    script := rfl, pgste := c.pgste, align := f.align, loads := f.loads, relro := f.relro, tls := f.tls, small := f.small
    -- Each LOAD starts behind the pages of those before it.
    sorted := by
      have pages := alone.pages
      have list : a.loads = (writer x found).segments.val.map fun s => a.program (HeaderStage.segment s) := by
        unfold BaldStage.Addresses.loads; rw [c.segments,List.map_map]; rfl
      rw [list,List.pairwise_map] at pages
      have pos : 0 < a.page := by
        obtain ⟨k,-,e⟩ := f.align
        rw [c.page]; exact lt_of_lt_of_eq (Nat.two_pow_pos k) e.symm
      refine pages.imp fun {s t} h => ?_
      have : s.vaddr.val + s.memsz.val ≤ t.vaddr.val := Nat.le_trans (Relr.Dynamic.Place.aligned _ _ pos).1 h
      omega
    -- The first LOAD holds the headers.
    phdr := fun _ => by
      obtain ⟨g,mem,zero,holds⟩ := alone.front c.loaded
      rw [c.segments] at mem
      obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mem
      have zero : s.offset.val = 0 := zero
      have holds : a.headers ≤ s.filesz.val := holds
      have := c.heads
      exact ⟨s,ms,by omega,by show 64 + 56 * x.image.phnum.val ≤ _; omega⟩
    present := fun id h => by
      rcases h with h | h | h
      · exact there 0x6474e553 (by decide) id (by simpa [leader] using h)
      · exact there 0x6474e550 (by decide) id (by simpa [leader] using h)
      · exact f.frames id h }
  obtain ⟨rows,made,kinds,size⟩ := HeaderKinds.usual_headers usual present f.few f.planned
  refine ⟨rows,made,fun shows_ => ?_⟩
  have count : i.headers.length = x.image.phnum.val := by
    have : i.headers = _ := shows_
    rw [this,List.length_map,size]; rfl
  exact {
    written := { usual, kinds, shows_, segments := c.segments, page := c.page, whole := paged.small
                 block := c.block, outputs := c.outputs, places := c.places, finish := c.finish }
    relro := by
      obtain ⟨e₁,e₂,e₃⟩ := c.relro
      by_cases z : r.size.val = 0
      · have : r.size = 0#u64 := UScalar.eq_of_val_eq z
        simp [writer,given,HeaderSections.passed,HeaderHandover.written,e₃,this]
      · have : r.size ≠ 0#u64 := fun e => z (by rw [e]; rfl)
        simp [writer,given,HeaderSections.passed,HeaderHandover.written,e₁,e₂,e₃,this,z]
    asked := c.asked
    heads := by rw [count]; exact c.heads
    thread := c.thread
    free := fun m => ⟨.inl (c.free m).1,(c.free m).2⟩
    notes := c.notes
    named := f.named, live := f.live, property := f.property
    told := fun s h => c.told s (by rwa [HeaderSections.interpreter_is] at h)
    stack := c.stack
    loaded := c.loaded
    size }

#print axioms carried
end LayoutFinished
