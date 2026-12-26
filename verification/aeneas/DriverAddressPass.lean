import DriverAddressPassSettings
import LayoutFinished

/-! Static, scriptless x86-64 branch of prepare and finish. The large Rust
record constructors are not translated together. `Stores` describes the
individual copies between them. The calls that determine the copied values
are proved separately, including their results when a scan finds nothing. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
open SystemLink.Meaning
open SystemLink.Stages (Setting LayoutImage)
namespace DriverAddressPass
open LoadStage LayoutStage LayoutOrdinary LayoutFinished
open HeaderHandover (Layout From.Id)
variable {σ : Type} [bald_output_header_layout.Foreign σ]

def output (s : Step.Section) : HeaderHandover.From.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset,
    rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary,
    backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

/-- `interpreter_section` first tries the generated id, then looks up
.interp. Without a script there are no planned input bytes. -/
def interpreter (xs : Slice Step.Section) (named : Option From.Id) : Option From.Id :=
  named.filter fun id => (xs.val[UScalar.val (ty := .U32) id]?).any fun s =>
    s.flags.val.testBit 1 && s.size.val != 0

/-- This also covers an unallocated .interp or one with zero size. -/
theorem absent {xs : Slice Step.Section} {named : Option From.Id}
    (lookup : ∀ id, named = some id → ∃ s, xs.val[UScalar.val (ty := .U32) id]? = some s ∧
      NameBytes.bytes s.name = ".interp".toUTF8.data.toList.map (·.toNat))
    (plain : ∀ s ∈ xs.val, NameBytes.bytes s.name = ".interp".toUTF8.data.toList.map (·.toNat) →
      s.flags.val.testBit 1 = false ∨ s.size.val = 0) :
    interpreter xs named = none := by
  cases named with
  | none => rfl
  | some id =>
    obtain ⟨s,e,n⟩ := lookup id rfl
    rcases plain s (List.mem_of_getElem? e) n with f | f <;> simp [interpreter,e,f]

/-- The results used by `prepare`, before dropping empty sections from
the order and after renumbering. The pointer and TLS header are separate
results, since prepare filters only the header by has_tls. -/
structure Scans where
  has : Bool
  tls : Option bald_layout_segments.bald_layout_types.TlsInfo
  pointer : Std.U64
  groups : alloc.vec.Vec NoteGroups.Group

def empty {α : Type} : Slice α := .from [] (by simp)

structure Calls (xs ys : Slice Step.Section) (before after : Slice LoadBody.Id) (s : Scans) : Prop where
  reserve : bald_layout_segments.has_tls_sections_in (over grouped xs) false = ok s.has
  block : bald_layout_segments.tls_layout_in (over grouped ys) .X86_64 4096#u64 (false,empty) = ok (s.tls,s.pointer)
  notes : ∃ v ends, bald_layout_note_groups.note_groups (over grouped_ xs) before (none,empty) empty = ok v ∧
    bald_layout_segment_numbers.note_ends v.slice before = ok ends ∧
    bald_layout_segment_numbers.renumber_notes ends.slice after = ok s.groups

theorem scans {xs ys : Slice Step.Section} {order : Slice LoadBody.Id} {ss : List Step.Section}
    (h : Simple xs) (row : LoadBody.Ordered xs order ss)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags)) (after : Slice LoadBody.Id) :
    ∃ s, Calls xs ys order after s ∧ s.has = false ∧ s.tls = none ∧ s.pointer = 0#u64 ∧ s.groups.val = [] := by
  obtain ⟨v,run,nil⟩ := noGroups h row empty empty (by simp [empty])
  obtain ⟨ends,out,e,r,m⟩ := SegmentNumbers.notes_kept v.slice order after (by simp [HeaderHandover.slice_val,nil])
  have length := m.length_eq
  refine ⟨⟨false,none,0#u64,out⟩,⟨noReservation h,noThread h flags _ _ (by simp [empty]),v,ends,run,e,r⟩,
    rfl,rfl,rfl,?_⟩
  exact List.length_eq_zero_iff.mp (by simpa [HeaderHandover.slice_val,nil] using length.symm)

/-- Remaining source-level hand-through. The static branch has no
dynamic plan, placement script, merged property, SFrame or frame index.
The last two equations describe finish's map over the renumbered groups
(by length) and the filtered TLS value (by presence). -/
structure Stores (x : Layout (σ := σ)) (xs ys : Slice Step.Section) (named : Option From.Id)
    (pair : Option Std.U64 × Bool) (s : Scans) (r : bald_layout_default_addresses.Relro) (protect : Bool) : Prop where
  gnu : x.target.lld = false
  arch : x.target.arch = .X86_64
  pgste : x.image.s390_pgste = false
  info : x.dynamic.info = none
  script : x.script.script_phdrs = none
  property : x.metadata.gnu_property = none
  frame : x.synthetic.eh_hdr_sec = none
  sframe : x.metadata.sframe = none
  interp : x.synthetic.interp_phdr = interpreter xs named
  sections : x.sections.outsecs.val = ys.val.map output
  stack : (x.image.gnu_stack,x.image.stack_exec) = pair
  addr : x.dynamic.relro_addr = r.address
  offset : x.dynamic.relro_offset = r.offset
  size : x.dynamic.relro_size = if protect then r.size else 0#u64
  notes : x.image.note_segs.val.length = s.groups.val.length
  tls : x.synthetic.tls.isSome = (s.tls.filter fun _ => s.has).isSome
  pointer : x.synthetic.tp_addr = s.pointer

/-- Only the remaining layout and header-count obligations. -/
structure Limits (l : HeaderStage.Layout) : Prop where
  align : ∃ k < 47, l.load_align.val = 2 ^ k
  loads : ∀ s ∈ l.segments.val, s.paddr = s.vaddr ∧ s.vaddr.val + s.memsz.val < 2 ^ 47 ∧
    s.filesz.val ≤ s.memsz.val ∧ s.offset.val < 2 ^ 47 ∧ ∃ k < 47, s.align.val = 0 ∨ s.align.val = 2 ^ k
  small : l.segments.val.length + l.note_segments.val.length + l.outsecs.val.length < 2 ^ 31
  planned : l.phnum.val = HeaderKinds.total l + l.spare_program_headers.val
  few : l.phnum.val < 2 ^ 16

theorem fits {x : Layout (σ := σ)} (xs ys : Slice Step.Section)
    (info : x.dynamic.info = none) (interp : x.synthetic.interp_phdr = none)
    (frame : x.synthetic.eh_hdr_sec = none) (sf : x.metadata.sframe = none)
    (zero : x.dynamic.relro_size = 0#u64) (tls : x.synthetic.tls = none)
    (lim : Limits (writer x none)) : Fits xs ys (writer x none) [] := by
  have dyn : HeaderKinds.dynamic (writer x none) = none := by
    rw [writer,HeaderSections.dynamic_is,HeaderSections.dynamic,info]; rfl
  have loader : HeaderKinds.interpreter (writer x none) = none := by
    rw [writer,HeaderSections.interpreter_is,interp]
  have gone (k : Nat) : LayoutHeaders.leader (writer x none) k = none := by
    unfold LayoutHeaders.leader
    rw [dyn,loader,show (writer x none).eh_hdr_sec = none from frame]
    split_ifs <;> rfl
  have no : (writer x none).relro = none := by
    simp [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,zero]
  have nt : (writer x none).tls = none := by
    simp [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,tls]
  have ns : (writer x none).sframe_sec = none := by
    simp [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,sf]
  exact { align := lim.align, loads := lim.loads, small := lim.small, planned := lim.planned, few := lim.few
          relro := by simp [no]
          tls := by simp [nt]
          frames := by simp [ns]
          named := by intros k _; rw [gone]; rfl
          live := by simp [gone]
          property := fun _ h => by cases h }

abbrev Stack := Option Std.U64 × Bool

/-- Calls in order of dependence. The first order is the one used by
assign. The second is the filter left after empty sections are removed. -/
structure Prepared (p : Selection) (explicit : Option Bool) (ns : List bald_elf_stack_policy.Note)
    (xs ys : Slice Step.Section) (before after : Slice LoadBody.Id) (base headers : Std.U64) (apart : Bool)
    (gs : alloc.vec.Vec DefaultCalls.Given.Segment) (o : bald_layout_default_addresses.Options)
    (a : bald_layout_default_addresses.Addresses) (pair : Stack) (s : Scans) (last : Slice FinishPages.Segment) : Prop where
  permission : stack explicit ns = ok pair
  options : bald_layout_default_addresses.options (link base headers apart p.options.now p.options.relro)
    (over DefaultCalls.given xs) = ok (some o)
  assign : bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given xs) before gs o =
    ok (.Ok a,over DefaultCalls.given ys)
  scan : Calls xs ys before after s
  segments : ∃ moved, bald_layout_segment_numbers.renumber_segments (over LayoutHanded.numbered a.segments.slice) before after = ok moved ∧
    bald_layout_assign_finish.pages.stated (over LayoutHanded.finished moved) 4096#u64 false false .X86_64 = ok (4096#u64,last)

variable {p : Selection} {explicit : Option Bool} {ns : List bald_elf_stack_policy.Note}
    {xs ys : Slice Step.Section} {before after : Slice LoadBody.Id} {ss : List Step.Section}
    {base headers : Std.U64} {apart : Bool} {gs : alloc.vec.Vec DefaultCalls.Given.Segment}
    {o : bald_layout_default_addresses.Options} {a : bald_layout_default_addresses.Addresses}
    {pair : Stack} {s : Scans} {last : Slice FinishPages.Segment}

structure Input (xs : Slice Step.Section) (before after : Slice LoadBody.Id) (ss : List Step.Section) : Prop where
  simple : Simple xs
  row : LoadBody.Ordered xs before ss
  filter_ : ∃ keep : LoadBody.Id → Bool, after.val = before.val.filter keep
  small : before.val.length < Std.Usize.max

theorem Input.once (h : Input xs before after ss) : before.val.Nodup :=
  List.Nodup.of_map LoadBody.number h.row.once

/-- The only successful computation required here is address assignment.
The returned section flags must survive through the final TLS scan. -/
theorem prepare (cmd : Command p explicit ns) (h : Input xs before after ss)
    (base headers : Std.U64) (apart : Bool) :
    ∃ o, OrdinaryOptions.Given (link base headers apart p.options.now false) o ∧ o.lazy = 0#u64 ∧
      ∀ gs a ys, bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given xs) before gs o =
        ok (.Ok a,over DefaultCalls.given ys) →
      ys.val.map (·.flags) = xs.val.map (·.flags) →
      ∃ pair s last, Prepared p explicit ns xs ys before after base headers apart gs o a pair s last := by
  obtain ⟨o,made,given,z⟩ := configured h.simple base headers apart p.options.now
  obtain ⟨pair,stacked,_⟩ := request cmd false
  obtain ⟨keep,f⟩ := h.filter_
  refine ⟨o,given,z,fun gs a ys run flags => ?_⟩
  obtain ⟨s,c,_⟩ := scans h.simple h.row flags after
  obtain ⟨moved,last,e,r,_⟩ := LayoutHanded.segments_on keep a.segments.slice before after h.once f h.small 4096#u64 false (.inr rfl)
  exact ⟨pair,s,last,stacked,by rw [cmd.off]; exact made,run,c,moved,e,r⟩

def exportSegment (g : FinishPages.Segment) : bald_output_header_layout.bald_layout_placement.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr,
    offset := g.offset, filesz := g.filesz, memsz := g.memsz, align := g.align }

/-- Projection for the layout claim. Keep the independent symbol results
and header and file extents supplied by the caller. -/
def addresses (seed : BaldStage.Addresses) (ys : Slice Step.Section) (a : bald_layout_default_addresses.Addresses) :
    BaldStage.Addresses :=
  { seed with
    outputs := ys.val.map staged, segments := a.segments.val.map (fun g => final (DefaultCalls.mapped g)),
    page := 4096, tls := none, index := none }

def image (b : BaldStage.Addresses) (s : Scans) (rows : List HeaderRows.Phdr) : LayoutImage :=
  { places := (b.outputs.map LayoutPlaces.place).toArray, finish := b.finish,
    headers := rows.map LayoutHeaders.shown, pointer := s.pointer.val }

/-- The settings used by the reference and the translated calls on the
same run. In particular the page used for the scans is the load page,
including when headers get a separate segment. -/
theorem Prepared.settings (run : Prepared p explicit ns xs ys before after base headers apart gs o a pair s last)
    (cmd : Command p explicit ns) (h : Simple xs) (still : Bool) :
    let q := Setting.of p still
    q.shared = false ∧ q.moves = false ∧ q.page = UScalar.val (ty := .U64) o.pages.load ∧
    q.now = o.now ∧ q.relro = o.relro ∧ o.relro = false ∧ o.lazy = 0#u64 ∧
    o.separate = .Loadable ∧ o.word = 8#u64 ∧ o.apart = apart ∧ o.base = base ∧ o.headers = headers ∧
    UScalar.val (ty := .U64) o.pages.relro = 4096 := by
  have opt := run.options
  rw [cmd.off] at opt
  obtain ⟨_,made,given,z⟩ := configured h base headers apart p.options.now
  obtain rfl := Option.some.inj (DefaultStage.inj (opt.symm.trans made))
  have off : o.relro = false := given.relro
  exact ⟨by simp [Setting.of,cmd.kind],by simp [Setting.of,cmd.kind],cmd.page.trans given.load.symm,
    given.now.symm,cmd.off.trans off.symm,off,z,given.separate,given.word,given.apart,given.base,given.headers,given.relroPage⟩

theorem Prepared.loads (run : Prepared p explicit ns xs ys before after base headers apart gs o a pair s last)
    (h : Input xs before after ss) :
    last.val.map LayoutHanded.out = a.segments.val.map (fun g => final (DefaultCalls.mapped g)) := by
  obtain ⟨keep,f⟩ := h.filter_
  obtain ⟨moved,last',e,r,eq⟩ := LayoutHanded.segments_on keep a.segments.slice before after h.once f h.small 4096#u64 false (.inr rfl)
  obtain ⟨m,e',r'⟩ := run.segments
  obtain rfl := DefaultStage.inj (e.symm.trans e')
  obtain rfl : last' = last := (Prod.mk.inj (DefaultStage.inj (r.symm.trans r'))).2
  rwa [HeaderHandover.slice_val] at eq

theorem Calls.emptyResults (c : Calls xs ys before after s) (h : Input xs before after ss)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags)) :
    s.has = false ∧ s.tls = none ∧ s.pointer = 0#u64 ∧ s.groups.val = [] := by
  obtain ⟨t,d,u,v,w,z⟩ := scans h.simple h.row flags after
  have e := DefaultStage.inj (c.reserve.symm.trans d.reserve)
  have b := Prod.mk.inj (DefaultStage.inj (c.block.symm.trans d.block))
  obtain ⟨g,ends,one,two,three⟩ := c.notes
  obtain ⟨g',ends',one',two',three'⟩ := d.notes
  obtain rfl := DefaultStage.inj (one.symm.trans one')
  obtain rfl := DefaultStage.inj (two.symm.trans two')
  exact ⟨e.trans u,b.1.trans v,b.2.trans w,by rw [DefaultStage.inj (three.symm.trans three'),z]⟩

/-- Construct the missing hand-through in `LayoutOrdinary.claimed`.
The layout bounds, header count and field copies stay explicit.
No premise about an opened file or the truth of any image condition. -/
theorem passed (cmd : Command p explicit ns) (h : Input xs before after ss)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags))
    (run : Prepared p explicit ns xs ys before after base headers apart gs o a pair s last)
    {x : Layout (σ := σ)} {named : Option From.Id} {protect : Bool}
    (store : Stores x xs ys named pair s a.relro protect)
    (order : x.sections.order.val = after.val)
    (segs : x.image.segments.val = last.val.map exportSegment) (page : x.image.load_align = 4096#u64)
    (lookup : ∀ id, named = some id → ∃ t, xs.val[UScalar.val (ty := .U32) id]? = some t ∧
      NameBytes.bytes t.name = ".interp".toUTF8.data.toList.map (·.toNat))
    (plain : ∀ t ∈ xs.val, NameBytes.bytes t.name = ".interp".toUTF8.data.toList.map (·.toNat) →
      t.flags.val.testBit 1 = false ∨ t.size.val = 0)
    (seed : BaldStage.Addresses) (still : Bool)
    (nonempty : a.segments.val ≠ []) (heads : 64 + 56 * x.image.phnum.val ≤ seed.headers)
    (alone : Alone (addresses seed ys a)) (lim : Limits (writer x none)) :
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      Passed (Setting.of p still) o a.relro xs ys before (writer x none) (addresses seed ys a)
        rows.val (image (addresses seed ys a) s rows.val) [] := by
  have interp := store.interp.trans (absent lookup plain)
  obtain ⟨_,_,_,_,asked,off,_⟩ := run.settings cmd h.simple still
  have zero := (unprotected off run.assign).2
  have size : x.dynamic.relro_size = 0#u64 := by rw [store.size,zero,ite_self]
  obtain ⟨_,stacked,asks⟩ := request cmd still
  rw [DefaultStage.inj (stacked.symm.trans run.permission)] at asks
  obtain ⟨has,_,_,nil⟩ := run.scan.emptyResults h flags
  have tls : x.synthetic.tls = none := by
    have eq := store.tls
    simp [has] at eq
    exact eq
  have notes : x.image.note_segs.val = [] := List.length_eq_zero_iff.mp (by rw [store.notes,nil]; rfl)
  have whole : HeaderSections.Whole x := by
    refine ⟨store.script,?_,by simp [store.info]⟩
    intro id mem
    obtain ⟨keep,f⟩ := h.filter_
    rw [order,f] at mem
    have m := List.mem_map_of_mem (f := fun i => xs.val[LoadBody.number i]?) (List.mem_filter.mp mem).1
    rw [h.row.row] at m
    obtain ⟨_,_,e⟩ := List.mem_map.mp m
    have len := congrArg List.length flags
    simp only [List.length_map] at len
    rw [store.sections,List.length_map,len]
    exact (List.getElem?_eq_some_iff.mp e.symm).1
  obtain ⟨_,of_,none_,_⟩ := HeaderSections.all whole
  obtain rfl := none_ store.property
  have bounds := fits xs ys store.info interp store.frame store.sframe size tls lim
  have paged : Paged (addresses seed ys a) 4096 := ⟨Nat.dvd_refl _,Nat.dvd_refl _,by change valid 4096 = true; decide⟩
  have build (rows : List HeaderRows.Phdr) : Carried (Setting.of p still) o a.relro xs ys before x
      (addresses seed ys a) (image (addresses seed ys a) s rows) := by
    refine {
      gnu := store.gnu, machine := store.arch, pgste := store.pgste
      asked := asked
      free := by simp [Setting.of,cmd.kind]
      stack := fun code e => by have := asks code e; rw [← store.stack] at this; exact this
      relro := ⟨store.addr,store.offset,size.trans zero.symm⟩
      outputs := ?_, segments := ?_, page := congrArg UScalar.val page.symm
      loaded := by simp [addresses,nonempty]
      places := rfl, finish := rfl, heads := heads
      thread := ?_, block := ?_, notes := ?_
      told := by simp [interp] }
    · simp only [addresses,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
        over,Slice.from_val,HeaderHandover.slice_val,store.sections,List.map_map]
      rfl
    · simp only [addresses,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,
        over,Slice.from_val,HeaderHandover.slice_val,segs,List.map_map]
      rw [← run.loads h]
      rfl
    · refine ⟨over grouped ys,4096#u64,empty,(s.tls,s.pointer),s.has,?_,by simp [empty],
        run.scan.block,run.scan.reserve,?_,fun _ => rfl⟩
      · simp only [addresses,over,Slice.from_val,List.map_map]; rfl
      · simp [TlsStage.Kept,has,addresses,BaldStage.Addresses.block]
    · simp [addresses,BaldStage.Addresses.block,writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,tls]
    · obtain ⟨v,e,n⟩ := noGroups h.simple h.row empty empty (by simp [empty])
      refine ⟨empty,empty,v,[],by simp [empty],e,?_,?_,?_⟩
      · rw [n]; exact .nil
      all_goals
        simp only [writer,HeaderHandover.given,HeaderSections.passed,HeaderHandover.written,over,
          Slice.from_val,HeaderHandover.slice_val,notes,List.map_nil]
        exact .nil
  have issue (rs : List HeaderRows.Phdr) : ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      (LayoutHeaders.Shows (image (addresses seed ys a) s rs) rows.val →
      Passed (Setting.of p still) o a.relro xs ys before (writer x none) (addresses seed ys a)
        rows.val (image (addresses seed ys a) s rs) []) := by
    obtain ⟨found,eq,_,write⟩ := carried whole (build rs) rfl alone paged
    have same := congrArg (fun l : HeaderHandover.From.Headers => l.gnu_property_sec) (DefaultStage.inj (eq.symm.trans of_))
    change found = none at same
    subst found
    exact write [] bounds
  obtain ⟨rows,write,_⟩ := issue []
  obtain ⟨_,write',pass⟩ := issue rows.val
  obtain rfl := core.result.Result.Ok.inj (DefaultStage.inj (write.symm.trans write'))
  exact ⟨of_,rows,write,pass rfl⟩

#print axioms absent
#print axioms scans
#print axioms fits
#print axioms prepare
#print axioms Input.once
#print axioms Prepared.settings
#print axioms Prepared.loads
#print axioms Calls.emptyResults
#print axioms passed
end DriverAddressPass
