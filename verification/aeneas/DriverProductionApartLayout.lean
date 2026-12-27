import Addressed
import StageOrderInputs
import LayoutImages
import DriverWritersStatic
import DriverWriterSeparation

/-! The ordinary assignment returns file_data_end, including unloaded sections.
Recover the earlier loaded end from the proof of that very call. Neither
the caller nor the header writer has to supply this intermediate cursor. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionApart
open LoadStage LayoutStage
open SystemLink.Stages (LayoutImage)
open bald_layout_default_addresses (Options Link)
open DriverWriters

structure Output where
  sections : BaldStage.Sections
  order : alloc.vec.Vec OrderCalls.Given.Id
  last : Slice Step.Section
  addresses : bald_layout_default_addresses.Addresses
  tls : Option Out.Segment
  header : bald_output_program_headers.ElfHeaderLayout
  rows : alloc.vec.Vec HeaderRows.Phdr

namespace Output
variable (x : Output)

def dataEnd := x.addresses.file.val
def base := (x.dataEnd + 7) / 8 * 8
def front := 64 + 56 * x.header.phnum.val

def atEnd (z : Nat) : BaldStage.Addresses where
  outputs := x.last.val.map staged
  segments := x.addresses.segments.val.map (fun g => final (DefaultCalls.mapped g))
  page := x.header.load_align.val
  headers := x.front
  finish := z
  index := none
  tls := x.tls
  values _ _ := 0
  entry := 0

def image (z : Nat) : LayoutImage :=
  ⟨((x.atEnd z).outputs.map LayoutPlaces.place).toArray,x.rows.val.map LayoutHeaders.shown,z,0⟩

/-- The intermediate sections are needed only to recover where an unloaded
section was placed. The driver exposes the final sections. -/
structure Located (z : Nat) : Prop where
  sited : Sited x.sections.outputs (x.atEnd z)
  drawn : LayoutPlaces.Drawn (x.atEnd z) (x.image z)
  checked : DriverExtent.Checked (x.image z) (LayoutPlaces.rooms (fun _ => {}) x.sections.outputs)
  count : (x.image z).table.2 = 56 * x.header.phnum.val
  placed : ∃ earlier, FilePlaces.Placed earlier (over DefaultCalls.filed x.last) x.order.slice z x.dataEnd
  distinct : ∀ k ∈ x.sections.frames, x.sections.note ≠ some k ∧ k ∉ x.sections.metadata

end Output

/-- The header table may lose a row after assignment. Check the actual
returned count against the space reserved by the options call. -/
def overlap (g : DefaultCalls.Given.Segment) : bald_layout_section_overlap.bald_layout_placement.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset,
    filesz := g.filesz, memsz := g.memsz, align := g.align }

theorem reservation {x : Output} {link : Link} {outs : Slice Step.Section} {o : Options}
    (options : bald_layout_default_addresses.options link (over DefaultCalls.given outs) = ok (some o))
    (initial : Std.U64) (phdr required : Bool) (some_ : phdr = true → 1 ≤ initial.val)
    (fits : ∀ s ∈ (over overlap x.addresses.segments.slice).val, s.offset.val + s.filesz.val < 2 ^ 64)
    (size : link.headers.val = 64 + 56 * initial.val)
    (made : bald_layout_section_overlap.header_table (over overlap x.addresses.segments.slice)
      (64#u64,link.headers) (phdr,required) initial = ok (x.header.phdr,x.header.phnum)) :
    x.front ≤ o.headers.val := by
  obtain ⟨v,got,good,-⟩ := OrdinaryOptions.options_exact link (over DefaultCalls.given outs)
  have given := (good o (DefaultStage.inj (got.symm.trans options))).1
  obtain ⟨b,n,run,count,-⟩ := Addressed.table_mapped (over overlap x.addresses.segments.slice)
    64#u64 link.headers phdr required initial some_ fits
  obtain ⟨_,e⟩ := Prod.mk.inj (DefaultStage.inj (run.symm.trans made))
  unfold Output.front
  rw [given.headers,size,← e]
  omega

/-- Inputs and return equations at the ordinary call sites. The two generated
Foreign interfaces for binning and ordering are independent. -/
structure Run (x : Output) (σ τ F : Type) [bald_output_apply_types.Foreign σ]
    [bald_layout_builtin_order.Foreign τ] where
  d : BaldStage.Demand
  sizes : List Nat
  m : BaldStage.Match
  b : BaldStage.Binding σ
  t : BaldStage.Target
  g : BaldStage.Plan
  arranged : BaldStage.Arranged d sizes x.sections m b t g
  merged : BaldStage.Merged x.sections m b t g
  outs : Slice Step.Section
  same : x.sections.outputs = outs.val.map staged
  unwind : Step.Section → Bool
  profiles : StageOrderInputs.Facts g t outs unwind
  bins : StageOrderInputs.Binned outs
  live : ∃ p, p ∈ g.parts t
  link : Link
  o : Options
  r : bald_layout_segments.Grouping
  options : bald_layout_default_addresses.options link (over DefaultCalls.given outs) = ok (some o)
  page : 4096 ∣ link.page.val
  word : Relr.Dynamic.Place.valid link.word.val
  grouping : r.inserted = false ∧ r.rosegment = true
  total : SectionKeys.Total τ
  rules : OrderCalls.Given.Rules
  native : RankLink.Native link.now (OrderCalls.rules rules)
  traits : Step.Section → bald_layout_builtin_step.plain.Traits
  tests : ∀ s, bald_layout_builtin_step.relro.in_relro_for s link.now false = ok (traits s).relro ∧
    bald_layout_builtin_step.relro.has_lazy_header s = ok (traits s).lazy
  inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)
  inputs : F
  ranks : NotePlaces.Total (inst.call_once inputs ())
  sorted : Slice Step.Section
  arrange : bald_layout_default_order.arrange (σ := Unit) inst (over OrderCalls.given outs) rules 62#u16 false inputs =
    ok (x.order,over OrderCalls.given sorted)
  segments : alloc.vec.Vec Seg.Segment
  grouped_ : bald_layout_segments.default_segments (over grouped sorted) x.order.slice r = ok segments
  arg : alloc.vec.Vec DefaultCalls.Given.Segment
  forwarded : arg.val = segments.val.map DefaultCalls.back
  assign : bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given sorted) x.order.slice arg o =
    ok (.Ok x.addresses,over DefaultCalls.given x.last)
  low : x.addresses.memory.val < 2^47
  pages : Paged (x.atEnd 0) (UScalar.val (ty := .U64) o.pages.load)
  reserved : x.front ≤ o.headers.val
  loaded : (x.atEnd 0).segments ≠ []
  outputs : (x.atEnd 0).outputs = x.header.outsecs.val.map LayoutRows.out
  loads : (x.atEnd 0).segments = x.header.segments.val.map HeaderStage.segment
  block : (x.atEnd 0).block = x.header.tls.map HeaderStage.threadHeader
  arch : x.header.arch = .X86_64
  script : x.header.script_phdrs = none
  pgste : x.header.s390_pgste = false
  align : ∃ k < 47, x.header.load_align.val = 2 ^ k
  limits : ∀ s ∈ x.header.segments.val, s.paddr = s.vaddr ∧ s.vaddr.val + s.memsz.val < 2 ^ 47 ∧
    s.filesz.val ≤ s.memsz.val ∧ s.offset.val < 2 ^ 47 ∧ ∃ k < 47, s.align.val = 0 ∨ s.align.val = 2 ^ k
  relro : ∀ r, x.header.relro = some r → r.offset.val < 2 ^ 47 ∧ r.addr.val + r.size.val < 2 ^ 47
  tls : ∀ t, x.header.tls = some t → t.paddr = t.vaddr
  leaders : ∀ id : Std.U32, x.header.gnu_property_sec = some id ∨ x.header.eh_hdr_sec = some id ∨
    x.header.sframe_sec = some id → id.val < x.header.outsecs.val.length
  small : x.header.segments.val.length + x.header.note_segments.val.length + x.header.outsecs.val.length < 2 ^ 31
  present : HeaderKinds.Present x.header
  few : x.header.phnum.val < 2^16
  planned : x.header.phnum.val = HeaderKinds.total x.header + x.header.spare_program_headers.val
  headers : bald_output_program_headers.program_headers x.header = ok (.Ok x.rows)

theorem Run.located {x : Output} {σ τ F : Type} [bald_output_apply_types.Foreign σ]
    [bald_layout_builtin_order.Foreign τ] (h : Run x σ τ F) : ∃ z, x.Located z := by
  have pre := StageOrderInputs.readyFromStages h.arranged h.merged h.same h.profiles h.bins h.live
    h.options h.page h.word h.grouping
  obtain ⟨order,sorted,run,spec⟩ := OrdinaryStage.placed h.total h.native h.tests pre h.inst h.inputs h.ranks false
  obtain ⟨e,f⟩ := Prod.mk.inj (DefaultStage.inj (run.symm.trans h.arrange))
  have back (s : Slice Step.Section) : over OrderCalls.taken (over OrderCalls.given s) = s :=
    DefaultCalls.over_over (fun _ => rfl) s
  have eq : sorted = h.sorted := by rw [← back sorted,f,back]
  rw [e,eq] at spec
  obtain ⟨earlier,last,finish,_,_,_,out,-,-,-,-,-,-,placed,all_⟩ :=
    spec _ _ _ _ h.grouped_ h.forwarded h.assign h.low
  have eq' : last = x.last := by rw [← DefaultStage.taken_given last,← out,DefaultStage.taken_given]
  rw [eq'] at all_ placed
  let a := x.atEnd finish.val
  have pages : Paged a (UScalar.val (ty := .U64) h.o.pages.load) :=
    ⟨h.pages.small,h.pages.divides,h.pages.valid⟩
  obtain ⟨sited,alone,-⟩ := all_ a rfl rfl rfl pages h.reserved
  rw [← h.same] at sited
  have loads : a.segments = x.header.segments.val.map HeaderStage.segment := h.loads
  have usual : HeaderRows.Usual x.header := {
    arch := h.arch, script := h.script, pgste := h.pgste, align := h.align, loads := h.limits,
    relro := h.relro, tls := h.tls, present := h.leaders, small := h.small
    sorted := by
      have order := alone.pages
      unfold BaldStage.Addresses.loads at order
      rw [loads,List.map_map,List.pairwise_map] at order
      have pos : 0 < a.page := by
        obtain ⟨k,-,e⟩ := h.align
        exact Nat.lt_of_lt_of_eq (Nat.two_pow_pos k) e.symm
      refine order.imp fun {s t} sep => ?_
      have : s.vaddr.val + s.memsz.val ≤ t.vaddr.val :=
        Nat.le_trans (Relr.Dynamic.Place.aligned _ _ pos).1 sep
      omega
    phdr := fun _ => by
      obtain ⟨g,mem,zero,big⟩ := alone.front h.loaded
      rw [loads] at mem
      obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mem
      have zero : s.offset.val = 0 := zero
      have big : 64 + 56 * x.header.phnum.val ≤ s.filesz.val := big
      exact ⟨s,ms,by omega,by omega⟩ }
  obtain ⟨rows,made,kinds,count⟩ := HeaderKinds.usual_headers usual h.present h.few h.planned
  obtain rfl : rows = x.rows := by simpa using made.symm.trans h.headers
  have written : LayoutImages.Written x.header a x.rows.val (x.image finish.val) :=
    ⟨usual,kinds,rfl,h.loads,rfl,pages.small,h.block,h.outputs,rfl,rfl⟩
  have drawn := LayoutImages.drawn written alone sited
  have len : (x.image finish.val).table.2 = 56 * x.header.phnum.val := by
    simp only [LayoutImage.table,Output.image,List.length_map,count]
  refine ⟨finish.val,sited,drawn,⟨LayoutPlaces.mapped sited drawn,
    LayoutPlaces.paged sited drawn pages.small written.pos alone.pages alone.extent,?_⟩,
    len,⟨earlier |> over DefaultCalls.filed,placed⟩,h.arranged.notes⟩
  obtain ⟨g,mem,_,big⟩ := alone.front h.loaded
  rw [len]
  change a.headers ≤ a.finish
  have pos : 0 < a.headers := Nat.add_pos_left (by decide : 0 < 64) _
  have end_ := alone.extent (a.program g) (List.mem_map_of_mem mem) (show g.filesz.val ≠ 0 by omega)
  have : (a.program g).segment.filesz = g.filesz.val := rfl
  omega

#print axioms reservation
#print axioms Run.located
end DriverProductionApart
