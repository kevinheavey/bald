import DriverHeaderRowsReady
import DriverPcHosts

/-! The translated PC pair, after dropping the empty BSS. This supplies
real callee arguments for the consumed fields of the layout. Agreement
with the untranslated Rust record constructor is a separate boundary.
The caller provides its entry value and the unrelated layout fields. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderRows
open LoadStage DriverAddressPass DriverAddressPass.Route LayoutFinished DriverPcWritable
open DriverRoutePages (Copies)
open HeaderStage (Work)
open HeaderHandover (Layout)
open bald_layout_assign_addresses (AddressInputs)
open SystemLink.Meaning
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {σ : Type} [bald_output_header_layout.Foreign σ]
  {x : Layout (σ := σ)} {xs ys : Slice Step.Section} {s : Scans}
  {a : bald_layout_default_addresses.Addresses} {protect : Bool}
  {last : Slice FinishPages.Segment} {n : Std.Usize}
  {p : Selection} {i : AddressInputs (σ := Unit)} {ss : List Step.Section}
  {v : alloc.vec.Vec Seg.Segment} {after : Slice LoadBody.Id} {o : bald_layout_default_addresses.Options}
open LinkReference.Equivalence.DriverPositiveExample

/-- Supply the three placement and header premises of
DriverDeliveredHeaders.delivered at one stage pair. The placement
projection must use the coverage witness. No file or reader is given. -/
theorem supply {w : Work}
    (pass : Pass p i xs ys ss after v n o a s last)
    (kind : p.options.kind = .exec) (perm : p.options.execStack = false)
    (store : Stores x xs ys none stackPair s a.relro protect)
    (copy : Copies x last n i.headers_apart stackPair) (order : x.sections.order.val = after.val)
    (spare : x.image.spare_program_headers.val = 0)
    (fixed : x.image.pie = false) (machine : x.target.output_machine.val = 62)
    (seed : BaldStage.Addresses) (entry : seed.entry = x.image.entry_addr.val)
    (same : w.layout = writer x none) :
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ finish ≤ a.file.val, ∃ rs,
      Emitted w.layout (placedAt seed o ys a finish) rs ∧
      ∀ {τ : Type} [bald_output_section_headers.Foreign τ] {cfg : BaldStage.Settings}
        {l : BaldStage.Sections × BaldStage.Addresses} {size : Nat},
        l.1.outputs = xs.val.map staged → l.2 = placedAt seed o ys a finish →
        (w.tail.order.val.map SectionRows.number).Sublist (after.val.map LoadBody.number) →
        NoNotes w → finish ≤ w.base.val → HeaderPlan.Shaped w size →
        SectionRows.Returns τ w.tail → size ≤ Std.Usize.max → HeaderNote.Known cfg l.1 w →
        HeaderClaims.Ready τ cfg w l.1 l.2 size ∧ LayoutStage.Sited l.1.outputs l.2 ∧
        LayoutStage.Alone l.2 ∧ HeaderImage.Within w size := by
  obtain ⟨of_,finish,le,rs,sites,alone,e⟩ :=
    emitted pass kind perm store copy order spare fixed machine seed entry
  rw [← same] at e
  refine ⟨of_,finish,le,rs,e,?_⟩
  intro τ inst cfg l size outputs region kept notes split shaped returns mapped known
  rw [outputs,region]
  obtain ⟨r,b⟩ := ready e alone pass.input kept notes split shaped returns mapped known
  exact ⟨r,sites,alone,b⟩

#print axioms supply

/-- Only populate the fields used by the header call. In particular the
segment vector comes from pages.stated, not from a list of reference
program headers. The four-slot reservation is checked against the
translated mapped count and the separate header LOAD below. -/
def wire (base : Layout (σ := σ)) (ys : Slice Step.Section) (after : Slice LoadBody.Id)
    (last : Slice FinishPages.Segment) (a : bald_layout_default_addresses.Addresses)
    (scan : Scans) : Layout (σ := σ) :=
  { base with
    target := {base.target with lld := false, arch := .X86_64, output_machine := 62#u16}
    script := {base.script with script_phdrs := none}
    metadata := {base.metadata with gnu_property := none, sframe := none}
    sections := {base.sections with outsecs := ⟨over output ys⟩, order := ⟨after⟩}
    synthetic := {base.synthetic with
      interp_phdr := none, eh_hdr_sec := none
      tls := none, tp_addr := scan.pointer}
    dynamic := {base.dynamic with
      info := none, relro_addr := a.relro.address
      relro_offset := a.relro.offset, relro_size := a.relro.size}
    image := {base.image with
      segments := ⟨over exportSegment last⟩, load_align := 4096#u64
      phdr := false, openbsd_nobtcfi := false, openbsd_wxneeded := false, s390_pgste := false
      gnu_stack := stackPair.1, stack_exec := stackPair.2, pie := false, base := a.base
      phnum := 4#u64, spare_program_headers := 0#u64, note_segs := alloc.vec.Vec.new _} }

theorem wired (pass : Pass p i xs ys ss after v n o a s last)
    (base : Layout (σ := σ)) :
    let y := wire base ys after last a s
    Stores y xs ys none stackPair s a.relro true ∧
      Copies y last n i.headers_apart stackPair ∧ y.sections.order.val = after.val := by
  obtain ⟨has,_,_,nil⟩ := pass.calls.scan.emptyResults pass.input pass.flags
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,rfl⟩,
    ⟨?_,rfl,rfl,rfl,rfl,?_⟩,rfl⟩
  · exact Slice.from_val _ _
  · rw [nil]; rfl
  · rw [has]; cases s.tls <;> rfl
  · exact Slice.from_val _ _
  · rw [pass.count,pass.apart]; rfl

/-- An actual translated serial input run feeds arrange, assignment,
the two-entry directory order and the program-header writer. -/
theorem pc {out rows} (run : DriverPcHosts.Run PC.program out rows)
    (base : Layout (σ := σ)) (seed : BaldStage.Addresses) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last after finish rs,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks
        (over OrderCalls.given (DriverPcHosts.vector out)) (LayoutExample.link false) 62#u16 false () =
          ok (ids,over OrderCalls.given xs) ∧
      bald_layout_segment_numbers.drop_empty DriverPcHosts.unkept (over DriverPcHosts.numberedSection ys)
        ids () = ok after ∧ after.val = ids.val.take 2 ∧ after.val.length = 2 ∧
      Pass PC.program (site ids.slice) xs ys DriverPcHosts.Actual.ordered after.slice v n o a scan last ∧
      finish ≤ a.file.val ∧
      let x := wire base ys after.slice last a scan
      let placed := placedAt {seed with entry := base.image.entry_addr.val} o ys a finish
      bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
      LayoutStage.Sited (xs.val.map staged) placed ∧ LayoutStage.Alone placed ∧
      Emitted (writer x none) placed rs := by
  obtain ⟨ids,xs,ys,v,n,o,a,arranged,_,_,⟨kept,scan,last,drop,two,len,pass⟩,_⟩ :=
    run.pc_coverage seed
  obtain ⟨store,copy,order⟩ := wired pass base
  obtain ⟨_,_,_,_,_,_,kind,perm⟩ := DriverPcWritable.request
  obtain ⟨of_,finish,le,rs,sites,alone,shown⟩ :=
    emitted pass kind perm store copy order rfl rfl rfl {seed with entry := base.image.entry_addr.val} rfl
  exact ⟨ids,xs,ys,v,n,o,a,scan,last,kept,finish,rs,arranged,drop,two,len,pass,le,of_,sites,alone,shown⟩

#print axioms wire
#print axioms wired
#print axioms pc
end DriverHeaderRows
