import DriverHeaderTransport
import DriverPcWritableHeaders

/-! Static GNU x86-64 finish after PC placement. The incoming sections,
order, RELRO and renumbered segments come from the same pass. The caller
supplies static metadata and the fields outside the constructor slice.
The copy proof applies to every layout observed at this return. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderTransport
open DriverPcWritable DriverAddressPass DriverAddressPass.Route
open LoadStage LayoutFinished LayoutOrdinary
open HeaderHandover (Layout)
open SystemLink.Meaning
open SystemLink.Stages (Setting)
open bald_layout_assign_addresses (AddressInputs)
open DriverTypedHeader

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

abbrev Segment := bald_output_header_layout.bald_layout_placement.Segment
variable {σ : Type} [bald_output_header_layout.Foreign σ]

abbrev Metadata := bald_output_header_layout.bald_layout_types.MetadataLayout (σ := σ)
abbrev View := Fields HeaderHandover.From.Arch HeaderHandover.From.Section
  HeaderHandover.From.Id Segment (Metadata (σ := σ))

def observe (x : Layout (σ := σ)) : View (σ := σ) :=
  ⟨x.target.lld, x.target.arch, x.target.output_machine.val, x.script.script_phdrs.isSome,
   x.sections.outsecs.val, x.sections.order.val, x.synthetic.eh_hdr_sec.isSome,
   x.synthetic.interp_phdr.isSome, x.synthetic.tls.isSome, x.synthetic.tp_addr.val,
   x.dynamic.info.isSome, x.dynamic.relro_addr.val, x.dynamic.relro_offset.val,
   x.dynamic.relro_size.val, x.image.segments.val, x.image.phnum.val,
   x.image.spare_program_headers.val, x.image.stack_exec, x.image.gnu_stack.map (·.val),
   x.image.s390_pgste, x.image.openbsd_nobtcfi, x.image.openbsd_wxneeded,
   x.image.phdr, x.image.load_align.val, x.image.note_segs.val.length, x.metadata⟩

def source (ys : Slice Step.Section) (after : Slice LoadBody.Id) (s : Scans)
    (a : bald_layout_default_addresses.Addresses) (n : Std.Usize) (apart : Bool)
    (m : Metadata (σ := σ)) (moved : Slice SegmentNumbers.Segment) :
    Source HeaderHandover.From.Section HeaderHandover.From.Id Segment (Metadata (σ := σ)) :=
  ⟨ys.val.map output, after.val, m, s.pointer.val,
   (over LayoutHanded.finished moved).val.map exportSegment,
   a.relro.address.val, a.relro.offset.val, a.relro.size.val,
   n.val + stackPair.1.isSome.toNat + apart.toNat, 0, stackPair.2, false⟩

def pages (moved : Slice SegmentNumbers.Segment) : Option (Nat × List Segment) :=
  match (bald_layout_assign_finish.pages.stated (over LayoutHanded.finished moved)
      4096#u64 false false .X86_64).match with
  | .ok (page,segs) => some (page.val,segs.val.map exportSegment)
  | _ => none

variable {p : Selection} {i : AddressInputs (σ := Unit)} {xs ys : Slice Step.Section}
  {ss : List Step.Section} {after : Slice LoadBody.Id} {v : alloc.vec.Vec Seg.Segment}
  {n : Std.Usize} {o : bald_layout_default_addresses.Options}
  {a : bald_layout_default_addresses.Addresses} {s : Scans} {last : Slice FinishPages.Segment}
  {m : Metadata (σ := σ)} {x : Layout (σ := σ)}

/-- The join reads the actual mutable operand of stated. There is no
parameter for the output of stated or for a separate header image. -/
def Returned (i : AddressInputs (σ := Unit)) (ys : Slice Step.Section)
    (after : Slice LoadBody.Id) (n : Std.Usize) (a : bald_layout_default_addresses.Addresses)
    (s : Scans) (m : Metadata (σ := σ)) (x : Layout (σ := σ)) : Prop :=
  ∃ moved, bald_layout_segment_numbers.renumber_segments
      (over LayoutHanded.numbered a.segments.slice) i.order after = ok moved ∧
    Joined (source ys after s a n i.headers_apart m moved) .X86_64 (pages moved) (observe x)

/-- All completions agree on the observed fields, even when the
unobserved parts of their layouts differ. -/
theorem Returned.unique {y : Layout (σ := σ)}
    (left : Returned i ys after n a s m x) (right : Returned i ys after n a s m y) :
    observe x = observe y := by
  obtain ⟨u,ru,hx⟩ := left
  obtain ⟨w,rw,hy⟩ := right
  obtain rfl : u = w := DefaultStage.inj (ru.symm.trans rw)
  exact (faithful _ _).mp (Option.some.inj (hx.symm.trans hy))

private theorem absent {α : Type} {z : Option α} (h : z.isSome = false) : z = none := by
  cases z <;> simp_all

private theorem stack {z : Option Std.U64} (h : z.map (·.val) = some 0) : z = some 0#u64 := by
  cases z with
  | none => contradiction
  | some u => exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj h))

theorem handoff (pass : Pass p i xs ys ss after v n o a s last)
    (property : m.gnu_property = none) (frame : m.sframe = none)
    (returned : Returned i ys after n a s m x) :
    Stores x xs ys none stackPair s a.relro true ∧
    DriverRoutePages.Copies x last n i.headers_apart stackPair ∧
    x.sections.order.val = after.val ∧ x.image.spare_program_headers.val = 0 ∧
    x.target.output_machine.val = 62 := by
  obtain ⟨before,renumber,stated⟩ := pass.calls.segments
  obtain ⟨moved,run,h⟩ := returned
  obtain rfl : moved = before := DefaultStage.inj (run.symm.trans renumber)
  have call : pages moved = some (4096,last.val.map exportSegment) := by
    unfold pages
    rw [stated]
    rfl
  have e := (joined_iff _ _ call _).mp h
  simp only [observe, result, source, Fields.mk.injEq] at e
  obtain ⟨gnu,arch,machine,script,sections,order,eh,interp,tls,pointer,info,address,offset,
    size,segs,count,spare,exec,slot,pgste,nobtcfi,wx,phdr,align,notes,metadata⟩ := e
  obtain ⟨no,_,_,nil⟩ := pass.calls.scan.emptyResults pass.input pass.flags
  refine ⟨⟨gnu,arch,pgste,absent info,absent script,?_,absent eh,?_,absent interp,sections,
    Prod.ext (stack slot) exec,UScalar.eq_of_val_eq address,UScalar.eq_of_val_eq offset,
    UScalar.eq_of_val_eq size,?_,?_,UScalar.eq_of_val_eq pointer⟩,
    ⟨segs,UScalar.eq_of_val_eq align,phdr,nobtcfi,wx,?_⟩,order,spare,machine⟩
  · rw [metadata,property]
  · rw [metadata,frame]
  · rw [notes,nil]; rfl
  · simp [tls,no]
  · rw [spare,Nat.add_zero]; exact count

theorem headers (pass : Pass p i xs ys ss after v n o a s last)
    (kind : p.options.kind = .exec) (perm : p.options.execStack = false)
    (property : m.gnu_property = none) (frame : m.sframe = none)
    (returned : Returned i ys after n a s m x)
    (seed : BaldStage.Addresses) (still : Bool) :
    bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
    ∃ finish ≤ a.file.val, ∃ rows, bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
      Passed (Setting.of p still) o a.relro xs ys i.order (writer x none) (placedAt seed o ys a finish)
        rows.val (DriverAddressPass.image (placedAt seed o ys a finish) s rows.val) [] := by
  obtain ⟨store,copy,order,spare,_⟩ := handoff pass property frame returned
  exact pass.headers kind perm store copy order spare seed still

/-- Reify the observed return in the consumer's Rust type. Unobserved
fields are left alone. The only segment writer here is stated, called
after renumbering, and its returned alignment is used with its vector. -/
def finish (i : AddressInputs (σ := Unit)) (ys : Slice Step.Section)
    (after : Slice LoadBody.Id) (n : Std.Usize) (a : bald_layout_default_addresses.Addresses)
    (s : Scans) (base : Layout (σ := σ)) : Result (Layout (σ := σ)) := do
  let moved ← bald_layout_segment_numbers.renumber_segments
    (over LayoutHanded.numbered a.segments.slice) i.order after
  let (page,last) ← bald_layout_assign_finish.pages.stated (over LayoutHanded.finished moved)
    4096#u64 false false .X86_64
  ok { base with
    target := { base.target with lld := false, arch := .X86_64, output_machine := 62#u16 }
    script := { base.script with script_phdrs := none }
    sections := { base.sections with outsecs := ⟨over output ys⟩, order := ⟨after⟩ }
    synthetic := { base.synthetic with
      eh_hdr_sec := none, interp_phdr := none, tls := none,
      tp_addr := s.pointer }
    dynamic := { base.dynamic with
      info := none, relro_addr := a.relro.address,
      relro_offset := a.relro.offset, relro_size := a.relro.size }
    image := { base.image with
      segments := ⟨over exportSegment last⟩, load_align := page, phdr := false,
      s390_pgste := false, openbsd_nobtcfi := false, openbsd_wxneeded := false,
      gnu_stack := stackPair.1, stack_exec := stackPair.2, note_segs := alloc.vec.Vec.new _,
      phnum := ⟨BitVec.ofNat 64 (n.val + 1 + i.headers_apart.toNat)⟩, spare_program_headers := 0#u64 } }

/-- Existence needs no assumptions on the previous image. The result of
the projected finish and the argument of both translated consumers are
indexed by one and the same layout. -/
theorem produced (pass : Pass p i xs ys ss after v n o a s last)
    (kind : p.options.kind = .exec) (perm : p.options.execStack = false)
    (base : Layout (σ := σ)) (property : base.metadata.gnu_property = none)
    (frame : base.metadata.sframe = none) (seed : BaldStage.Addresses) (still : Bool) :
    ∃ x, finish i ys after n a s base = ok x ∧ Returned i ys after n a s base.metadata x ∧
      bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
      ∃ end_ ≤ a.file.val, ∃ rows,
        bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
        Passed (Setting.of p still) o a.relro xs ys i.order (writer x none) (placedAt seed o ys a end_)
          rows.val (DriverAddressPass.image (placedAt seed o ys a end_) s rows.val) [] := by
  obtain ⟨moved,run,stated⟩ := pass.calls.segments
  have call : pages moved = some (4096,last.val.map exportSegment) := by
    unfold pages
    rw [stated]
    rfl
  suffices ∃ x, finish i ys after n a s base = ok x ∧ Returned i ys after n a s base.metadata x by
    obtain ⟨x,done,h⟩ := this
    exact ⟨x,done,h,headers pass kind perm property frame h seed still⟩
  unfold finish
  rw [run,bind_ok,stated,bind_ok]
  refine ⟨_,rfl,moved,run,(joined_iff _ _ call _).mpr ?_⟩
  simp only [observe,result,source,pass.count,pass.apart,Fields.mk.injEq]
  repeat' first | constructor | exact Slice.from_val _ _

#print axioms Returned.unique
#print axioms produced
#print axioms handoff
#print axioms headers
end DriverHeaderTransport
