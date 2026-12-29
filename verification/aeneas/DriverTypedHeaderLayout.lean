import DriverTypedHeader
import DriverPcRetentionLayout

/-! Interpret the static constructor projection at the translated header
consumer. The input is the PC pass with the same static choices as
DriverPcRetentionLayout.fill. The unobserved fields are arbitrary. -/
open Aeneas Aeneas.Std Result
namespace DriverTypedHeader
open DriverPcWritable DriverAddressPass LoadStage
open DriverRoutePages (Copies)
open HeaderHandover (Layout)
open scoped DriverAddressPass.Route

variable {σ : Type} [bald_output_header_layout.Foreign σ]

abbrev Segment := bald_output_header_layout.bald_layout_placement.Segment
abbrev Payload (M : Type) :=
  Value HeaderHandover.From.Arch HeaderHandover.From.Section HeaderHandover.From.Id Segment M

/-- Read from the actual Layout, including the entire metadata record. -/
def observe (x : Layout (σ := σ)) :=
  Fields.mk x.target.lld x.target.arch x.target.output_machine.val
    x.script.script_phdrs.isSome x.sections.outsecs.val x.sections.order.val
    x.synthetic.eh_hdr_sec.isSome x.synthetic.interp_phdr.isSome x.synthetic.tls.isSome
    x.synthetic.tp_addr.val x.dynamic.info.isSome x.dynamic.relro_addr.val
    x.dynamic.relro_offset.val x.dynamic.relro_size.val x.image.segments.val
    x.image.phnum.val x.image.spare_program_headers.val x.image.stack_exec
    (x.image.gnu_stack.map (·.val)) x.image.s390_pgste x.image.openbsd_nobtcfi
    x.image.openbsd_wxneeded x.image.phdr x.image.load_align.val
    x.image.note_segs.val.length x.metadata

def source (base : Layout (σ := σ)) (ys : Slice Step.Section) (after : Slice LoadBody.Id)
    (s : Scans) (r : bald_layout_default_addresses.Relro) (segs : Slice FinishPages.Segment) :=
  Source.mk (ys.val.map output) after.val
    { base.metadata with gnu_property := none, sframe := none } s.pointer.val
    (segs.val.map exportSegment) r.address.val r.offset.val r.size.val 4 0 stackPair.2 false

private noncomputable def returned {α : Type} (r : Result α) : Option α := by
  classical
  exact if h : ∃ v, r = ok v then some h.choose else none

private theorem returned_ok {α : Type} (x : α) : returned (ok x) = some x := by
  have h : ∃ v, ok x = ok v := ⟨x,rfl⟩
  rw [returned, dite_eq_left h, DefaultStage.inj h.choose_spec.symm]

/-- Partial interpretation at the one call site. Check the borrowed
vector and all scalar operands before running translated stated. -/
noncomputable def stated {M : Type} (segs : Slice FinishPages.Segment)
    (xs : List (Payload M)) (page : Nat) (single : Bool) (arch : Payload M) :
    Option (Nat × List (Payload M)) := by
  classical
  exact if xs = (segs.val.map exportSegment).map .segment ∧ page = 4096 ∧
      single = false ∧ arch = .arch .X86_64 then
    (returned (bald_layout_assign_finish.pages.stated segs 4096#u64 false false .X86_64)).map
      fun (n, last) => (n.val, (last.val.map exportSegment).map .segment)
  else none

/-- The output is constrained solely by the projected constructor run
after renumbering. No final segment vector is supplied to this relation. -/
def Executes (base x : Layout (σ := σ)) (ys : Slice Step.Section)
    (ids after : Slice LoadBody.Id) (s : Scans) (a : bald_layout_default_addresses.Addresses) : Prop :=
  ∃ moved, bald_layout_segment_numbers.renumber_segments
      (over LayoutHanded.numbered a.segments.slice) ids after = ok moved ∧
    let segs := over LayoutHanded.finished moved
    DriverHeaderJoin.run DriverHeaderJoin.moves DriverHeaderJoin.records
      (DriverHeaderJoin.inputs (prepare (source base ys after s a.relro segs))
        (.arch .X86_64) (some 0)) (stated segs) = some (encode (observe x))

/-- A concrete realization of the static projection. -/
def install (base : Layout (σ := σ)) (ys : Slice Step.Section) (after : Slice LoadBody.Id)
    (s : Scans) (r : bald_layout_default_addresses.Relro) (last : Slice FinishPages.Segment) :
    Layout (σ := σ) :=
  { base with
    target := { base.target with lld := false, arch := .X86_64, output_machine := 62#u16 }
    script := { base.script with script_phdrs := none }
    sections := { base.sections with outsecs := ⟨over output ys⟩, order := ⟨after⟩ }
    synthetic := { base.synthetic with
      eh_hdr_sec := none, interp_phdr := none, tls := none, tp_addr := s.pointer }
    dynamic := { base.dynamic with
      info := none, relro_addr := r.address, relro_offset := r.offset, relro_size := r.size }
    image := { base.image with
      segments := ⟨over exportSegment last⟩, load_align := 4096#u64, phdr := false,
      s390_pgste := false, openbsd_nobtcfi := false, openbsd_wxneeded := false,
      gnu_stack := stackPair.1, stack_exec := stackPair.2, note_segs := alloc.vec.Vec.new _,
      phnum := 4#u64, spare_program_headers := 0#u64 }
    metadata := { base.metadata with gnu_property := none, sframe := none } }

/-- Characterize the complete observation, including fields beyond
Stores and Copies. The translated pass supplies the borrow result. -/
theorem executes_iff {p i xs ys ss after v n o a scan last}
    (pass : Pass p i xs ys ss after v n o a scan last) (base x : Layout (σ := σ)) :
    Executes base x ys i.order after scan a ↔
      observe x = observe (install base ys after scan a.relro last) := by
  obtain ⟨moved,renumber,pages⟩ := pass.calls.segments
  let segs := over LayoutHanded.finished moved
  have call (M : Type) :
      stated (M := M) segs ((segs.val.map exportSegment).map .segment) 4096 false (.arch .X86_64) =
        some (4096, (last.val.map exportSegment).map .segment) := by
    change bald_layout_assign_finish.pages.stated segs _ _ _ _ = _ at pages
    simp only [stated, pages, and_self, ite_true, returned_ok]
    rfl
  have h := projected (source base ys after scan a.relro segs) (.X86_64 : HeaderHandover.From.Arch)
    (some 0) (stated segs) (last.val.map exportSegment) (call _) (observe x)
  have same : result (source base ys after scan a.relro segs) (.X86_64 : HeaderHandover.From.Arch)
      (some 0) (last.val.map exportSegment) = observe (install base ys after scan a.relro last) := by
    simp only [result, source, observe, install, Fields.mk.injEq]
    repeat' first | exact True.intro | rfl | exact (Slice.from_val _ _).symm | constructor
  rw [← same]
  constructor
  · rintro ⟨other,eq,run⟩
    obtain rfl := DefaultStage.inj (renumber.symm.trans eq)
    exact h.mp run
  · exact fun e => ⟨moved, renumber, h.mpr e⟩

/-- In particular, every pass admits a successful projected run. -/
theorem realized {p i xs ys ss after v n o a scan last}
    (pass : Pass p i xs ys ss after v n o a scan last) (base : Layout (σ := σ)) :
    Executes base (install base ys after scan a.relro last) ys i.order after scan a :=
  (executes_iff pass base _).mpr rfl

private theorem absent {α : Type} {x : Option α} (h : x.isSome = false) : x = none := by
  cases x <;> simp_all

private theorem stack {x : Option Std.U64} (h : x.map (·.val) = some 0) :
    x = some 0#u64 := by
  cases x with
  | none => cases h
  | some u => exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj h))

/-- The copy obligations on an arbitrary consumer input follow from
the constructor projection. Use the scan for the empty note and TLS
results, and the mapped count for the reservation. -/
theorem copies {p i xs ys ss after v n o a scan last}
    (pass : Pass p i xs ys ss after v n o a scan last) {base x : Layout (σ := σ)}
    (run : Executes base x ys i.order after scan a) :
    Stores x xs ys none stackPair scan a.relro true ∧ Copies x last n i.headers_apart stackPair ∧
    x.sections.order.val = after.val ∧ x.image.spare_program_headers.val = 0 ∧
    x.target.output_machine = 62#u16 := by
  obtain ⟨no,_,_,nil⟩ := pass.calls.scan.emptyResults pass.input pass.flags
  have eq := (executes_iff pass base x).mp run
  simp only [observe, install, Fields.mk.injEq] at eq
  obtain ⟨gnu,arch,machine,script,sections,order,frame,interp,tls,pointer,info,
    addr,off,size,segs,count,spare,exec,slot,pgste,nobtcfi,wx,phdr,page,notes,metadata⟩ := eq
  refine ⟨⟨gnu,arch,pgste,absent info,absent script,?_,absent frame,?_,absent interp,
    sections.trans (Slice.from_val _ _),Prod.ext (stack slot) exec,
    UScalar.eq_of_val_eq addr,UScalar.eq_of_val_eq off,UScalar.eq_of_val_eq size,?_,?_,
    UScalar.eq_of_val_eq pointer⟩,
    ⟨segs.trans (Slice.from_val _ _),UScalar.eq_of_val_eq page,phdr,nobtcfi,wx,?_⟩,
    order,spare,UScalar.eq_of_val_eq machine⟩
  · rw [metadata]
  · rw [metadata]
  · rw [nil]; exact notes
  · rw [no]; simpa using tls
  · rw [count,pass.count,spare,pass.apart]; rfl

open Relr.Dynamic Relr.Dynamic.Place
open SystemLink.Stages (Setting)
open LayoutFinished LayoutOrdinary LayoutStage

/-- Feed the same projected result to both translated header calls.
The caller supplies a pass and the original writer policy premises. -/
theorem headers {p i xs ys ss after v n o a scan last}
    (pass : Pass p i xs ys ss after v n o a scan last) (base : Layout (σ := σ))
    (kind : p.options.kind = .exec) (perm : p.options.execStack = false)
    (seed : BaldStage.Addresses) (still : Bool) :
    ∃ x : Layout (σ := σ), Executes base x ys i.order after scan a ∧
      bald_output_header_layout.of x = ok (HeaderSections.passed x none) ∧
      ∃ finish ≤ a.file.val, ∃ rows,
        bald_output_program_headers.program_headers (writer x none) = ok (.Ok rows) ∧
        Passed (Setting.of p still) o a.relro xs ys i.order (writer x none) (placedAt seed o ys a finish)
          rows.val (DriverAddressPass.image (placedAt seed o ys a finish) scan rows.val) [] := by
  have run := realized pass base
  obtain ⟨store,copy,order,spare,_⟩ := copies pass run
  exact ⟨_,run,pass.headers kind perm store copy order spare seed still⟩

#print axioms executes_iff
#print axioms realized
#print axioms copies
#print axioms headers
end DriverTypedHeader
