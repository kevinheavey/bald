import DriverHeaderTailInputs
import DriverHeaderTailRows
import HeaderSections

/-! One extent and one Work for the GNU pair. The program-header join
can use the equality to the writer of HeaderSections.passed, the exact
order, and the note vector equality below. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent HeaderHandover
open SystemLink.Stages (LayoutRoom LayoutImage Place)
open DriverWriters (Group Plan)
variable {δ μ : Type} [bald_output_header_layout.Foreign δ] [bald_output_apply_types.Foreign μ]
    {l : Layout (σ := δ)} {g : GlobalsOf δ} {strip : Bool}
    {x : BaldStage.Program μ} {s : BaldStage.Sections} {a : BaldStage.Addresses}

theorem noteVector (p : Payload δ) :
    (notes l p).outsecs.val = (elf l).outsecs.val.map (asNote ∘ LayoutRows.out) := by
  simp only [notes,sections,over,Slice.from_val,List.map_map]

theorem writer (info : l.dynamic.info = none) (interp : l.synthetic.interp_phdr = none) :
    elf l = given (HeaderSections.passed l none) := by
  simp [elf,HeaderSections.passed,HeaderSections.tables,info,interp,HeaderHandover.written]

set_option maxHeartbeats 1800000 in
theorem pc (ν : Type) [bald_output_notes.Foreign ν] (h : Inputs strip x s a l g) :
    let r := request l g strip
    ∃ z, run r = ok z ∧ Exact r z ∧ DriverHeaderShape.Directory r z ∧
      x.settings.finish.strip = (if r.strip then .all else .nothing) ∧
      ∀ (p : Payload δ) (rooms : Array LayoutRoom) (image : LayoutImage)
        (writer : LayoutRoom → Place → Group),
      let w := work l g strip z p
      let plan := Plan.mk rooms image writer z.tables.symtab_off.val z.size.val
      Joined x.settings s w plan.size ∧ Agreement w.tail ∧
      bald_output_header_layout.of l = ok (HeaderHandover.written l none) ∧
      w.layout = given (HeaderSections.passed l none) ∧ w.layout.arch = .X86_64 ∧
      w.tail.order.val = l.sections.order.val ∧
      w.notes.outsecs.val = w.layout.outsecs.val.map (asNote ∘ LayoutRows.out) ∧
      (∀ q, work l g strip z q = w) ∧
      extent r = some plan.size ∧ plan.base = w.base.val ∧ a.finish ≤ w.base.val ∧
      w.base.val ≤ plan.size ∧ plan.size = w.shoff.val + 64 * w.shnum.val ∧
      (image.finish = a.finish → DriverExtent.Checked image rooms →
        image.files rooms = true → plan.Checked) := by
  let r := request l g strip
  obtain ⟨xs,before,ss,row,hosts,stage,keep,retain⟩ := h.hosts
  have sites := h.sites
  rw [stage] at sites
  have outputs : a.outputs = (sections l).val := h.outputs.trans (sectionValues l).symm
  have copied : r.tail.outsecs.val = a.outputs.map DriverHeaderShape.asHeader := by
    rw [outputs]
    exact Slice.from_val _ _
  have plain : r.tail.emit_relocs.val = [] := by
    change (tail l).emit_relocs.val = []
    simp [tail,over,slice_val,h.plain]
  have gather : r.strip = false → r.locals + r.globals ≤ 2^24 ∧
      r.localGlobals ≤ r.globals ∧ r.localNames.sum + r.globalNames.sum ≤ 2^30 := by
    intro no
    change strip = false at no
    obtain ⟨count,bytes⟩ := h.gather (by rw [stripMode h.same,no]; rfl)
    exact ⟨count,(g.globalRows l.symbols.symtab.global_syms).bounded,bytes⟩
  have arch : r.tail.arch = .X86_64 := (x86 _).mpr h.src.arch
  obtain ⟨z,call,exact_,dir,rest⟩ := DriverHeaderShape.pc (r := r) row hosts sites retain
    keep copied arch plain h.loaded h.small gather
  refine ⟨z,call,exact_,dir,stripMode h.same,?_⟩
  intro p rooms image fn
  let w := work l g strip z p
  obtain ⟨shape,mapped,measure,base,lo,hi,_,_,_,size,checked⟩ :=
    rest (notes l p) (own l) (elf l) rooms image fn
  obtain ⟨off,known,ordinary,id,_⟩ := DriverHeaderNote.delivered ν (w := w) (domain strip)
    (hands strip) h.same h.read.direct h.indexed h.src (copy p) (Slice.new _) a
  have joined : Joined x.settings s w z.size.val :=
    ⟨shape,mapped,static l h.info,off,known,ordinary,id⟩
  have same := independent (l := l) (p := p) ordinary id
  refine ⟨joined,joined.calls,conversion l h.info h.interp h.script
    ⟨shape.valid,shape.few⟩ (same p).1,writer h.info h.interp,?_,rfl,noteVector p,?_,
    measure,base,lo,hi,size,fun finish valid => (checked finish valid).2.2.2⟩
  · change HeaderHandover.arch l.target.arch = _
    rw [h.src.arch]; rfl
  · intro q
    unfold work
    rw [(same q).2]

#print axioms noteVector
#print axioms writer
#print axioms pc
end DriverHeaderTail
