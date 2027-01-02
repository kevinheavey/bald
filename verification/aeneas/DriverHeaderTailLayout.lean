import DriverStaticRowsAdapter
import DriverHeaderTailProjection
import DriverHeaderShapeLayout

/-! The TailRequest field copies in bald-output on the x86-64 path.
The section vector passes through exactly the same conversion as the
program-header input. Relocation entries are opaque and unused here. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std Result LoadStage HeaderHandover DriverProductionExtent
variable {δ : Type} [bald_output_header_layout.Foreign δ] (l : Layout (σ := δ))

def tail : bald_output_section_headers.TailLayout :=
  let info := l.dynamic.info
  let enabled := info.filter fun _ => l.target.lld
  { arch := (arches l.target.arch).1, lld := l.target.lld
    dynamic_tables := enabled.map fun d => (d.layout.dynsym_sec,d.layout.dynstr_sec)
    plt_relocations := enabled.bind fun d => match d.layout.plt with
      | .Entries plt => d.layout.rela_plt_sec.map fun id => (id,plt.got)
      | _ => none
    outsecs := over DriverHeaderShape.asHeader (sections l)
    order := l.sections.order.slice
    link_order_targets := over (fun v => ⟨v.section,v.target⟩) l.sections.link_order_targets.slice
    emit_relocs := over (fun v => ⟨v.section,v.target,()⟩) l.relocations.emit_relocs.slice
    verneed_count := (info.map fun d => alloc.vec.Vec.len d.metadata.verneeds).getD 0#usize
    verdef_count := (info.map fun d => alloc.vec.Vec.len d.metadata.verdefs).getD 0#usize }

def request (g : GlobalsOf δ) (strip : Bool) := requestFrom l (tail l) g strip

def work (g : GlobalsOf δ) (strip : Bool) (z : Sized) (p : Payload δ) :=
  z.work (request l g strip) (notes l p) (own l) (elf l)

theorem static (info : l.dynamic.info = none) : DriverStaticRows.Static (tail l) := by
  constructor <;> simp [tail,info]

theorem conversion (info : l.dynamic.info = none) (interp : l.synthetic.interp_phdr = none)
    (script : l.script.script_phdrs = none) (ord : DriverStaticRows.Ordered (tail l))
    (prop : l.metadata.gnu_property = none) :
    bald_output_header_layout.of l = ok (written l none) := by
  have inside : ∀ id ∈ l.sections.order.val,
      UScalar.val (ty := .U32) id < l.sections.outsecs.val.length := by
    simpa only [tail,over,Slice.from_val,slice_val,sectionValues,List.length_map,
      SectionRows.number] using ord.valid
  obtain ⟨found,run,eq,_⟩ := handed (x := l) ⟨info,interp,script,inside⟩
  exact eq prop ▸ run

#print axioms static
#print axioms conversion
end DriverHeaderTail
