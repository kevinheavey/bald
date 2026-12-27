import DriverHeaderTailLayout
import DriverHeaderTailCommand
import DriverHeaderNote
import DriverHeaderShape

/-! Before extent, directory or note execution. The stage reads are in
command order. The layout supplies the placed sections, filtered order,
dynamic state, note provenance and symbol inputs. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std LoadStage DriverProductionExtent HeaderHandover
open LinkReference.Equivalence DriverPositiveExample
variable {δ μ : Type} [bald_output_header_layout.Foreign δ] [bald_output_apply_types.Foreign μ]
    {l : Layout (σ := δ)} {x : BaldStage.Program μ}

def Reads (x : BaldStage.Program μ) : Prop :=
  ∃ u v f g, x.files = [u,v] ∧ BaldStage.ReadsTables u PC.first f ∧
    BaldStage.ReadsTables v LinkShared.second g

theorem Reads.direct (read : Reads x) : DriverHeaderNote.DirectReads x := by
  obtain ⟨u,v,f,g,eq,first,second⟩ := read
  intro y mem
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_,_,DriverGnuDomain.caller,first⟩
  · exact ⟨_,_,DriverGnuDomain.callee,second⟩

/-- The fields not supplied by the ordinary address pass. -/
structure Source (strip : Bool) (x : BaldStage.Program μ) (s : BaldStage.Sections)
    (l : Layout (σ := δ)) (g : GlobalsOf δ) : Prop where
  same : BaldStage.SameOptions x.settings (job strip)
  read : Reads x
  indexed : DriverHeaderNote.Indexed x s l
  src : DriverHeaderNote.Sources (args strip) x l
  plain : l.relocations.emit_relocs.val = []
  small : l.image.file_data_end.val ≤ 2^30
  gather : x.settings.finish.strip = .nothing →
    let r := request l g strip
    r.locals + r.globals ≤ 2^24 ∧
    r.localNames.sum + r.globalNames.sum ≤ 2^30

structure Inputs (strip : Bool) (x : BaldStage.Program μ) (s : BaldStage.Sections)
    (a : BaldStage.Addresses) (l : Layout (σ := δ)) (g : GlobalsOf δ) : Prop
    extends Source strip x s l g where
  gnu : l.target.lld = false
  info : l.dynamic.info = none
  interp : l.synthetic.interp_phdr = none
  script : l.script.script_phdrs = none
  sites : LayoutStage.Sited s.outputs a
  outputs : a.outputs = l.sections.outsecs.val.map (LayoutRows.out ∘ given_section)
  hosts : ∃ (xs : Slice Step.Section) (before : Slice LoadBody.Id) (ss : List Step.Section),
    LoadBody.Ordered xs before ss ∧ ss.map DriverHeaderShape.fields = DriverHeaderShape.pcFields ∧
    s.outputs = xs.val.map staged ∧ a.outputs.map (·.name) = xs.val.map (·.name) ∧
    ∃ f : LoadBody.Id → Bool, l.sections.order.val = before.val.filter f ∧
      ∀ i ∈ before.val, f i = false →
        ∃ o, a.outputs[LoadBody.number i]? = some o ∧ o.size.val = 0
  loaded : a.finish ≤ l.image.file_data_end.val

theorem copy (p : Payload δ) : DriverHeaderNote.Copy l (notes l p) := by
  constructor
  · intro eq; simp [notes,eq,arches]
  all_goals simp [notes]

/-- Neither opaque payload function matters on this command. -/
theorem independent {p : Payload δ} (h : DriverHeaderNote.Ordinary (notes l p))
    (id : (notes l p).build_id = none) (q : Payload δ) :
    l.metadata.gnu_property = none ∧ notes l p = notes l q := by
  have prop := h.property
  simp [notes] at prop id
  exact ⟨prop,by simp [notes,prop,id]⟩

#print axioms Reads.direct
#print axioms copy
#print axioms independent
end DriverHeaderTail
