import DriverNoClones
import DriverRepeatedPaths

/-! Project a route's live bits to the selection checker's section identities.
Only real section slots can produce rows. File ordinals distinguish repeated
paths even when the section numbers also coincide. -/
namespace LinkReference.Equivalence.DriverRegularKeep
open Std SystemLink SystemLink.Meaning SystemLink.Stages

/-- Preserve the independent binding and library observations. A marked
input header contributes a row only if it requests allocation and the
linker does not consume it separately. -/
def report (os : Array ObjectFile) (live : Nat → Nat → Bool) (base : Chosen) : Chosen :=
  let r : Resolved := {files := os}
  let us := Chosen.numbered (os.map (·.path)).toList
  let rows := (Live.places r).filter fun (f,n) =>
    let d := Live.at' r f n
    d.alloc && !Live.consumed d && live f n
  {base with files := us, kept := .ofList (rows.map fun (f,n) => (us.toArray[f]!,n))}

variable {p : Selection}

/-- Exact contents of the report, including the absence of rows without
a corresponding input file or section header. -/
theorem mem_report (p : Selection) (live : Nat → Nat → Bool) (base : Chosen)
    (u : SystemLink.Stages.Unit) (n : Nat) :
    (u,n) ∈ (report p.link.source.files live base).kept ↔
      ∃ f, Live.Place p.link.source f n ∧ Chosen.called p f = u ∧
        (Live.at' p.link.source f n).alloc = true ∧
        Live.consumed (Live.at' p.link.source f n) = false ∧ live f n = true := by
  simp only [report,HashSet.mem_ofList,List.contains_iff_mem,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨f,i⟩,⟨slot,mark⟩,eq⟩
    obtain ⟨name,rfl⟩ := Prod.mk.inj eq
    refine ⟨f,(Live.mem_places _).mp slot,name,?_⟩
    simpa only [Bool.and_eq_true,Bool.not_eq_true',and_assoc] using mark
  · rintro ⟨f,slot,name,alloc,ordinary,mark⟩
    refine ⟨(f,n),⟨(Live.mem_places _).mpr slot,?_⟩,Prod.ext name rfl⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨alloc,by simpa only [Bool.not_eq_true'] using ordinary⟩,mark⟩

theorem keeps (real : ∀ file ∈ p.link.source.files, file.path ≠ "<common>")
    (live : Nat → Nat → Bool) (base : Chosen) (f n : Nat) (hf : f < p.link.source.files.size) :
    (report p.link.source.files live base).keeps p (f,n) = true ↔
      Live.Place p.link.source f n ∧ (Live.at' p.link.source f n).alloc = true ∧
      Live.consumed (Live.at' p.link.source f n) = false ∧ live f n = true := by
  have path : p.link.source.files[f]!.path ≠ "<common>" := by
    apply real
    rw [getElem!_pos p.link.source.files f hf]
    exact Array.getElem_mem hf
  simp only [Chosen.keeps,Chosen.keepsIn,beq_eq_false_iff_ne.mpr path,
    Bool.false_eq_true,ite_false,HashSet.contains_iff_mem,mem_report]
  constructor
  · rintro ⟨g,slot,name,rest⟩
    obtain rfl := (Chosen.called_inj p slot.1 hf).mp name
    exact ⟨slot,rest⟩
  · exact fun ⟨slot,rest⟩ => ⟨f,slot,rfl,rest⟩

#print axioms mem_report
#print axioms keeps
end LinkReference.Equivalence.DriverRegularKeep
