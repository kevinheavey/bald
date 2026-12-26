import DriverBaseIndex
import SystemLinkMeaningOwn

/-! Relate the fold in the meaning checker's ofLayout to the same enumeration.
Nonempty frame sections are absent from the base index. -/
namespace SystemLink.Stages.DriverBaseIndex
open Std Meaning

def included (p : Selection) (i : Nat) : Bool :=
  let a := p.atoms[i]!
  !(Frames.named a.data && a.data.size != 0)

def enumerate (p : Selection) (addr : Nat → Nat) : List (Nat × Nat) :=
  ((List.range p.atoms.size).filter (included p)).map fun i => (i,addr i)

theorem indexed {p : Selection} (distinct : ((List.range p.atoms.size).map (key p)).Nodup)
    (addr : Nat → Nat) : Indexed p (enumerate p addr) := by
  refine ⟨distinct,?_,?_⟩
  · simp only [enumerate,List.map_map,Function.comp_def]
    change (List.map id ((List.range p.atoms.size).filter (included p))).Nodup
    rw [List.map_id]
    exact List.nodup_range.filter _
  · intro r mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mp (List.mem_filter.mp hi).1

theorem constructed (x : Image) (p : Selection) (v : View) (b : ByteArray)
    (atoms : p.atoms = x.plan.atoms) :
    (ofLayout x p v b).base.Equiv (bases p (enumerate p fun i => x.layout.atoms[i]!)) := by
  unfold bases
  apply HashMap.Equiv.symm
  refine HashMap.Equiv.trans HashMap.ofList_equiv_foldl ?_
  simp only [enumerate,List.foldl_map,List.foldl_filter,included,atoms,Bool.not_eq_true',
    Bool.eq_false_iff,ite_not]
  exact .refl _

/-- Only the numbering has to come from selection. The fold supplies all
the address facts independently of other fields in the image. -/
theorem ofLayout_addresses (x : Image) (p : Selection) (f : File)
    (atoms : p.atoms = x.plan.atoms)
    (distinct : ((List.range p.atoms.size).map (key p)).Nodup) :
    let c : Case := ⟨p,ofLayout x p f.view f.bytes,f⟩
    c.listed = true ∧ c.present.Perm (enumerate p fun i => x.layout.atoms[i]!) := by
  let c : Case := ⟨p,ofLayout x p f.view f.bytes,f⟩
  have h := indexed distinct (fun i => x.layout.atoms[i]!)
  have base := constructed x p f.view f.bytes atoms
  exact ⟨listed (c := c) h base,coverage (c := c) h base⟩

#print axioms constructed
#print axioms ofLayout_addresses
end SystemLink.Stages.DriverBaseIndex
