import DriverPositiveExampleCommand
import FieldMeans

/-! The two text bases needed by the PC field. The address argument is
the assigned host address. No base is read from a reference image. -/
open LinkReference.Equivalence.DriverPositiveExample SystemLink SystemLink.Meaning
namespace DriverPlacedCommit

def bases (a : Nat) : Places :=
  {base := ((∅ : Std.HashMap _ _).insert (0,1) a).insert (1,1) (a+8)}

theorem bases_read (a : Nat) :
    (bases a).base[(0,1)]? = some a ∧ (bases a).base[(1,1)]? = some (a+8) := by
  simp only [bases,Std.HashMap.getElem?_insert,beq_iff_eq,Prod.mk.injEq,
    Nat.one_ne_zero,false_and,ite_false,ite_true,true_and]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem symbol :
    let k := PC.program.link.key 0 2
    PC.program.link.place k = .inside 1 1 0 ∧
    PC.program.plan.dynamic k = false ∧ (PC.program.plan.kind k == 10) = false ∧
    Case.mergeable (PC.program.link.source.files[1]!.sections[1]!) = false :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem reaches (a : Nat) (f : File) (d : Contribution) (r : Reloc) (sym : r.symbol = 2) :
    FieldMeans.Reaches ⟨PC.program,bases a,f⟩ 0 d r (a+8) := by
  let c : Case := ⟨PC.program,bases a,f⟩
  let k := c.link.key 0 2
  have place : c.place k = .inside 1 1 0 := symbol.1
  have dyn : c.dynamic k = false := by
    have eq : c.plan.dynamic k = false := symbol.2.1
    rw [Case.dynamic,eq,Bool.false_and]
  have normal : c.indirect k = false := by
    have eq : (c.plan.kind k == 10) = false := symbol.2.2.1
    rw [Case.indirect,eq,Bool.false_and]
  have mobile : c.immobile k = false := by
    rw [Case.immobile,place,Bool.and_false]
  have ordinary : Case.mergeable (c.link.source.files[1]!.sections[1]!) = false :=
    symbol.2.2.2
  have stands (n : Int) (b : Bool) : c.stands k (a+8) n b = true := by
    have home : c.home (1,1) 0 = some (a+8) := by
      simp only [Case.home,show c.places = bases a from rfl,(bases_read a).2,
        Option.map_some,Nat.add_zero]
    simp only [Case.stands,place,dyn,normal,ordinary,Bool.false_eq_true,ite_false,home,beq_self_eq_true]
  unfold FieldMeans.Reaches
  rw [sym]
  split
  · change c.reaches k (a+8) = true
    simp only [Case.reaches,dyn,Bool.false_eq_true,ite_false,place,mobile,stands]; rfl
  · exact ⟨mobile,stands _ _⟩

#print axioms bases_read
#print axioms reaches
end DriverPlacedCommit
