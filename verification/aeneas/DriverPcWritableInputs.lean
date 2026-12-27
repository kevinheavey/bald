import DriverPositiveExampleCommand

/-! Source of the ordinary section sizes. No changes to the PC32
objects or to the command interpreting them. -/
namespace DriverPcWritable
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem request : (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    PC.program.options.pageSize = 4096 ∧ PC.program.options.now = false ∧
    PC.program.options.relro = true ∧ PC.program.options.kind = .exec ∧
    PC.program.options.execStack = false :=
  ⟨by kernel_rfl,job_,PC.programs,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

def contributions (p : Selection) :=
  p.atoms.toList.map fun a => (a.file,a.data.index,a.data.name,a.data.kind,a.data.flags,
    a.data.align,a.data.size,a.data.data.data.toList.map UInt8.toNat)

theorem original : contributions PC.program =
    [(0,1,".text",1,6,1,8,[72,141,5,0,0,0,0,195]),(0,3,".data",1,3,1,1,[5]),
     (0,4,".bss",8,3,1,0,[]),(1,1,".text",1,6,1,1,[195]),(1,2,".data",1,3,1,1,[6]),
     (1,3,".bss",8,3,1,0,[])] := by kernel_rfl

/-- Sum only same-name, same-kind, same-flag, unit-aligned contributions. -/
def total (p : Selection) (name : String) (kind flags : Nat) :=
  ((contributions p).filterMap fun (_,_,n,k,f,a,s,_) =>
    if (n,k,f,a) = (name,kind,flags,1) then some s else none).sum

theorem sizes : total PC.program ".text" 1 6 = 9 ∧ total PC.program ".data" 1 3 = 2 ∧
    total PC.program ".bss" 8 3 = 0 := by
  unfold total
  rw [original]
  decide

#print axioms request
#print axioms original
#print axioms sizes
end DriverPcWritable
