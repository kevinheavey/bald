import DriverMissingPairDiagnostic
import DriverRefusalWeakOrder

/-! Compute input rows before any shard routing or assignment. The
renamed caller asks for g. The definition in the other file is still f. -/
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverGnuDomain.MissingPair DriverMissingStrong
open Relr.Elf.Objects (Symbol FileInfo readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def startRow : Relr.Elf.Objects.Symbol := ⟨[95,115,116,97,114,116],1,16,0,0,0⟩
def missingRow : Relr.Elf.Objects.Symbol := ⟨[103],0,16,0,0,0⟩
def providedRow : Relr.Elf.Objects.Symbol := ⟨[102],1,16,0,0,0⟩
def localRow : Relr.Elf.Objects.Symbol := ⟨[],0,0,0,0,0⟩

def decoded (b : ByteArray) :=
  (readInfoAs 8 1 b).toOption.map fun f => (LinkObjects.orderedBindings f,f.symbols.toList)

theorem caller : decoded first = some (true,[localRow,startRow,missingRow]) := by kernel_rfl
theorem provider : decoded LinkShared.second = some (true,[localRow,providedRow]) := by kernel_rfl
theorem original : decoded DriverPositiveExample.PC.first =
    some (true,[localRow,startRow,{missingRow with «name» := [102]}]) := by kernel_rfl

theorem actual : files.read "a.o" = some first ∧ files.read "b.o" = some LinkShared.second ∧
    Evidence program report code use := ⟨rfl,rfl,evidence rooted fits lacks⟩

theorem short : Short missingRow.name ∧ ¬ bald_resolve_assign.Three missingRow.name := by
  unfold Short bald_resolve_assign.Three
  decide

#print axioms caller
#print axioms provider
#print axioms original
#print axioms actual
#print axioms short
end LinkReference.Equivalence.DriverRefusalWeak
