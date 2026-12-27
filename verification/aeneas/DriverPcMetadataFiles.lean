import DriverPcHosts

/-! Metadata inputs for bin_finish. Check all fourteen raw headers,
including the ones that do not contribute to the allocated hosts. -/
namespace DriverPcMetadata
open LinkReference LinkReference.Equivalence DriverPositiveExample
open DriverRouteEvidence.Witness (args j1)
open DriverPcHosts.Geometry
open Relr.Elf (number bytes)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def objects := [PC.first, LinkShared.second]
def machines := objects.map fun b => number b 18 2

def sectionNames (b : ByteArray) : List (List Nat) :=
  let tab := header b (number b 62 2)
  (raw b).map fun h =>
    let start := h.sh_name.val
    ((List.range (tab.sh_size.val - start)).map
      fun j => bytes b (tab.sh_offset.val + start + j)).takeWhile (· != 0)

def allNames := objects.flatMap sectionNames

/-- The comparisons in is_gnu_property_section and
is_riscv_attributes_section. Even the machine-independent test
excludes every attribute input here. -/
def matchesAny (names : List String) :=
  allNames.filter fun n => names.any fun word => n == LinkReserved.ascii word

theorem rawFiles :
    PC.files.read "a.o" = some PC.first ∧ PC.files.read "b.o" = some LinkShared.second ∧
    machines = [62,62] ∧ objects.map (fun b => (bytes b 4,bytes b 5,number b 16 2)) =
      [(2,1,1),(2,1,1)] ∧ (objects.map sectionNames).map List.length = [8,6] := by
  exact ⟨rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem noInputs :
    matchesAny [".note.gnu.property"] = [] ∧
    matchesAny [".riscv.attributes",".ARM.attributes",".gnu.attributes"] = [] ∧
    matchesAny [".sframe",".note.gnu.build-id",".note.package",".note.android.memtag"] = [] := by
  decide +kernel

theorem command :
    args = ["-static","-s","-z","noexecstack","-o","out","a.o","b.o"] ∧
    j1.finish.buildId = none ∧ j1.kind = .executable ∧ j1.options.flavor = some .gnu := by
  exact ⟨rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms rawFiles
#print axioms noInputs
#print axioms command
end DriverPcMetadata
