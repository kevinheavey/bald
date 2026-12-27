import DriverReadPages
import DriverPositiveExampleView

/-! Exercise the system writer and reader on the existing two-object
GNU PC32 example. Here the symbol still denotes the provider's code. -/
namespace DriverReadPages.Pair
open SystemLink SystemLink.Meaning DriverDataPages
open LinkReference.Equivalence.DriverPositiveExample.PC

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def table : List Segment :=
  [⟨1,4,0,0x400000,288,288,4096,0x400000⟩,
   ⟨1,5,4096,0x401000,9,9,4096,0x401000⟩,
   ⟨1,6,8192,0x402000,2,2,4096,0x402000⟩,
   ⟨0x6474e551,6,0,0,0,0,16,0⟩]

theorem pair :
    image.write = .ok file ∧ File.open file image.startup = .ok case.file ∧
    image.layout.segments.toList = table ∧ Readback case.view table ∧
    Access case.view (loadsOf image.layout) ∧
    case.view.allows 5 0x401000 9 = true ∧ case.view.allows 6 0x402000 2 = true ∧
    ∀ e, DriverStaticProtection.Writable case e →
      e.site+8 ≤ 0x401000 ∨ 0x401009 ≤ e.site := by
  have wrote : image.write = .ok file := by rw [file_is]; exact writes
  have read : File.open file image.startup = .ok case.file := opensFile
  have plan : image.layout.segments.toList = table := by kernel_rfl
  have n : image.layout.segments.size < 65536 := by
    rw [← Array.length_toList,plan]; decide
  have fit : ∀ s ∈ image.layout.segments.toList, Fits s := by rw [plan]; simp [Fits,table]
  obtain ⟨rows,access⟩ := ofWrite (by kernel_rfl) n fit wrote read
  rw [plan] at rows
  refine ⟨wrote,read,plan,rows,access,?_⟩
  have rows' : Access case.view (loads table) := rows.permissions
  let code : Relr.Dynamic.Place.Load := ⟨0x401000,4096,0x401000,5,9,9,[]⟩
  obtain ⟨exec,safe⟩ := rx_protected (c := case) rows' (rx := code)
    (by simp [code,loads,table]) rfl (by simp [code,loads,table])
  exact ⟨exec _ _ (by decide) (by decide),
    (allows_iff rows' ..).mpr (by simp [loads,table]),safe⟩

#print axioms pair
end DriverReadPages.Pair
