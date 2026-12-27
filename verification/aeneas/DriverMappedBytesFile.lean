import DriverMapSettledResult
import DriverProductionExtentMap
import DriverExtent

/-! Interpret the returned working file and slice, before any writer.
Only the external metadata, extension and mmap operations are asked to
succeed. In particular the settle and map_output results are derived. -/
namespace DriverMappedBytes
open DriverMapSettled DriverMapReturn DriverMapExtract LinkRoutes
open DriverProductionExtent (File)

def bytes : Option DriverMapSettled.Exit → Option ByteArray
  | some (.ready b) => some b
  | _ => none

/-- The fresh unprepared file of transfer. Zero current length rules
out background shrink. No retained map, remap, clone or join is needed.
The map finish status is an independent later observation. -/
def returned (mem : ByteArray) (ts : List Nat) (finished : Bool) : File where
  current := 0
  prepared := none
  early := []
  touches := ts
  embedded := false
  losesWrites := false
  cloneOK := false
  setLenOK := true
  finishOK := finished
  joinOK := false
  remapped := false
  mmapLength := some mem.size

variable {F : Type} {s : Source} {fit : Fits s} {n : Aeneas.Std.U64}
  {ops : Ops F} {file : F} {disk mem : ByteArray}

def request (s : Source) (n : Nat) : Request := ⟨n,s.sym,s.sectionBytes,none⟩

/-- Even before assuming full coverage, the actual branch distinguishes
the short mapping. Overlong slices violate AtZero. -/
theorem classify (size : fileSize (tables s fit) = .ok n)
    (fresh : Fresh ops file) (emptyFile : ops.metadata file = .ok 0)
    (ext : ops.extend file n.val = some disk) (map : ops.mmap file disk = some mem) :
    settled ops file n.val = some (false,.ok (file,none,0)) ∧
    Small (request s n.val) ∧ s.sym ≤ n.val ∧
    disk.size = n.val ∧ mem.size ≤ n.val ∧
    run s fit ops file = some (if mem.size < n.val then .mapError .tooShort
      else .ready (zeros n.val)) := by
  obtain ⟨m,h,st,sm,le,ran⟩ := transfer s fit ops file emptyFile
  have eq : m = n := Aeneas.Std.Result.ok_injective (h.symm.trans size)
  subst m
  have d := fresh.resized _ _ ext
  have b := fresh.offsetZero _ _ map
  refine ⟨st,sm,le,d.length,b.contained.trans d.length.le,?_⟩
  rw [ran,ext]
  change mappedExit s n.val (ops.mmap file disk) .ready (.propagated .map) = _
  rw [afterResize s _ sm le disk d _ (fresh.offsetZero disk),map]
  simp only [mappedOutcome,d.length]

/-- The capacity and the worker's touches are read from the same return.
No assumption about the answer of fresh or the size of a writer image. -/
theorem whole (size : fileSize (tables s fit) = .ok n)
    (fresh : Fresh ops file) (emptyFile : ops.metadata file = .ok 0)
    (ext : ops.extend file n.val = some disk) (map : ops.mmap file disk = some mem)
    (spans : mem.size = disk.size) :
    settled ops file n.val = some (false,.ok (file,none,0)) ∧
    mem.size = n.val ∧ s.sym ≤ n.val ∧
    (project (request s n.val) (some mem) >>= touches) = some [] ∧
    bytes (run s fit ops file) = DriverFreshZeros.mapped mem.size n.val [] ∧
    (returned mem [] true).initial s.sym n.val = bytes (run s fit ops file) ∧
    ∀ before after, (returned mem [] true).complete s.sym n.val before after =
      some (write (zeros n.val) (before ++ after)) := by
  obtain ⟨st,sm,le,len,_,ran⟩ := classify size fresh emptyFile ext map
  have cap := spans.trans len
  obtain ⟨_,worker,view,zero,_⟩ := mappedReturn _ sm
    (freshFile sm (fresh.resized _ _ ext) (fresh.offsetZero _ _ map)) le cap.ge
  have h : (returned mem [] true).Conditions n.val := by
    constructor <;> simp [returned,File.background,cap]
  rw [ite_eq_right (Nat.not_lt.mpr cap.ge)] at ran
  refine ⟨st,cap,le,worker,?_,?_,File.completed h le⟩
  · rw [ran]; exact zero.symm.trans view
  · rw [ran,File.fresh h le]; rfl

#print axioms classify
#print axioms whole
end DriverMappedBytes
