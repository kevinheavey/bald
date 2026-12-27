import DriverScanText
import DriverScanTextRows
import DriverScanTextRaw
import DriverReadJoin
import ScanLinked

/-! The GNU direct input boundary. Keep the original occurrence index,
including the origin update. No assumption about a successful implementation
call is needed for direct_text or direct_reads. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanText
open DriverReadJoin (Reader Eligible Delivered Contracts)
open DriverProductionRoot.Bald (stamp)
open DriverScanSeeds (Inputs)
open bald_layout_placement

attribute [local instance high] shared

variable {σ τ : Type} [bald_input_parse.Foreign σ] [Foreign τ] [Calls τ]
  [bald_input_parse.Calls σ] (reader : Reader σ τ)

theorem plain {path b f} (good : Eligible path b f) :
    bald_input_parse.plainSections b f = true := by
  have ordinary := good.2.2.1
  simp only [DriverProductionParse.ordinary,Bool.and_eq_true] at ordinary
  exact ordinary.1

/-- What is gained at the scan boundary for an already delivered
occurrence. The same parsed value supplies both the rows and the bytes. -/
theorem delivered (laws : Contracts reader) (keys : Targets reader.views)
    {n path b f u} (good : Eligible path b f) (got : Delivered reader n path b f u) :
    Scan.Reads.Beside u ∧ u.file.decompressed = none := by
  obtain ⟨reads,short,d,a,eq,_,call,_,_,rfl,_⟩ := got
  subst b
  have validation : reader.storage.lld_input_validation = ok false := by
    rw [DriverProductionParse.validation,laws.gnu]
  have empty := raw laws.layouts rfl call good.2.1 (plain good)
  refine ⟨beside reader.views keys laws.layouts rfl validation call good.2.1 _,?_⟩
  change a.decompressed.map reader.views.edits = none
  rw [empty]; rfl

/-- The remaining ScanLinked conditions are symbol numbering and
size bounds. The two implementation reader conditions follow from delivery. -/
theorem scannable (laws : Contracts reader) (keys : Targets reader.views)
    {n path b f u} (good : Eligible path b f) (got : Delivered reader n path b f u)
    (extended : ∀ (j : Nat) y s, u.file.symbols.val[j]? = some y → f.symbols[j]? = some s →
      y.st_shndx.val = 0xffff → s.sect ≠ 0)
    (few : ∀ i < f.sections.size, (u.rows i).length < 2^32) (room : b.size + 32 ≤ Std.Usize.max) :
    Scan.Reads.Scannable.Object u b f := by
  obtain ⟨side,empty⟩ := delivered reader laws keys good got
  exact ⟨side,empty,extended,few,room,Nat.le_of_lt (LinkObjects.tables good.2.1).2.1⟩

variable [bald_input_parse.Quiet σ] [bald_input_parse.QuietTables σ] [bald_input_parse.QuietClasses σ]

/-- One parser execution and one stamped file for every section and
every scanner. In particular, the decoded list determines both the count
and the answer at every index, even past the last relocation. -/
theorem direct_text (laws : Contracts reader) (keys : Targets reader.views)
    (n : Nat) {path b f} (good : Eligible path b f) :
    ∃ u, DriverReadJoin.parse reader path b = some u ∧
      let v := stamp reader.origin n u
      Delivered reader n path b f v ∧ Scan.Reads.Beside v ∧ v.file.decompressed = none ∧
      ∀ (p : Inputs τ), p.obj = v.file → ∀ (i : Std.Usize) (s : Relr.Elf.Objects.Section),
        f.sections[i.val]? = some s → s.flags &&& 2 ≠ 0 → Codes b f s → Text p i b f s := by
  obtain ⟨u,call,got⟩ := DriverReadJoin.direct reader laws n good
  obtain ⟨side,none_⟩ := delivered reader laws keys good got
  refine ⟨u,call,got,side,none_,?_⟩
  intro p obj i s here loaded codes
  have mem : s ∈ f.sections.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact here)
  have clear := List.all_eq_true.mp (plain good) s mem
  simp only [Bool.and_eq_true,beq_iff_eq] at clear
  exact text_of p got.1 side none_ obj i here loaded clear.1.1 codes

/-- Feed a mapped ordinary section directly to the seed proof. -/
theorem direct_reads (laws : Contracts reader) (keys : Targets reader.views)
    (n : Nat) {path b f} (good : Eligible path b f)
    (i : Std.Usize) {s : Relr.Elf.Objects.Section} (here : f.sections[i.val]? = some s)
    (loaded : s.flags &&& 2 ≠ 0) (codes : Codes b f s) :
    ∃ u, DriverReadJoin.parse reader path b = some u ∧
      ∀ (p : Inputs τ), p.obj = (stamp reader.origin n u).file →
        ∀ place index flags, ScanTargets.get p.places i = ok (some place) →
          place ≠ 1#u32 → PlacementTarget.output_index place = ok index →
          p.common.section_flags.val[index.val]? = some flags → DriverScanSeeds.Reads p i := by
  obtain ⟨u,call,_,_,_,all⟩ := direct_text reader laws keys n good
  refine ⟨u,call,?_⟩
  intro p obj place index flags placed ordinary output mapped
  exact reads (all p obj i s here loaded codes) placed ordinary output mapped

#print axioms plain
#print axioms delivered
#print axioms scannable
#print axioms direct_text
#print axioms direct_reads
end LinkReference.Equivalence.DriverScanText
