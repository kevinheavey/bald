import DriverScanTargets
import DriverDomainNames
import InputParse
import StubBytes
import SerialRows
import PlacedClasses

/-! Supply the placement side of the scan guard from the translated
serial write or packed class conversion. The enclosing binner loops
are outside these roots. Their trace identifies the write at the same
file and section, including the spelling taken to the unwind branch. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverScanTargetsPlaced
open DriverScanTargets
open bald_layout_bin_serial
open bald_layout_bin_serial.bald_layout_bin_chunks (PackedClass SecClass FileMergeId)
open bald_layout_merge_types (OutputSectionId MergeMapId)

/-- Non-null sections of a regular GNU object cannot enter the frame
branch. The null section has no restriction on its spelling. -/
theorem ordinary {b : ByteArray} {path : String} {o : SystemLink.ObjectFile}
    (reg : DriverGnuDomain.regular b = true) (parsed : SystemLink.ObjectFile.read path b = .ok o)
    {j : Nat} (positive : j ≠ 0) (lt : j < o.sections.size) (n : Slice Std.U8)
    (spelling : n.val.map UScalar.val = CoreLink.letters o.sections[j]!.name) :
    bald_input_parse.bald_section_class.is_eh_frame n false = ok false := by
  have permitted := (DriverDomainNames.sectionName reg parsed j lt).resolve_left fun h => positive h.1
  have excluded : ∀ s ∈ DriverDomainNames.permitted,
      CoreLink.letters s ≠ CoreLink.letters ".eh_frame" ∧
      (CoreLink.letters ".eh_frame.").isPrefixOf (CoreLink.letters s) = false := by decide +kernel
  obtain ⟨exact_,prefix_⟩ := excluded _ permitted
  rw [← spelling] at exact_ prefix_
  unfold bald_input_parse.bald_section_class.is_eh_frame
  rw [Stub.equal,bind_ok,decide_eq_false (fun h => exact_ (congrArg (List.map UScalar.val) h))]
  simp only [Bool.false_eq_true,ite_false,lift,bind_ok,core.slice.Slice.starts_with_u8]
  exact congrArg ok prefix_

def FrameBranch (b : ByteArray) (j : Nat) : Prop :=
  ∃ path o, ∃ n : Slice Std.U8, SystemLink.ObjectFile.read path b = .ok o ∧
    j ≠ 0 ∧ j < o.sections.size ∧ n.val.map UScalar.val = CoreLink.letters o.sections[j]!.name ∧
    bald_input_parse.bald_section_class.is_eh_frame n false = ok true

theorem excluded {b j} (reg : DriverGnuDomain.regular b = true) : ¬ FrameBranch b j := by
  rintro ⟨_,_,n,parsed,pos,lt,spelling,yes⟩
  rw [ordinary reg parsed pos lt n spelling] at yes
  simp at yes

/-- Output section IDs come from the output table and stay below the
three reserved encodings. No condition on the placement's encoded tag. -/
def Slot (s : BaldStage.Sections) (id : OutputSectionId) : Prop :=
  id.val < s.outputs.length ∧ id.val < 2^32 - 3

variable {s : BaldStage.Sections} {b : ByteArray} {j : Nat}

/-- Write provenance. Only the target has to survive later offset edits. -/
inductive Written (s : BaldStage.Sections) (b : ByteArray) (j : Nat) (row : Row) : Prop
  | skipped : row.out_sec = 0#u32 → Written s b j row
  | merged {map} : bald_output_apply_types.bald_layout_placement.Placement.checked_merge_map row = ok (some map) → Written s b j row
  | unwind : FrameBranch b j → Written s b j row
  | serial {rows new n id off p} :
      write_row rows n id off = ok new → n.val = j → new.val[j]? = some p →
      p.out_sec = row.out_sec → Slot s id → Written s b j row
  | packed {M : Type} {merges : core.ops.function.Fn M FileMergeId MergeMapId} {merge : M}
      {starts : Slice (OutputSectionId × Std.U64)} {old new : PackedClass} {c : SecClass} :
      old.get = ok c → PlacedClasses.Fit merges merge starts c →
      (∀ x ∈ starts.val, Slot s x.1) → (c = .EhFrame → FrameBranch b j) →
      runs.place_class merges old starts merge = ok new →
      (PlacedClasses.read new).out_sec = row.out_sec → Written s b j row

private theorem sameOk {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem stored {row} (reg : DriverGnuDomain.regular b = true) (how : Written s b j row) :
    DriverScanTargets.Stored s row.out_sec := by
  cases how with
  | skipped h => exact .drop h
  | merged h =>
    obtain ⟨_,run,eq⟩ := bald_output_apply_types.merge_exact row
    have tag := ((eq _).mp (sameOk (run.symm.trans h))).1
    exact .merge (UScalar.eq_of_val_eq tag)
  | unwind branch => exact absurd branch (excluded reg)
  | serial run same here target slot =>
    obtain ⟨_,_,made,updated,sum,_⟩ := SerialRows.write_exact _ _ _ _ (SerialRows.write_low run)
    cases (show _ = _ from sameOk (run.symm.trans made))
    subst j
    rw [updated,List.getElem?_set_self (SerialRows.write_low run)] at here
    cases Option.some.inj here
    rw [← target]
    exact .whole _ slot.1 slot.2 sum
  | packed code fit slots test run target =>
    obtain ⟨_,made,placed⟩ := PlacedClasses.class_placed code fit
    cases sameOk (run.symm.trans made)
    rw [← target]
    rename_i M merges merge starts old new c
    cases c with
    | Normal chunk rel =>
      obtain ⟨id,start,here,sum,_⟩ := placed
      have slot := slots (id,start) (List.mem_of_getElem? here)
      exact .whole id slot.1 slot.2 sum
    | Merge id =>
      obtain ⟨_,_,mergeRow⟩ := placed
      simp only [bald_layout_placement.Placement.merge,bald_layout_merge_types.MergeMapId.get,bind_ok,lift] at mergeRow
      rw [← sameOk mergeRow]
      exact .merge (by simp [global_simps])
    | EhFrame => exact absurd (test rfl) (excluded reg)
    | Dropped | Property | RiscvAttrs =>
      simp only [PlacedClasses.RowOf] at placed
      rw [placed]
      exact .drop (by simp [global_simps])

open DriverScanSeeds DriverProductionSlots bald_reloc_scan_x86_64
variable {σ : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ] {program : BaldStage.Program σ}
  {a : Access σ} {p : Inputs σ}

/-- A regular file in the actual order of the GNU PC32 jobs. The only
relocation and section-byte obligations are in Loaded. -/
theorem direct (tables : Tables a program s p) (static : DriverScanSeeds.Static p)
    (gnu : p.common.lld = false)
    (regular : ∀ u, program.files[p.file.val]? = some u →
      DriverGnuDomain.regular (BaldStage.bytesOf u.file.data) = true)
    (written : ∀ u, program.files[p.file.val]? = some u → p.common.lld = false →
      ∀ j row, s.placements p.file.val j = some row →
        Written s (BaldStage.bytesOf u.file.data) j row)
    (loaded : Loaded program s p) :
    DirectFile p ∧ scanFile p = some quiet := by
  obtain ⟨u,file,_,_⟩ := header tables static
  have placed : Placed s p.file.val :=
    fun j row found => stored (regular u file) (written u file gnu j row found)
  have h := sections tables static placed loaded
  exact ⟨h,scanned h⟩

/-- Specialize to the file correspondence of DriverProductionSlots.production.
A direct file can occur at several program positions. -/
theorem selected {disk : CoreLink.Files} {sel : SystemLink.Meaning.Selection}
    (chosen : program.files.map (fun u => BaldStage.bytesOf u.file.data) =
      sel.link.source.files.toList.map (·.bytes))
    (files : ∀ file ∈ sel.link.source.files, DriverGnuDomain.Direct disk file.path ∧
      disk.read file.path = some file.bytes)
    (tables : Tables a program s p) (static : DriverScanSeeds.Static p) (gnu : p.common.lld = false)
    (written : ∀ u, program.files[p.file.val]? = some u → p.common.lld = false →
      ∀ j row, s.placements p.file.val j = some row →
        Written s (BaldStage.bytesOf u.file.data) j row)
    (loaded : Loaded program s p) :
    DirectFile p ∧ scanFile p = some quiet := by
  apply direct tables static gnu _ written loaded
  intro u found
  have mem : BaldStage.bytesOf u.file.data ∈ program.files.map (fun v => BaldStage.bytesOf v.file.data) :=
    List.mem_map.mpr ⟨u,List.mem_of_getElem? found,rfl⟩
  rw [chosen] at mem
  obtain ⟨file,atFile,same⟩ := List.mem_map.mp mem
  obtain ⟨d,bytes⟩ := files file (Array.mem_toList_iff.mp atFile)
  obtain ⟨_,_,read,raw⟩ := d.read
  rw [← same,← Option.some.inj (read.symm.trans bytes)]
  exact raw

#print axioms ordinary
#print axioms selected
#print axioms excluded
#print axioms stored
#print axioms direct
end LinkReference.Equivalence.DriverScanTargetsPlaced
