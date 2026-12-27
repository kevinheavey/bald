import DriverPcHostsSerial

/-! The storage paths of set_aside, SFrame merge and mark_metadata_storage.
driver_pc_metadata_storage.py checks the projection against rustc MIR.
The outer Option records whether execution stayed on the checked paths.
No claim about paths outside the projection, including nonzero hosts.
Use the same by_name relation and placement rows as GNU serial binning. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts OutputLookup
namespace DriverPcMetadataStorage

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def literal (n : String) (small : n.toList.length ≤ 32 := by decide) : Slice Std.U8 :=
  .from (word n) (by simp [word]; scalar_tac)

-- Begin MIR projection
def linkerMade : List (Slice Std.U8) :=
  [literal ".riscv.attributes",
   literal ".ARM.attributes",
   literal ".gnu.attributes",
   literal ".interp",
   literal ".note.gnu.property",
   literal ".note.gnu.build-id",
   literal ".note.package",
   literal ".note.android.memtag",
   literal ".hash",
   literal ".gnu.hash",
   literal ".dynsym",
   literal ".dynstr",
   literal ".gnu.version",
   literal ".gnu.version_d",
   literal ".gnu.version_r",
   literal ".rela.dyn",
   literal ".rel.dyn",
   literal ".relr.dyn",
   literal ".relr.auth.dyn",
   literal ".rela.plt",
   literal ".rel.plt",
   literal ".rela.iplt",
   literal ".rel.iplt",
   literal ".plt",
   literal ".plt.sec",
   literal ".iplt",
   literal ".glink",
   literal ".text.iplt",
   literal ".eh_frame_hdr",
   literal ".eh_frame",
   literal ".dynbss",
   literal ".data.rel.ro",
   literal ".dynamic",
   literal ".got",
   literal ".got.plt",
   literal ".igot",
   literal ".igot.plt"]

def names := (linkerMade ++ [literal ".bss"]).filter (fun n => decide (n ≠ literal ".data.rel.ro"))

def skip (out : OutSecs) (n : Slice Std.U8) : Bool :=
  match bound out n with
  | none => true
  | some i => (out.secs.val[i.val]?).any (fun s => s.size == 0#u64)

def setAside (out : OutSecs) : Option (List Std.U32 × OutSecs) :=
  if names.all (skip out) then some ([],out) else none

def frame := literal ".sframe"

def sframe (out : OutSecs) (rows : List (Slice Placement)) :
    Option (Option Unit × OutSecs × List (Slice Placement)) :=
  if (bound out frame).isNone then some (none,out,rows) else none

def mark (plans : List Unit) (out : OutSecs) : Option OutSecs :=
  if plans.isEmpty then some out else none
-- End MIR projection

variable {out : OutSecs} {rows : List (Slice Placement)}

theorem bssEmpty (r : Run PC.program out rows) :
    (bound out (literal ".bss")).map (·.val) = some 2 ∧
    (out.secs.val[2]?).map (·.size) = some 0#u64 := by
  have st := r.exact.1
  rw [st.table.first,st.secs]
  decide

theorem missingFrame (r : Run PC.program out rows) : bound out frame = none := by
  have st := r.exact.1
  have eq := st.table.first frame
  rw [st.secs,show finalRows.findIdx? (named frame) = none by decide] at eq
  simpa using eq

theorem storage (r : Run PC.program out rows) :
    setAside out = some ([],out) ∧ sframe out rows = some (none,out,rows) ∧ mark [] out = some out := by
  refine ⟨?_,by simp [sframe,missingFrame r],rfl⟩
  unfold setAside
  apply ite_eq_left
  have st := r.exact.1
  have clear : names.all (fun n =>
      match finalRows.findIdx? (named n) with
      | none => true
      | some i => (finalRows[i]?).any (fun s => s.size == 0#u64)) = true := by decide +kernel
  rw [List.all_eq_true] at clear ⊢
  intro n m
  specialize clear n m
  rw [← st.secs,← st.table.first] at clear
  unfold skip
  cases h : bound out n <;> rw [h] at clear
  exact clear

theorem rejectsData (r : Run PC.program out rows) : skip out (literal ".data") = false := by
  have st := r.exact.1
  have eq := st.table.first (literal ".data")
  rw [st.secs,show finalRows.findIdx? (named (literal ".data")) = some 1 by decide] at eq
  obtain ⟨id,got,pos⟩ := Option.map_eq_some_iff.mp eq
  simp only [skip,got,st.secs,pos]
  decide

#guard names.length == 37
#guard (mark [()] initial).isNone
#print axioms bssEmpty
#print axioms missingFrame
#print axioms storage
#print axioms rejectsData
end DriverPcMetadataStorage
