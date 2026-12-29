import DriverTraceAbsentControls
import DriverTraceOwesPair
import TraceCoverageBytes

/-! Add a genuine nonempty SFrame table to a copy of the PC32 output.
Only the program headers and padding change. The inputs and places stay
fixed, so a row over the caller cannot describe synthetic code. -/
namespace LinkReference.Equivalence.DriverTraceOwes.Control
open SystemLink SystemLink.Meaning DriverPositiveExample
open DriverFramesPair.Example (regularPair)
open TraceCoverage (framedImage)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

computed hdr : List Nat := (framedImage.extract 120 176).toList.map UInt8.toNat
computed tbl : List Nat := (framedImage.extract 192 243).toList.map UInt8.toNat

/-- Extend the first LOAD from 288 to 344 bytes for a fifth header.
Extend the RX LOAD to 16 + 51 bytes. The GNU fixture's table is already
16 bytes past its function. Adjust the row length to the eight-byte
caller, retaining the signed displacement and frame steps. -/
private noncomputable def byte (i : Nat) : UInt8 :=
  if i == 56 then 5
  else if i == 96 || i == 104 then 88
  else if i == 152 || i == 160 then 67
  else if 288 ≤ i && i < 344 then
    if 296 ≤ i && i < 314 && i % 8 < 2 then 16 else UInt8.ofNat hdr[i-288]!
  else if i == 4112+32 then 8
  else if 4112 ≤ i && i < 4163 then UInt8.ofNat tbl[i-4112]!
  else PC.file.get! i

noncomputable def altered : ByteArray :=
  ⟨Array.ofFn (n := PC.file.size) fun i => byte i⟩

private theorem size : altered.size = PC.file.size := by
  change (Array.ofFn (n := PC.file.size) fun i => byte i).size = _
  rw [Array.size_ofFn]

private theorem bytes (i : Nat) :
    Relr.Elf.bytes altered i = if i < PC.file.size then (byte i).toNat else 0 := by
  unfold Relr.Elf.bytes
  split
  · rename_i h
    rw [ite_eq_left (size ▸ h)]
    simp [altered,ByteArray.get]
  · rename_i h
    rw [ite_eq_right (size ▸ h)]

private theorem get (i : Nat) : altered.get! i =
    UInt8.ofNat (if i < PC.file.size then (byte i).toNat else 0) := by
  rw [SparseFile.get_byte,bytes]

private theorem extract (a b : Nat) :
    altered.extract a b =
      ⟨((List.range (min b PC.file.size - a)).map fun i => byte (a+i)).toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  simp only [altered,ByteArray.data_extract,Array.getElem?_extract,Array.size_ofFn]
  by_cases h : i < min b PC.file.size - a
  · rw [ite_eq_left h,Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega)]
    simp [List.getElem?_range h]
  · rw [ite_eq_right h]
    simp [Nat.not_lt.mp h]

attribute [local cbv_opaque] altered
attribute [local cbv_eval] size bytes get extract

private def row : Case.Trace := (0x401000,8,[0,0],1,[0,3,8])

noncomputable def observed (f : File) : Bool :=
  let c := { PC.case with file := f }
  c.number 0x401003 4 == some 1 &&
    c.traces.any fun (a,p,t) => t.sorted && c.said a p t == [row]

evaluated parsed : LinkObjects.ResultOf View := View.read altered .x86 PC.places.startup
evaluated view : View := PC.viewOf parsed

private theorem reads : View.read altered .x86 PC.places.startup = .ok view := by
  rw [parsed_is,← view_is]
  rfl

private noncomputable def opened : File :=
  ⟨altered,view,(View.read_sound reads).1,view.spans altered,rfl⟩

private theorem opens : File.open altered PC.places.startup = .ok opened := by
  unfold File.open
  split
  · rename_i v h
    cases reads.symm.trans h
    rfl
  · rename_i e h
    cases reads.symm.trans h

theorem unexpectedRow :
    ∃ f, File.open altered PC.places.startup = .ok f ∧
      noHeader altered = false ∧ observed f = true ∧
      ¬ Delivers .traces { PC.case with file := f } := by
  have check : observed opened = true := by decide_cbv
  refine ⟨opened,opens,by decide_cbv,check,?_⟩
  let c := { PC.case with file := opened }
  have quiet : c.Untraced := by
    have h := inputs PC.bfd.1 regularPair [] PC.places opened
    rw [show PC.program.grown [] = PC.case.program from congrArg Case.program PC.case_is] at h
    exact h
  have live : (0,0x401000) ∈ c.present := by
    change (0,0x401000) ∈ PC.case.present
    rw [← List.contains_iff_mem]
    decide_cbv
  have code : (PC.case.data 0).code = true := by decide_cbv
  have size : (PC.case.data 0).size ≠ 0 := by decide_cbv
  have one : (c.traces.any fun (a,p,t) => t.sorted && c.said a p t == [row]) = true :=
    (Bool.and_eq_true_iff.mp check).2
  cases found : c.traces with
  | none => rw [found] at one; contradiction
  | some x =>
    obtain ⟨a,p,t⟩ := x
    simp only [found,Option.any_some,Bool.and_eq_true,beq_iff_eq] at one
    exact TraceCoverage.unexpected quiet found one.2 live code size (by decide)

#print axioms unexpectedRow
end LinkReference.Equivalence.DriverTraceOwes.Control
