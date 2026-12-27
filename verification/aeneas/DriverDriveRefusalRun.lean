import DriverDriveRefusalPaths
import DriverGnuDomain

/-! Partial normal execution of script_errors::locate. Interpret the
checked str, iterator, Option and slice operations on their projections.
The scan stops unsupported on the Some(script) edge. No meaning for
uses, path cloning or context is needed on a binary-only snapshot. -/
namespace LinkReference.Equivalence.DriverDriveRefusal
open CoreLink (Files)
open Control_DriveRefusal Control_bald_elf_driver

set_option maxRecDepth 8192

/-- First split, retaining the suffix. Delimiters are nonempty ASCII,
so the same boundaries are found on chars and on the UTF-8 string. -/
private def afterFirst (needle : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: cs =>
    if needle.isPrefixOf (c :: cs) then some ((c :: cs).drop needle.length)
    else afterFirst needle cs

/-- Second split retains the prefix. Even the empty name can match. -/
def quoted (text marker : String) : Option (List Char) := do
  let rest ← afterFirst marker.toList text.toList
  guard (rest.contains '`')
  return rest.takeWhile (· != '`')

def symbol (text : String) : Option (List Char) :=
  (quoted text before).filter (fun _ => ending.toList.isSuffixOf text.toList)

/-- The small-file metadata test may prevent a read. A missing read is
also a Break from Option::branch. For ordinary regular files, use the
snapshot size for metadata and its contents for a successful read. -/
def candidate (bytes : Option ByteArray) : Option ByteArray := do
  let b ← bytes.filter (fun b => b.size ≤ (16 <<< 20))
  guard (!b.data.toList.contains 0)
  return b

def Binary (fs : Files) : Prop :=
  ∀ p b, fs.read p = some b → (0 : UInt8) ∈ b.data.toList

theorem regularZero {b : ByteArray} (h : DriverGnuDomain.regular b = true) :
    (0 : UInt8) ∈ b.data.toList := by
  simp only [DriverGnuDomain.regular,Bool.and_eq_true,and_assoc] at h
  have big : 64 ≤ b.size := of_decide_eq_true h.1
  have head := h.2.2.2.1
  simp only [DriverGnuDomain.header,Bool.and_eq_true,beq_iff_eq,and_assoc] at head
  have zero : Relr.Elf.bytes b 7 = 0 := head.2.2.2.2.1
  have pos : 7 < b.size := by omega
  simp only [Relr.Elf.bytes,dite_eq_left pos] at zero
  have eq : b.get 7 pos = 0 := UInt8.toNat_inj.mp zero
  rw [← eq]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem (xs := b.data) (i := 7) pos)

theorem rejects (fs : Files) (h : Binary fs) (p : String) :
    candidate (fs.read p) = none := by
  cases read : fs.read p with
  | none => rfl
  | some b =>
    have zero : (0 : UInt8) ∈ b.data := Array.mem_toList_iff.mp (h p b read)
    simp [candidate,Option.filter,zero,guard]

abbrev Hits := List (String × Nat)

/-- bb23 through bb81. Each rejection returns to next with _54 intact.
An outer none denotes an unsupported control path, distinct from the
successful observation of an empty accumulator. -/
def scan (fs : Files) (resolve : String → String) (found : Hits) :
    List String → Option Hits
  | [] => if nextPath data_fn_locate false then some found else none
  | p :: ps => do
    guard (nextPath data_fn_locate true)
    let script := candidate (fs.read (resolve p))
    guard (skipPath data_fn_locate script.isSome)
    scan fs resolve found ps

theorem scanBinary (fs : Files) (h : Binary fs) (resolve : String → String)
    (found : Hits) (ps : List String) : scan fs resolve found ps = some found := by
  have checks := loopCode_ok
  simp only [loopCode, Bool.and_eq_true] at checks
  induction ps with
  | nil => simp [scan,checks.1.1.2]
  | cons p ps ih =>
    simp [scan,rejects fs h,checks.1.1.1,checks.1.2,guard,ih]

/-- CommonArgs.aux_files is empty. Take the two ordinary file_path
projections (both Some), chain, sort and deduplicate. scanBinary is
independent of path order, multiplicity and the context's resolver. -/
def collect (inputs : List String) : List String :=
  let files := inputs.filterMap (fun p => some p)
  (([] ++ files).mergeSort).eraseDups

variable {ε : Type}

/-- The two original-error moves are checked at bb98 and bb48. Only
the length of _54 matters for the latter. The assigned name is dead
on this path, since uses is never reached. -/
def locate (fs : Files) (resolve : String → String) (inputs : List String)
    (text : String) (error : ε) : Option ε := do
  guard (quoteCode && filterCode)
  match symbol text with
  | none => return error
  | some name =>
    let _assigned := (quoted text assignment).getD name
    guard (setupCode && readCode)
    let found ← scan fs resolve [] (collect inputs)
    guard (lastPath data_fn_locate (found.length == 1))
    return error

theorem unchanged (fs : Files) (h : Binary fs) (resolve : String → String)
    (inputs : List String) (text : String) (e : ε) :
    locate fs resolve inputs text e = some e := by
  have checks := loopCode_ok
  simp only [loopCode, Bool.and_eq_true] at checks
  cases hit : symbol text <;>
    simp [locate,quoteCode_ok,filterCode_ok,hit,setupCode_ok,readCode_ok,
      scanBinary fs h,checks.2,guard]

#print axioms regularZero
#print axioms rejects
#print axioms scanBinary
#print axioms unchanged
end LinkReference.Equivalence.DriverDriveRefusal
