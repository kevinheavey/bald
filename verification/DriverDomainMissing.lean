import DriverGnuDomain
import LinkEvaluate

/-! Extend the raw GNU commands with strict shared links. The original
static grammar and its PC32 restriction stay unchanged. -/
namespace LinkReference.Equivalence.DriverGnuDomain.Strict
open CoreLink Relr.Elf LinkEvaluate

reach named runBind from DriverGnuDomain in LinkReference.Equivalence.DriverGnuDomain

/-- Also admit PLT32 and REX_GOTPCRELX in text and absolute 64-bit
references in data. Check every entry against its section's policy. -/
def extraRela (b : ByteArray) (names length pos : Nat) : Bool :=
  let start := number b (pos+24) 8
  let size := number b (pos+32) 8
  let name := named b names length (number b pos 4)
  let text := name ".rela.text"
  number b (pos+4) 4 == 4 && number b (pos+8) 8 == 64 &&
    number b (pos+48) 8 ≤ 4096 && number b (pos+56) 8 == 24 &&
    start + size ≤ b.size && size % 24 == 0 && size / 24 ≤ 256 &&
    (text || name ".rela.data") && (List.range (size / 24)).all fun i =>
      let code := number b (start+24*i+8) 4
      if text then code == 2 || code == 4 || code == 42 else code == 1

/-- Same directory, header, table and resource checks as regular. -/
def regularForShared (b : ByteArray) : Bool :=
  let base := number b 40 8
  let count := number b 60 2
  let index := number b 62 2
  let table := base + 64*index
  let names := number b (table+24) 8
  let length := number b (table+32) 8
  64 ≤ b.size && b.size ≤ 1048576 && count ≤ 64 && header b && number b 32 8 == 0 &&
    number b 52 2 == 64 && number b 56 2 == 0 && number b 58 2 == 64 &&
    64 ≤ base && base + 64*count ≤ b.size && index < count &&
    number b (table+4) 4 == 3 && names + length ≤ b.size &&
    (List.range count).any (fun i => number b (base + 64*i + 4) 4 == 2) &&
    (List.range count).any (fun i => number b (base + 64*i + 4) 4 == 1) &&
    (List.range count).all fun i =>
      smallSection b names length (base + 64*i) || extraRela b names length (base + 64*i)

theorem includes {b} (h : regular b = true) : regularForShared b = true := by
  simp only [regular,regularForShared,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,List.all_eq_true.mpr fun i hi => ?_⟩
  rw [List.all_eq_true.mp h.2 i hi]
  rfl

def words (paths : List String) : List String :=
  ["-shared","-z","defs","-z","noexecstack","-o","out"] ++ paths

def Input (files : Files) (p : String) : Prop :=
  path p = true ∧ p.startsWith "@" = false ∧ files.known p = true ∧
    ∃ b, files.read p = some b ∧ regularForShared b = true

def Extended (files : Files) (args : List String) : Prop :=
  Domain files args ∨ ∃ paths, args = words paths ∧ paths ≠ [] ∧ paths.length ≤ 64 ∧
    ∀ p ∈ paths, Input files p

variable {files : Files} {args : List String}

/-- In both branches every file operand has the bounded object shape.
Only the new branch can use the additional relocation kinds. -/
theorem operands (h : Extended files args) :
    ∃ ps, (args = words ps ∨ ∃ strip, args = argv strip ps) ∧
      ps ≠ [] ∧ ps.length ≤ 64 ∧ ∀ p ∈ ps, Input files p := by
  rcases h with ⟨s,ps,e,ne,few,direct⟩ | ⟨ps,e,ne,few,direct⟩
  · refine ⟨ps,.inr ⟨s,e⟩,ne,few,?_⟩
    intro p hp
    obtain ⟨name,plain,known,b,read,small⟩ := direct p hp
    exact ⟨name,plain,known,b,read,includes small⟩
  · exact ⟨ps,.inl e,ne,few,direct⟩

theorem command (h : Extended files args) :
    args.length ≤ 71 ∧ inv.select args = .ok (⟨.bfd,false⟩,args) ∧
    ∀ p ∈ args, p.startsWith "@" = false := by
  rcases h with old | ⟨ps,rfl,_,few,direct⟩
  · exact ⟨Nat.le.step (bounded old),profile old,responseFree old⟩
  refine ⟨by simp [words]; omega,rfl,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with flag | file
  · have clean := List.all_eq_true.mp (show (words []).all (fun w => !(w.startsWith "@")) = true
      by decide +kernel) p (by simpa [words] using flag)
    simpa using clean
  · exact (direct p file).2.1

theorem expands (h : Extended files args) :
    (inv.expand args : Snapshot _) = pure args := by
  unfold Invocation.expand
  rw [(command h).2.1]
  exact expandPlain .gnu 15 (command h).2.2

/-- Dispatch still goes through the regular object reader even if editing fails. -/
theorem Input.openFile {p} (h : Input files p) :
    ∃ b, b.size ≤ 1048576 ∧ number b 18 2 = 62 ∧ files.read p = some b ∧
      ∀ r mode, (System.openInput r (.file p mode) : Snapshot _).run files =
        (SystemLink.Finish.edit r.finish r.options p false b).map SystemLink.Input.object := by
  obtain ⟨_,_,known,b,read,small⟩ := h
  have disk : (Disk.read p : Snapshot _).run files = .ok b := by
    change (if files.known p then (match files.read p with | some x => Except.ok x | none => _) else _) = _
    rw [ite_eq_left known,read]
  simp only [regularForShared,header,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    decide_eq_true_eq,and_assoc] at small
  obtain ⟨_,size,_,elf,_,little,_,_,kind,machine,_,plain,_⟩ := small
  refine ⟨b,size,machine,read,?_⟩
  intro r mode
  have magic : number b 0 4 = 0x464c457f := eq_of_beq elf
  have compiled : (LinkReference.Command.compiled p b : Snapshot _).run files = .ok () := by
    unfold LinkReference.Command.compiled LinkReference.Command.isBitcode
    rw [magic,plain]
    rfl
  have ty : (Format.of b).number b 16 2 = 1 := by
    rw [Format.number_little,kind]
    simp [Format.of,little]
  unfold System.openInput System.Reader.object
  simp only [runBind,disk,Except.bind,compiled,elf,ite_true,ty]
  cases e : SystemLink.Finish.edit r.finish r.options p false b <;> rfl

#print axioms operands
#print axioms expands
#print axioms Input.openFile
end LinkReference.Equivalence.DriverGnuDomain.Strict
