import LibraryStage
import SystemLinkArchiveProofs

/-! A regular object cannot also be an input to the library reader. The two readers
consult the same machine and require distinct values of e_type. -/
namespace DriverNoLibraries
open SystemLink SystemLink.Stages
open CoreLink (Files)
open LinkReference

/-- Direct paths in the expanded command. Only the files named here are constrained.
The objects may have unresolved or conflicting symbols. -/
def Regular (disk : Files) (args : List ScriptSource.Argument) : Prop :=
  ∀ a ∈ args, ∃ path mode b f, a = .file path mode ∧ disk.read path = some b ∧
    Machine.ofFile b = some .x86 ∧ ObjectFile.read path b = .ok f

/-- The bytes actually supplied under a path, irrespective of its spelling. -/
def Supplied (disk : Files) (args : List ScriptSource.Argument) (path : String) (b : ByteArray) : Prop :=
  (∃ mode, ScriptSource.Argument.file path mode ∈ args) ∧ disk.read path = some b

variable {disk : Files} {args : List ScriptSource.Argument} {path name : String} {b : ByteArray}

/-- The identification bytes checked by the decoder include the ELF magic. -/
private theorem magic {fmt : Relr.Elf.Format} {machine : Nat} {info : Relr.Elf.Objects.FileInfo}
    (ok : fmt.readInfo 1 machine b = .ok info) : Relr.Elf.number b 0 4 = 0x464c457f := by
  unfold Relr.Elf.Format.readInfo at ok
  dsimp only at ok
  generalize hc : (b.size ≥ fmt.header && _ && _ && _ && _ && _ && _ : Bool) = c at ok
  cases c with
  | false => cases ok
  | true =>
    simp only [Bool.and_eq_true] at hc
    have ident := List.all_eq_true.mp hc.1.1.1.1.1.2
    have first (i : Nat) (h : i < 4) :
        Relr.Elf.bytes b i = ([127,69,76,70] : List Nat)[i]?.getD 0 := by
      rw [eq_of_beq (ident i (List.mem_range.mpr (by omega)))]
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _+4 => omega
    change Relr.value [Relr.Elf.bytes b 0,Relr.Elf.bytes b 1,Relr.Elf.bytes b 2,Relr.Elf.bytes b 3] = _
    rw [first 0 (by decide),first 1 (by decide),first 2 (by decide),first 3 (by decide)]
    rfl

/-- Recover both tests used by System.openInput. -/
theorem relocatable {f : ObjectFile} (ok : ObjectFile.read path b = .ok f) :
    isElf b = true ∧ (Relr.Elf.Format.of b).number b 16 2 = 1 := by
  cases dec : ObjectFile.decode b with
  | error => unfold ObjectFile.read at ok; rw [dec] at ok; cases ok
  | ok obj =>
    unfold ObjectFile.decode at dec
    cases mach : Machine.ofFile b with
    | none => rw [mach] at dec; cases dec
    | some m =>
      rw [mach] at dec
      obtain ⟨_,info,_⟩ := CoreLink.bind_ok.mp dec
      unfold Machine.ofFile at mach
      have test := List.find?_some mach
      simp only [Bool.and_eq_true,beq_iff_eq] at test
      have fmt := test.1
      refine ⟨beq_iff_eq.mpr (magic info),?_⟩
      rw [← fmt]
      exact (Relr.Elf.Format.readInfo_kind info).1

theorem Regular.header (reg : Regular disk args) (src : Supplied disk args path b) :
    isElf b = true ∧ (Relr.Elf.Format.of b).number b 16 2 = 1 := by
  obtain ⟨⟨mode,mem⟩,found⟩ := src
  obtain ⟨_,_,_,_,eq,read,_,ok⟩ := reg _ mem
  cases eq
  cases Option.some.inj (found.symm.trans read)
  exact relocatable ok

theorem Regular.excludes (reg : Regular disk args) (src : Supplied disk args path b)
    {lib : SharedFile} (ok : SharedFile.read path name b = .ok lib) : False := by
  obtain ⟨_,mach,kind,_⟩ := SharedFile.read_exact ok
  unfold Machine.ofFile at mach
  have test := List.find?_some mach
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  have fmt := test.1
  unfold Machine.read at kind
  rw [fmt,(reg.header src).2] at kind
  contradiction

variable {read : String → String → ByteArray → Option Library} {tables : ByteArray → Prop}

/-- LibraryClaim.sound on each supplied file, even for an arbitrary parser. -/
theorem Regular.sound (reg : Regular disk args) (src : Supplied disk args path b) (f : SharedFile) (l : Library) :
    SharedFile.read path name b = .ok f → f.machine = .x86 → intact b f = true → tables b →
    read path name b = some l → l.Reads f :=
  fun ok => (reg.excludes src ok).elim

/-- LibraryClaim.complete on the same files. -/
theorem Regular.complete (reg : Regular disk args) (src : Supplied disk args path b) (f : SharedFile) :
    Spelt path → Spelt name → SharedFile.read path name b = .ok f → f.machine = .x86 → tidy b = true →
    (read path name b).isSome :=
  fun _ _ ok => (reg.excludes src ok).elim

/-- The global claim still needs both fields elsewhere. Changing the parser on
these inputs preserves the original, unrestricted LibraryClaim. -/
theorem Regular.transfer (reg : Regular disk args) {other : String → String → ByteArray → Option Library}
    (same : ∀ p n bytes, ¬ Supplied disk args p bytes → other p n bytes = read p n bytes)
    (claim : LibraryClaim read tables) : LibraryClaim other tables where
  sound p n bytes f l := by
    by_cases src : Supplied disk args p bytes
    · exact reg.sound src f l
    rw [same p n bytes src]
    exact claim.sound p n bytes f l
  complete p n bytes f := by
    by_cases src : Supplied disk args p bytes
    · exact reg.complete src f
    rw [same p n bytes src]
    exact claim.complete p n bytes f

end DriverNoLibraries
