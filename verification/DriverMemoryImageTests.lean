import DriverMemoryImage

/-! A two-page RW load with a BSS variable at the start of page two.
The first page contains both headers and is sealed after startup. -/
namespace DriverMemoryImage.Tests
open SystemLink SystemLink.Meaning Relr.Elf

private def elf (flags stored mem protectedSize : Nat) : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 65536 ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let row := fun kind bits file size align =>
    digits 4 kind ++ digits 4 bits ++ digits 8 0 ++ digits 8 65536 ++ digits 8 65536 ++
    digits 8 file ++ digits 8 size ++ digits 8 align
  ⟨(header ++ row 1 flags stored mem 4096 ++ row 0x6474e552 4 176 protectedSize 1).toArray⟩

private def bytes := elf 6 176 8192 4096
private def load : Short.Header := ⟨1,6,0,65536,176,8192,4096⟩
private def relroRow : Short.Header := ⟨0x6474e552,4,0,65536,176,4096,1⟩
private def variableData : Contribution := ⟨1,".bss",8,3,8,8,0,0,.empty,#[]⟩
private def placed (f : File) (a : Nat) (enabled : Bool) : Case :=
  ⟨{options := {fixed := true, relro := enabled}, link := default, atoms := #[⟨0,variableData⟩]},
    {base := ({} : Std.HashMap Section Nat).insert (0,1) a, startup := some (0,0)},f⟩

private local instance : DecidableEq Short.Header
  | ⟨k,f,o,a,n,s,l⟩, ⟨k',f',o',a',n',s',l'⟩ =>
    decidable_of_iff (k = k' ∧ f = f' ∧ o = o' ∧ a = a' ∧ n = n' ∧ s = s' ∧ l = l')
      ⟨fun ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ => rfl,Short.Header.mk.inj⟩

private theorem opens {r : Except String File} (ok : r.toOption.isSome) : ∃ f, r = .ok f := by
  cases r with
  | ok f => exact ⟨f,rfl⟩
  | error => contradiction

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem placement (f : File) : Placement (placed f 69632 true) variableData 69632 :=
  ⟨⟨0,rfl,by simp [placed,variableData]⟩,rfl,rfl,rfl,by decide,by decide⟩

private theorem rows : Short.headers bytes = [load,relroRow] := by decide +kernel
private theorem loads : Short.loads bytes = [load] := by rw [Short.loads,rows]; rfl

private theorem kernelLoads : Short.Loads false bytes := by
  constructor
  · constructor
    · decide +kernel
    · rw [loads]
      simp only [List.mem_singleton,forall_eq]
      decide +kernel
    · rw [loads]
      exact .cons (by simp) .nil
  · rw [rows]
    simp [load,relroRow]
  · unfold Short.Visible
    rw [loads]
    exact ⟨load,by simp,by decide +kernel⟩

theorem boundary : ∃ f, File.open bytes (some (0,0)) = .ok f ∧
    let c := placed f 69632 true
    c.present = [(0,69632)] ∧ (c.data 0).size = 8 ∧
    c.sections = true ∧ c.guarded = true ∧ c.applied = true ∧
    (c.fillable && c.bindable && c.counted && c.answerable) = true ∧
    ∀ j < 8, Short.access bytes (69632+j) = 6 ∧
      Relr.Mapping.offsetOf f.view.segments (69632+j) = none ∧
      (Short.Image.fixed bytes (Short.choicesOf f.view)).memory (69632+j) = some (.byte 0) := by
  obtain ⟨f,opened⟩ := opens (r := File.open bytes (some (0,0))) (by decide +kernel)
  have p := placement f
  refine ⟨f,opened,p.facts.1,congrArg Contribution.size p.facts.2.1,?_⟩
  apply image (c := placed f 69632 true) (h := load) (start := 0) opened rfl kernelLoads p
    (by simp [loads]) rfl (by decide) (by decide)
  apply afterRelro
  rw [rows]
  simp [load,relroRow,Case.options,placed]

/-- With the same load and placement, sealing the second page alone
breaks protection, even though the complete sections check still passes. -/
theorem sealedPage : ∃ f, File.open (elf 6 176 8192 8192) (some (0,0)) = .ok f ∧
    (placed f 69632 true).sections = true ∧ (placed f 69632 true).guarded = false := by
  have facts : (File.open (elf 6 176 8192 8192) (some (0,0))).toOption.isSome = true ∧
      Short.headers (elf 6 176 8192 8192) = [load,{relroRow with size := 8192}] := by decide +kernel
  obtain ⟨ok,headers⟩ := facts
  obtain ⟨f,opened⟩ := opens ok
  have p := placement f
  refine ⟨f,opened,DriverBssMemory.sections opened p.facts.2.2.1 (h := load) ?_ ?_,?_⟩
  · rw [p.facts.2.1]
    exact ⟨by rw [Short.loads,headers]; simp [load],rfl,by decide,by decide⟩
  · simp [p.facts.1]
  · apply Bool.eq_false_iff.mpr
    intro bad
    rw [guarded_iff opened p,Permitted,headers] at bad
    simp [load,relroRow,variableData] at bad

private def check (b : ByteArray) (a : Nat) (enabled : Bool) : Option (Bool × Bool) := do
  let c := placed (← (File.open b (some (0,0))).toOption) a enabled
  return (c.sections,c.guarded)

-- One more byte of RELRO reaches the next page. The BSS bytes still pass.
#guard check (elf 6 176 8192 8191) 69632 true == some (true,true)
#guard check (elf 6 176 8192 8192) 69632 true == some (true,false)
#guard check bytes 69632 false == some (true,false)

-- The very same placement loses access or the last zero byte.
#guard check (elf 4 176 8192 4096) 69632 true == some (false,true)
#guard check (elf 6 176 4103 4096) 69632 true == some (false,true)
#guard check bytes 69633 true == some (false,true)

#print axioms boundary
#print axioms sealedPage
end DriverMemoryImage.Tests
