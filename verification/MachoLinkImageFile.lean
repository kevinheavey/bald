import MachoLinkImage
import MachoLinkReadCommands

/-! Check every image in a file. A universal file has no target architecture
to select and no fallback from one CPU subtype to another. -/
namespace MachoLink
open CoreLink

abbrev ImageSlice := Nat × Nat × ByteArray

/-- One view per table entry, in order. Compare the full CPU fields too:
two subtypes can have the same Arch, and the high byte carries capabilities. -/
inductive SliceFacts : List ImageSlice → List View → Prop where
  | nil : SliceFacts [] []
  | cons {cpu sub b v rest vs} :
      Image.imageArch cpu sub = some v.arch →
      Relr.Elf.number b 4 4 = cpu → Relr.Elf.number b 8 4 = sub →
      Image.read b = .ok v → Facts b v → SliceFacts rest vs →
      SliceFacts ((cpu,sub,b) :: rest) (v :: vs)

private def checkSlices (i : Nat) (entries : List ImageSlice) :
    Result {vs : List View // SliceFacts entries vs} :=
  match entries with
  | [] => .ok ⟨[],.nil⟩
  | (cpu,sub,b) :: rest => do
    let some arch := Image.imageArch cpu sub
      | throw s!"unsupported universal slice {i}: CPU {cpu} subtype {sub}"
    let name := s!"universal slice {i} ({Read.archName arch})"
    match h : check b with
    | .error e => throw s!"{name}: {e}"
    | .ok v =>
      if same : Image.imageArch cpu sub = some v.arch ∧
          Relr.Elf.number b 4 4 = cpu ∧ Relr.Elf.number b 8 4 = sub then
        let tail ← checkSlices (i+1) rest
        let valid := check_sound h
        return ⟨v :: tail.val,.cons same.1 same.2.1 same.2.2 valid.1 valid.2 tail.property⟩
      else throw s!"{name}: architecture disagrees with Mach header"

def FileFacts (b : ByteArray) (vs : List View) : Prop :=
  if Read.universal b then
    ∃ entries, Read.slices b = .ok entries ∧ entries.isEmpty = false ∧ SliceFacts entries.toList vs
  else ∃ v, vs = [v] ∧ Image.read b = .ok v ∧ Facts b v

def checkFile (b : ByteArray) : Result (List View) := do
  if Read.universal b then
    let entries ← Read.slices b
    require (!entries.isEmpty) "empty universal file"
    return (← checkSlices 1 entries.toList).val
  else return [← check b]

theorem checkFile_sound {b : ByteArray} {vs : List View} (ok : checkFile b = .ok vs) :
    FileFacts b vs := by
  unfold checkFile at ok
  unfold FileFacts
  split
  · rename_i h
    rw [ite_eq_left h] at ok
    simp only [bind_ok] at ok
    obtain ⟨entries,read,_,nonempty,views,_,result⟩ := ok
    have eq : views.val = vs := Except.ok.inj result
    exact ⟨entries,read,by simpa [require_ok] using nonempty,eq ▸ views.property⟩
  · rename_i h
    rw [ite_eq_right h] at ok
    obtain ⟨v,checked,eq⟩ := bind_ok.mp ok
    exact ⟨v,(Except.ok.inj eq).symm,check_sound checked⟩

end MachoLink
