import DriverBssMemory

/-! A fixed ELF64 file with one RW load. Eight bytes follow the load
in the file too, deliberately nonzero at both ends. -/
namespace DriverBssMemory.Examples
open SystemLink SystemLink.Meaning

private def image : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0, 0,0,0,0,0,0,0,0,
  2,0,62,0,1,0,0,0, 0,0,1,0,0,0,0,0,
  64,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,64,0,56,0, 1,0,64,0,0,0,0,0,
  1,0,0,0,6,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,1,0,0,0,0,0, 0,0,1,0,0,0,0,0,
  128,0,0,0,0,0,0,0, 136,0,0,0,0,0,0,0,
  0,16,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  171,0,0,0,0,0,0,205]⟩

private def load : Short.Header := ⟨1,6,0,65536,128,136,4096⟩

private def placed (f : File) (a n : Nat) (range : Nat × Nat := (0,0)) : Case :=
  let d : Contribution := ⟨1,".bss",8,3,1,n,0,0,.empty,#[]⟩
  ⟨{options := {fixed := true}, link := default, atoms := #[⟨0,d⟩]},
    {base := ({} : Std.HashMap Section Nat).insert (0,1) a, startup := some range},f⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem opened : ∃ f, File.open image (some (0,0)) = .ok f := by
  have ok : (match File.open image (some (0,0)) with
    | .ok _ => true | .error _ => false) = true := by decide +kernel
  split at ok
  · rename_i f h
    exact ⟨f,h⟩
  · exact nomatch ok

private theorem rows : Short.headers image = [load] := by rfl
private theorem loads : Short.loads image = [load] := by rw [Short.loads,rows]; rfl

private theorem kernelLoads : Short.Loads false image := by
  constructor
  · constructor
    · decide +kernel
    · rw [loads]
      simp only [List.mem_singleton,forall_eq]
      decide +kernel
    · rw [loads]
      exact .cons (by simp) .nil
  · rw [rows]
    simp [load]
  · unfold Short.Visible
    rw [loads]
    exact ⟨load,by simp,by decide +kernel⟩

private theorem data (f : File) (a n : Nat) (range : Nat × Nat) :
    (placed f a n range).data 0 = ⟨1,".bss",8,3,1,n,0,0,.empty,#[]⟩ := by
  simp [Case.data,placed,Contribution.code]

private theorem kept (f : File) (a n : Nat) (range : Nat × Nat := (0,0)) :
    Kept (placed f a n range) 0 a := by
  constructor
  · simp [Case.present,placed]
  all_goals rw [data]
  all_goals simp [Contribution.alloc,Contribution.writes,Contribution.code,Contribution.tls,Nat.mod_one]

/-- Both endpoints are tight. Apply the section and post-startup
theorems together to the same successfully opened file. -/
theorem boundary : ∃ f, File.open image (some (0,0)) = .ok f ∧
    (placed f 65664 8).sections = true ∧
    ∀ i < 8, (Short.Image.fixed image (Short.choicesOf f.view)).memory (65664+i) = some (.byte 0) := by
  obtain ⟨f,ok⟩ := opened
  have tail : Tail image load 65664 8 := ⟨by simp [loads],rfl,by decide,by decide⟩
  refine ⟨f,ok,sections (c := placed f 65664 8) ok (kept ..) (h := load) (by rw [data]; exact tail) ?_,
    fun _ lt => fixed ok tail kernelLoads lt⟩
  intro p mem ne
  exact (ne (by simpa [Case.present,placed] using mem)).elim

/-- The last stored byte is itself zero. Extending across it loses
the single-span zero witness, while staying within memory. -/
theorem crossing : ∃ f, File.open image (some (0,0)) = .ok f ∧
    (placed f 65663 9).sections = false := by
  obtain ⟨f,ok⟩ := opened
  exact ⟨f,ok,overlap (c := placed f 65663 9) (h := load) ok (kept ..) (by rw [data]; rfl)
    (by simp [loads]) (by decide) (by decide) (by rw [data]; decide) (by rw [data]; decide)⟩

private def check (b : ByteArray) (a n : Nat) : Option Bool :=
  match File.open b (some (0,0)) with
  | .error _ => none
  | .ok f => some (placed f a n).sections

#guard check image 65664 8 == some true
#guard check image 65671 1 == some true
#guard check image 65672 0 == some true
#guard check image 65672 1 == some false
#guard check image 65664 9 == some false
#guard check image 65663 1 == some true
#guard check image 65663 2 == some false
#guard check (image.set! 127 1) 65663 1 == some false
#guard check (image.set! 68 4) 65664 8 == some false
#guard check (image.set! 96 129) 65664 8 == some false
#guard check (image.set! 104 127) 65664 8 == none

-- A single R_X86_64_IRELATIVE record at offset 120, targeting the
-- first eight bytes of a sixteen-byte tail.
private def relocated : ByteArray :=
  ((image.extract 0 120).set! 96 144).set! 104 160 ++
    ⟨#[144,0,1,0,0,0,0,0, 37,0,0,0,0,0,0,0, 0,0,1,0,0,0,0,0]⟩

theorem touched : ∃ f, File.open relocated (some (65656,65680)) = .ok f ∧
    (placed f 65687 8 (65656,65680)).holds 0 65687 = false := by
  have ok : (match File.open relocated (some (65656,65680)) with
    | .ok f => decide ((65680,8) ∈ f.view.writes f.bytes)
    | .error _ => false) = true := by decide +kernel
  split at ok
  · rename_i f openedFile
    exact ⟨f,openedFile,written (kept f 65687 8 (65656,65680)) (of_decide_eq_true ok)
      (x := 65687) (by rw [data]; decide) (by decide)⟩
  · exact nomatch ok

private def startup (a : Nat) : Option Bool :=
  match File.open relocated (some (65656,65680)) with
  | .error _ => none
  | .ok f => some (placed f a 8 (65656,65680)).sections

#guard startup 65680 == some false
#guard startup 65687 == some false
#guard startup 65688 == some true

#print axioms boundary
#print axioms crossing
#print axioms touched
end DriverBssMemory.Examples
