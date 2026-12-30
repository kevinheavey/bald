import PeLinkStages

/-! A program that Bald linked, and that it is what `Formed` asks of a finished file. The proofs about finished files use it to show that their hypotheses can hold.

The program is one function of 11 bytes that returns, with its exception row:

  entry: subq $40, %rsp; xorl %eax, %eax; addq $40, %rsp; retq

Clang 18 assembled it for x86_64-pc-windows-msvc, and Bald linked it as `lld-link /entry:entry /subsystem:console /nodefaultlib /fixed /timestamp:0`. -/
namespace PeLink.Meaning.Shown
open CoreLink
set_option maxRecDepth 100000

def bytes : List UInt8 := [77,90,120,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64] ++
  List.replicate 35 0 ++
  [120,0,0,0,14,31,186,14,0,180,9,205,33,184,1,76,205,33,84,104,105,115,32,112,114,111,103,114,97,109,32,99,97,110,110,111,116,32,98,101,32,114,117,110,32,105,110,32,68,79,83,32,109,111,100,101,46,36,0,0,80,69,0,0,100,134,3,0,0,0,0,0,0,0,0,0,0,0,0,0,240,0,35,0,11,2,14,0,0,2,0,0,0,4,0,0,0,0,0,0,0,16,0,0,0,16,0,0,0,0,0,64,1,0,0,0,0,16,0,0,0,2,0,0,6,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,64,0,0,0,4,0,0,0,0,0,0,3,0,32,129,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,16] ++
  List.replicate 28 0 ++
  [48,0,0,12] ++
  List.replicate 99 0 ++
  [46,116,101,120,116,0,0,0,11,0,0,0,0,16,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,96,46,114,100,97,116,97,0,0,8,0,0,0,0,32,0,0,0,2,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64,46,112,100,97,116,97,0,0,12,0,0,0,0,48,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64] ++
  List.replicate 520 0 ++
  [72,131,236,40,49,192,72,131,196,40,195,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,204,1,4,1,0,4,66] ++
  List.replicate 507 0 ++
  [16,0,0,11,16,0,0,0,32] ++
  List.replicate 502 0
def file : ByteArray := ⟨bytes.toArray⟩

def view : View := { headers file .x64 with unwind := #[{ start := 4096, stop := 4107, data := 8192, packed := false }] }
def runtime : Runtime := ⟨view.unwind,none,none,none⟩

theorem sound : Sound file view where
  framed := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,rfl,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
  placed := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by
    rw [show ((view.regions.toList.filter (·.stored ≠ 0)).map fun r => (r.offset,r.stored)) = [(1024,512),(1536,512),(2048,512)] by decide +kernel]
    simp [Apart],by decide +kernel,by decide +kernel,by
    rw [show view.entry = some 4096 by decide +kernel]
    show (view.mapped file).Allows (·.execute) 4096 1
    decide +kernel⟩
  directories := ⟨by decide +kernel,by decide +kernel⟩
  imports := ⟨[],[],rfl,rfl,by unfold Listed; rw [ite_eq_left (by decide +kernel)],by unfold Listed; rw [ite_eq_left (by decide +kernel)]⟩
  exports := by
    show view.directory 0 = (0,0) ∧ _
    exact ⟨by decide +kernel,rfl⟩
  relocations := ⟨by
    rw [show (view.directory 5) = (0,0) by decide +kernel,show view.relocations.toList = [] from rfl]
    exact .done,by simp [show view.relocations.toList = [] from rfl],fun _ => ⟨rfl,by decide +kernel⟩⟩
  writes := by rw [show view.startupWrites = [] by decide +kernel]; exact .nil
  slots := by rw [show view.pointers = [] by decide +kernel]; exact .nil
  delayed := by intro h; exact absurd h (by decide +kernel)

private theorem ok_of {r : Result α} {x : α} (h : r.toOption = some x) : r = .ok x := by cases r <;> simp_all [Except.toOption]

theorem rows : (view.memory file).checkFrames = .ok runtime.functions := ok_of (by decide +kernel)

theorem facts : RuntimeFacts (view.memory file) runtime where
  frames := Memory.checkFrames_sound rows
  tls := by intro a n h; rw [show (view.memory file).directory 9 = none by decide +kernel] at h; cases h
  noTls := fun _ => rfl
  config := by intro a n h; rw [show (view.memory file).directory 10 = none by decide +kernel] at h; cases h
  noConfig := fun _ => rfl
  resources := by intro a n h; rw [show (view.memory file).directory 2 = none by decide +kernel] at h; cases h
  noResources := fun _ => rfl

/-- What the claim reads. -/
def output : Output := (Meaning.output file view runtime).toOption.get (by rfl)

/-- **The file is what the claim asks of a finished one.** -/
theorem formed : Formed output runtime file where
  sound := sound
  runtime := facts
  unwind := rfl
  tls := rfl
  read := rfl

#print axioms formed
end PeLink.Meaning.Shown
