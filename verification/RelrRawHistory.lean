import RelrRaw

/-!
Each success supplies a candidate plus at least one independent image.
Every image is read with the same raw input bytes. A refusal supplies
only the bytes seen on disk, and must preserve the entire last checkpoint.
-/
namespace Relr.Elf.Raw

open Mixed

/-- Compare without allocating an array of boxed bytes. -/
private def samePrefix (b c : ByteArray) : Nat → Bool
  | 0 => true
  | i+1 => if b.get! i == c.get! i then samePrefix b c i else false

def identical (b c : ByteArray) := b.size == c.size && samePrefix b c b.size

private theorem same_prefix (b c : ByteArray) (n : Nat) :
    samePrefix b c n = true ↔ ∀ i, i < n → b.get! i = c.get! i := by
  induction n with
  | zero => simp [samePrefix]
  | succ n ih =>
    simp only [samePrefix, beq_iff_eq]
    split
    · rename_i last
      rw [ih]
      refine ⟨?_, fun h i hi => h i (by omega)⟩
      intro h i hi
      by_cases eq : i = n
      · exact eq.symm ▸ last
      · exact h i (by omega)
    · rename_i diff
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => diff (h n (by omega))

theorem identical_iff (b c : ByteArray) : identical b c ↔ b = c := by
  rw [identical, Bool.and_eq_true, beq_iff_eq, same_prefix]
  refine ⟨?_, fun h => h ▸ ⟨rfl,fun _ _ => rfl⟩⟩
  rintro ⟨size, all⟩
  cases b with | mk b =>
  cases c with | mk c =>
  congr 1
  apply Array.ext b c size
  intro i hi hj
  have eq := all i hi
  simp only [ByteArray.get!, Array.get!, Array.getD, dif_pos hi, dif_pos hj] at eq
  exact eq

structure Candidate where
  -- Newly published snapshot.
  file : ByteArray
  inputs : List ByteArray
  -- Fresh, strict output, followed by additional routes.
  fresh : ByteArray
  extra : List (Bool × ByteArray)

structure Snapshot where
  file : ByteArray
  inputs : List ByteArray
  view : View

inductive Event where
  | publish (group : Candidate)
  | refuse (file : ByteArray)

def checkReferences (inputs : List ByteArray) : List (Bool × ByteArray) → Except String Unit
  | [] => .ok ()
  | (strict,b) :: rest =>
    match inspect b inputs strict with
    | .error reason => .error reason
    | .ok _ => checkReferences inputs rest

def publish (g : Candidate) : Except String Snapshot :=
  match inspect g.file g.inputs true with
  | .error reason => .error reason
  | .ok v =>
    match checkReferences g.inputs ((true,g.fresh) :: g.extra) with
    | .error reason => .error reason
    | .ok _ => .ok ⟨g.file, g.inputs, v⟩

def step (prior : Option Snapshot) : Event → Except String Snapshot
  | .publish g => publish g
  | .refuse b =>
    match prior with
    | none => .error "refusal before initial image"
    | some latest =>
      if identical b latest.file then .ok latest else .error "refusal changed published bytes"

def run : Option Snapshot → List Event → Except String (List Snapshot)
  | _, [] => .ok []
  | prior, e :: es =>
    match step prior e with
    | .error reason => .error reason
    | .ok next =>
      match run (some next) es with
      | .error reason => .error reason
      | .ok suffix => .ok (next :: suffix)

end Relr.Elf.Raw
