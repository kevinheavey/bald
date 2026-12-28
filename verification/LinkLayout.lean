import LinkLayoutCore
import LinkReferenceSeparation
import RelrFileHistory

namespace LinkLayout
open Relr Relr.Store

@[simp] theorem Form.decode_unsigned (x : Int) (raw : Nat) :
    Form.unsigned.decode (Form.unsigned.negative x) raw = Form.unsigned.extend raw := by
  simp [decode,negative,mixed]
@[simp] theorem Form.decode_signed (x : Int) (raw : Nat) :
    Form.signed.decode (Form.signed.negative x) raw = Form.signed.extend raw := by
  simp [decode,negative,mixed]
@[simp] theorem Form.decode_wide (x : Int) (raw : Nat) :
    Form.wide.decode (Form.wide.negative x) raw = Form.wide.extend raw := by
  simp [decode,negative,mixed]
@[simp] theorem Form.decode_byte (x : Int) (raw : Nat) :
    Form.byte.decode (Form.byte.negative x) raw = Form.byte.extend raw := by
  simp [decode,negative,mixed]

theorem Form.bits_fit (k : Form) (x : Int) : k.bits x < 256 ^ k.width := by
  cases k <;> simp [bits, width] <;> omega

theorem Form.extend_bits (k : Form) (x : Int) (ok : k.admit x) :
    k.decode (k.negative x) (k.bits x) % modulus = x % modulus := by
  -- Narrowing the signed representative preserves the low bytes.
  have eq : signed64 x % modulus = x % modulus := by
    rw [signed64]
    split <;> simp
  have low : k.bits x = k.bits (signed64 x) := by
    have div : (256 ^ k.width : Int) ∣ modulus := by cases k <;> decide
    unfold bits
    rw [← Int.emod_emod_of_dvd x div, ← Int.emod_emod_of_dvd (signed64 x) div, eq]
  cases k
  case byte | unsigned | wide =>
    simp [extend, bits, width, admit, modulus] at ok ⊢ <;> omega
  all_goals
    rw [low, ← eq]
    apply congrArg (· % modulus)
    simp [decode, negative, mixed, extend, bits, width, admit] at ok ⊢
    omega

theorem signed_exact (x : Int) :
    Form.signed.admit x ↔
    ∃ d : Int, -2147483648 ≤ d ∧ d < 2147483648 ∧ d % modulus = x % modulus := by
  simp only [Form.admit, decide_eq_true_eq]
  constructor
  · intro ok
    refine ⟨signed64 x, ok.1, ok.2, ?_⟩
    unfold signed64 modulus
    split <;> omega
  · rintro ⟨d, lo, hi, eq⟩
    unfold signed64 modulus at *
    split <;> omega

def Field.write (f : Field) : Write :=
  FileHistory.word f.width false f.file (f.kind.form.bits f.expression)

@[simp] theorem Field.length (f : Field) : f.write.bytes.length = f.width :=
  word_size _ _ false

def Field.fits (f : Field) (size : Nat) : Bool :=
  decide (f.file + f.width ≤ size ∧ f.place < 2^64 ∧ f.target < 2^64 ∧
    -(2^63) ≤ f.addend ∧ f.addend < 2^63 ∧ (f.kind = .literal → f.target = 0)) &&
    f.kind.form.admit f.expression

def Field.apart (f g : Field) : Prop :=
  f.file + f.width ≤ g.file ∨ g.file + g.width ≤ f.file

instance (f g : Field) : Decidable (f.apart g) := by unfold Field.apart; infer_instance

def Allowed (size : Nat) (fs : List Field) :=
  (∀ f ∈ fs, f.fits size = true) ∧ fs.Pairwise Field.apart

/-- One field can represent a single literal byte. Sort a projection
of the file spans for validation, keeping the writer's order intact. -/
def checkFields (size : Nat) (fs : List Field) :=
  fs.all (·.fits size) &&
    LinkReference.Intervals.check (fs.map fun f => ⟨f.file,f.width⟩)

theorem checkFields_iff (size : Nat) (fs : List Field) :
    checkFields size fs ↔ Allowed size fs := by
  rw [checkFields,Bool.and_eq_true,List.all_eq_true,LinkReference.Intervals.separated,
    List.pairwise_map]
  rfl

instance (size : Nat) (fs : List Field) : Decidable (Allowed size fs) := by
  unfold Allowed
  infer_instance

def allowedSorted (size : Nat) (fs : List Field) : Decidable (Allowed size fs) :=
  decidable_of_iff (checkFields size fs) (checkFields_iff size fs)

@[csimp] theorem sorted_decision : instDecidableAllowed = allowedSorted := by
  funext size fs
  exact Subsingleton.elim ..

def Holds (b : File) (f : Field) := read b f.file f.width = f.write.bytes

instance (b : File) (f : Field) : Decidable (Holds b f) := by unfold Holds; infer_instance

def Valid (i : Image) := Allowed i.size i.fields ∧ ∀ f ∈ i.fields, Holds i.bytes f

instance (i : Image) : Decidable (Valid i) := by unfold Valid; infer_instance

def loaded (i : Image) (f : Field) : Int :=
  let raw := value (read i.bytes f.file f.width)
  (f.kind.form.decode (f.kind.form.negative f.expression) raw + f.base) % modulus

def observe (i : Image) (f : Field) := (loaded i f - f.target) % modulus

variable {image old : Image} {f : Field} {size : Nat} {fields : List Field}

theorem raw_ok (h : Valid image) (mem : f ∈ image.fields) :
    value (read image.bytes f.file f.width) = f.kind.form.bits f.expression := by
  have b := read_word image.bytes f.file f.width _ false (f.kind.form.bits_fit f.expression)
  change value (read (applyWrite image.bytes f.write) f.file f.width) = _ at b
  have wr := read_write image.bytes f.write
  rw [Field.length] at wr
  change read _ f.file _ = _ at wr
  rw [h.2 f mem, ← wr, b]

theorem loaded_ok (h : Valid image) (mem : f ∈ image.fields) :
    loaded image f = (↑f.target + f.addend) % modulus := by
  have ok := (Bool.and_eq_true _ _).mp (h.1.1 f mem) |>.2
  have ext := f.kind.form.extend_bits _ ok
  simp only [loaded, raw_ok h mem]
  unfold Field.expression at ext ⊢
  unfold modulus at *
  omega

theorem observe_ok (h : Valid image) (mem : f ∈ image.fields) :
    observe image f = f.addend % 18446744073709551616 := by
  rw [observe, loaded_ok h mem]
  unfold modulus
  omega

def destination (i : Image) (f : Field) : Int :=
  let raw := value (read i.bytes f.file 4)
  ((f.place : Int) + 4 + Form.signed.extend raw) % modulus

theorem call_ok (h : Valid image) (mem : f ∈ image.fields)
    (call : f.kind = .pc32 ∨ f.kind = .plt32) (addend : f.addend = -4) :
    destination image f = f.target := by
  have cap := (of_decide_eq_true ((Bool.and_eq_true _ _).mp (h.1.1 f mem)).1).2.2.1
  have spec := loaded_ok h mem
  rcases call with e|e <;>
    simp [loaded, destination, e, Field.width, Field.base, Kind.form, Form.width,
      addend, modulus] at spec ⊢ <;> omega

theorem pointer_ok (h : Valid image) (mem : f ∈ image.fields)
    (ptr : f.kind = .abs64) (addend : f.addend = 0) :
    value (read image.bytes f.file 8) = f.target := by
  have wr := raw_ok h mem
  have cap := (of_decide_eq_true ((Bool.and_eq_true _ _).mp (h.1.1 f mem)).1).2.2.1
  simp [Field.width, ptr, Kind.form, Form.width, Form.bits, Field.expression,
    Field.base, addend] at wr
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at wr
  exact wr

/-- A reuse decision can skip the store if and only if the physical bytes agree. -/
theorem no_effect (b : File) (x : Field) : applyWrite b x.write = b ↔ Holds b x := by
  constructor
  · intro same
    have w := read_write b x.write
    rw [Field.length, same] at w
    exact w
  · intro held
    funext p
    by_cases inside : x.file ≤ p ∧ p < x.file + x.width
    · have h : p - x.file < (read b x.file x.width).length := by
        rw [read_length]
        omega
      have e := read_at b x.file x.width _ h
      have eq := congrArg (fun bs : List Nat => bs[p - x.file]?) held
      have hw : p - x.file < x.write.bytes.length := by rw [Field.length]; omega
      simp only [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hw, Option.some.injEq] at eq
      rw [changed _ _ _ (by rw [Field.length]; exact inside)]
      simpa only [Nat.add_sub_of_le inside.1] using! eq.symm.trans e
    · apply unchanged
      rw [Field.length]
      change p < x.file ∨ x.file + _ ≤ p
      omega

def writes (keep : Field → Bool) (fs : List Field) :=
  (fs.filter (fun x => !keep x)).map Field.write

private theorem write_frame (keep : Field → Bool) (b : File)
    (apart : ∀ g ∈ fields, f.apart g) :
    read (queue b (writes keep fields)) f.file f.width = read b f.file f.width := by
  apply read_frame
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [Field.length]
  exact (apart x (List.mem_filter.mp hx).1).symm

/-- Any subset of correct fields may be retained. The closure may include
extra users or change order without affecting the meaning of the image. -/
theorem selective (keep : Field → Bool) (b : File) (apart : fields.Pairwise Field.apart)
    (safe : ∀ g ∈ fields, keep g = true → Holds b g) :
    ∀ g ∈ fields, Holds (queue b (writes keep fields)) g := by
  induction fields generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at apart
    rw [List.forall_mem_cons] at safe ⊢
    have unchanged : ∀ g ∈ xs, keep g = true → Holds (applyWrite b x.write) g := by
      intro g hg hk
      unfold Holds
      rw [read_disjoint b _ _ _ (by rw [Field.length]; exact apart.1 g hg)]
      exact safe.2 g hg hk
    by_cases reuse : keep x = true
    · have eq : writes keep (x :: xs) = writes keep xs := by simp [writes, reuse]
      rw [eq]
      refine ⟨?_, ih _ apart.2 safe.2⟩
      unfold Holds
      rw [write_frame keep b apart.1]
      exact safe.1 reuse
    · have eq : writes keep (x :: xs) = x.write :: writes keep xs := by simp [writes, reuse]
      rw [eq, queue_cons]
      refine ⟨?_, ih _ apart.2 unchanged⟩
      unfold Holds
      rw [write_frame keep _ apart.1]
      have w := read_write b x.write
      rw [Field.length] at w
      exact w

def publish (b : File) (keep : Field → Bool) (size : Nat) (fs : List Field) : Option Image :=
  if Allowed size fs then some ⟨size, fs, queue b (writes keep fs)⟩ else none

def fresh (size : Nat) (fs : List Field) :=
  publish (fun _ => 0) (fun _ => false) size fs

/-- Compare bytes in the physical file. The old index may itself be stale. -/
def reuse (old : Image) (f : Field) :=
  decide (f.file + f.width ≤ old.size ∧ Holds old.bytes f)

def repair (old : Image) (size : Nat) (fs : List Field) :=
  publish old.bytes (reuse old) size fs

theorem publish_correct {b : File} {keep : Field → Bool}
    (safe : ∀ g ∈ fields, keep g = true → Holds b g)
    (ok : publish b keep size fields = some image) :
    Valid image ∧ image.fields = fields ∧ image.size = size := by
  unfold publish at ok
  split at ok
  · rename_i admit
    injection ok with eq
    subst image
    exact ⟨⟨admit, selective keep b admit.2 safe⟩, rfl, rfl⟩
  · contradiction

theorem repair_correct (ok : repair old size fields = some image) :
    Valid image ∧ image.fields = fields ∧ image.size = size :=
  publish_correct (fun _ _ keep => (of_decide_eq_true keep).2) ok

theorem fresh_correct (ok : fresh size fields = some image) :
    Valid image ∧ image.fields = fields ∧ image.size = size :=
  publish_correct (fun _ _ keep => by contradiction) ok

theorem repair_iff_fresh (old : Image) (size : Nat) (fs : List Field) :
    (repair old size fs).isSome = (fresh size fs).isSome := by
  unfold repair fresh publish
  split <;> rfl

theorem repair_iff (old : Image) (size : Nat) (fs : List Field) :
    (repair old size fs).isSome ↔ Allowed size fs := by
  unfold repair publish
  split <;> simp_all
end LinkLayout
