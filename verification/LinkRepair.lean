import LinkRepairMir
import LinkHistory

/-!
Relate the specialized Rust field writer to the verified Lean repair
policy. Ordinary section bytes are copied separately and do not use
the relocation writer. The caller checks transport into native
registers. No narrowing or slice bounds are assumed.
-/
namespace LinkRepair
open LinkLayout Relr.Store LinkPlan

private theorem signed_mod (x : Int) : signed64 (x % modulus) = signed64 x := by
  simp only [signed64, Int.emod_emod]

private theorem unsigned (x : Int) :
    Mir.fitsUnsigned (x % modulus) = Form.unsigned.admit x := by
  rw [Mir.fitsUnsigned, signed_mod]
  simp only [Form.admit, signed64, modulus]
  apply decide_eq_decide.mpr
  split <;> omega

private theorem signed (x : Int) :
    Mir.fitsSigned (x % modulus) = Form.signed.admit x := by
  rw [Mir.fitsSigned, signed_mod]
  rfl

private theorem diff (x y : Int) :
    (x % modulus - y % modulus) % modulus = (x - y) % modulus := by
  exact (Int.sub_emod x y modulus).symm

private theorem trunc8 (x : Int) : (x % modulus) % 256 = x % 256 := by
  unfold modulus
  omega

private theorem trunc16 (x : Int) : (x % modulus) % 65536 = x % 65536 := by
  unfold modulus
  omega

private theorem trunc (x : Int) : (x % modulus) % 4294967296 = x % 4294967296 := by
  unfold modulus
  omega

/-- For every section and arbitrary operand values the two computations
agree on both failure (including a short slice) and exact write bytes.
The section may be relocated independently in the file and in memory. -/
theorem writer (k : Kind) (other : k ≠ .literal) (loc len base offset symbol : Nat) (addend : Int) :
    let f : Field := ⟨k, loc + offset, base + offset, symbol, addend⟩
    Mir.run k loc len base offset symbol addend =
      if k.form.admit f.expression && decide (offset + f.width ≤ len) then some f.write else none := by
  intro f
  dsimp [f]
  cases k <;> try contradiction
  all_goals
    simp only [Mir.run, Field.expression, Field.write, Field.base, Field.width, Kind.form,
      Form.bits, Form.width, Int.natCast_add, Int.sub_zero, diff, signed, unsigned]
  all_goals simp only [show (256 : Int)^4 = 4294967296 by decide,
    show (256 : Int)^8 = modulus by decide, show (256 : Int)^2 = 65536 by decide,
    show (256 : Int)^1 = 256 by decide, trunc, trunc8, trunc16, Int.emod_emod, Form.admit, signed_mod]
  all_goals rfl

/-- Use the suffix of the file starting at the field as the writable
slice. The section-relative version is given by writer. The literals and
native operand guards belong to the caller, outside the writer. -/
def encode (size : Nat) (f : Field) : Option Write :=
  if f.kind = .literal then
    if f.fits size then some f.write else none
  else if f.place < 2^64 ∧ f.target < 2^64 ∧ -(2^63) ≤ f.addend ∧ f.addend < 2^63 then
    Mir.run f.kind f.file (size - f.file) f.place 0 f.target f.addend
  else none

theorem encode_eq (size : Nat) (f : Field) :
    encode size f = if f.fits size then some f.write else none := by
  unfold encode
  split
  · rfl
  · rename_i other
    have positive : 0 < f.width := by
      unfold Field.width
      cases f.kind.form <;> decide
    rw [writer _ other]
    simp only [Nat.add_zero, Nat.zero_add, Field.fits, Bool.and_eq_true,
      decide_eq_true_eq, other, false_implies, and_true]
    change (if _ then (if f.kind.form.admit f.expression ∧ f.width ≤ size - f.file then
      some f.write else none) else none) = _
    have bound : f.width ≤ size - f.file ↔ f.file + f.width ≤ size := by omega
    simp only [bound]
    split
    · rename_i valid
      simp only [valid, and_true, true_and, and_comm]
    · rename_i invalid
      simp only [invalid, and_false, false_and, ite_false]

def repairs (old : Image) (size : Nat) (fs : List Field) : Option Image :=
  if (∀ f ∈ fs, (encode size f).isSome = true) ∧ fs.Pairwise Field.apart then
    let ws := (fs.filter (fun f => !reuse old f)).filterMap (encode size)
    some ⟨size, fs, queue old.bytes ws⟩
  else none

private theorem exact_writes (size : Nat) (fs : List Field) (ok : ∀ f ∈ fs, f.fits size = true) :
    fs.filterMap (encode size) = fs.map Field.write := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.forall_mem_cons] at ok
    simp [encode_eq size f, ok.1, ih ok.2]

theorem repairs_eq (old : Image) (size : Nat) (fs : List Field) :
    repairs old size fs = repair old size fs := by
  have ok (f : Field) : (encode size f).isSome = f.fits size := by
    rw [encode_eq]
    cases f.fits size <;> rfl
  unfold repairs repair publish Allowed writes
  simp only [ok]
  split
  · rename_i h
    rw [exact_writes _ _ (fun f hf => h.1 f (List.mem_filter.mp hf).1)]
  · rfl

/-- Substitute the checked writer in the cached incremental branch.
This keeps the existing placement, candidate validation and reuse policy. -/
def patchMir (st : State) (j : Revision) : Option Output := do
  let c := j.external ++ st.cache
  let fs := plan j.source j.proposed (cached j.source.input c)
  guard (covered j.source j.proposed)
  let image ← repairs st.out.image j.size fs
  return ⟨j.proposed,image⟩

theorem patch_eq (st : State) (j : Revision) :
    patchMir st j = patch st j := by
  simp only [patchMir, patch, repairs_eq]

end LinkRepair
