import LinkLayout

/-!
A byte criterion for sound adoption. Comparing the current binding and
placement with the cached operand is sufficient, but can retain fewer
fields than comparing their encodings (e.g. a translated call and target).
-/
namespace LinkLayout

open Relr.Store

variable {old i : Image} {fs : List Field} {f g : Field} {keep : Field → Bool}

private theorem separate (apart : fs.Pairwise Field.apart)
    (a : f ∈ fs) (b : g ∈ fs) (ne : f ≠ g) : f.apart g := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.pairwise_cons] at apart
    rw [List.mem_cons] at a b
    rcases a with rfl|a <;> rcases b with rfl|b
    · contradiction
    · exact apart.1 _ b
    · exact (apart.1 _ a).symm
    · exact ih apart.2 a b

theorem retained (b : File) (apart : fs.Pairwise Field.apart)
    (mem : f ∈ fs) (skip : keep f) :
    read (queue b (writes keep fs)) f.file f.width = read b f.file f.width := by
  apply read_frame
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  obtain ⟨here, picked⟩ := List.mem_filter.mp hx
  have ne : x ≠ f := by
    rintro rfl
    simp [skip] at picked
  rw [Field.length]
  exact separate apart here mem ne

/-- A missing dependent cannot be masked by another field. This also
handles users whose *own* file location or virtual address changed. -/
theorem closure_iff (b : File) (apart : fs.Pairwise Field.apart) :
    (∀ g ∈ fs, Holds (queue b (writes keep fs)) g) ↔
    ∀ g ∈ fs, keep g = true → Holds b g := by
  refine ⟨?_, selective keep b apart⟩
  intro valid g mem skip
  unfold Holds
  rw [← retained b apart mem skip]
  exact valid g mem

/-- With the same initial padding and new placement, all admissible
adoption strategies produce *identical files*, including the holes. -/
theorem full_bytes (b : File) (apart : fs.Pairwise Field.apart)
    (safe : ∀ g ∈ fs, keep g = true → Holds b g) :
    queue b (writes keep fs) = queue b (fs.map Field.write) := by
  induction fs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at apart
    rw [List.forall_mem_cons] at safe
    rw [List.map_cons, queue_cons]
    by_cases skip : keep x = true
    · have eq : writes keep (x :: xs) = writes keep xs := by simp [writes, skip]
      rw [eq, (no_effect b x).mpr (safe.1 skip)]
      exact ih _ apart.2 safe.2
    · have eq : writes keep (x :: xs) = x.write :: writes keep xs := by simp [writes, skip]
      rw [eq, queue_cons]
      apply ih _ apart.2
      intro g mem omitted
      unfold Holds
      rw [read_disjoint b _ _ _ (by rw [Field.length]; exact apart.1 g mem)]
      exact safe.2 g mem omitted

/-- A trusted cache needs no output scan. Any field outside the adopted
closure must have the same resolved operands and placement as before. -/
theorem from_cache (valid : Valid old) (apart : fs.Pairwise Field.apart)
    (closure : ∀ g ∈ fs, g ∉ old.fields → keep g = false) :
    queue old.bytes (writes keep fs) = queue old.bytes (fs.map Field.write) := by
  apply full_bytes _ apart
  intro g mem skip
  apply valid.2
  apply Classical.byContradiction
  intro missed
  simp [closure g mem missed] at skip

theorem repair_bytes (size : Nat) (ok : repair old size fs = some i) :
    i.bytes = queue old.bytes (fs.map Field.write) := by
  unfold repair publish at ok
  split at ok
  · rename_i admit
    injection ok with eq
    subst i
    exact full_bytes _ admit.2 (fun _ _ keep => (of_decide_eq_true keep).2)
  · contradiction

private theorem fewer (p q : Field → Bool) (incl : ∀ g ∈ fs, p g = true → q g = true) :
    (fs.filter p).Sublist (fs.filter q) := by
  induction fs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.forall_mem_cons] at incl
    have tail := ih incl.2
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : p x = true
    · rw [ite_eq_left hp, ite_eq_left (incl.1 hp)]
      exact tail.cons_cons x
    · rw [ite_eq_right hp]
      split
      · exact tail.cons x
      · exact tail

/-- Minimality among whole-field policies that never assume anything
about the contents of newly allocated bytes. No lower bound on I/O
syscalls, alignment, or the cost of discovering the edits is implied. -/
theorem minimal (apart : fs.Pairwise Field.apart)
    (within : ∀ x ∈ fs, keep x = true → x.file + x.width ≤ old.size)
    (correct : ∀ x ∈ fs, Holds (queue old.bytes (writes keep fs)) x) :
    (writes (reuse old) fs).Sublist (writes keep fs) := by
  unfold writes
  apply List.Sublist.map
  apply fewer
  intro g mem needed
  cases skip : keep g with
  | false => rfl
  | true =>
    have ok : reuse old g = true :=
      decide_eq_true ⟨within g mem skip, (closure_iff _ apart).mp correct g mem skip⟩
    simp [ok] at needed

def cost : List Write → Nat
  | [] => 0
  | w :: ws => w.bytes.length + cost ws

private theorem count_bytes {xs ys : List Write} (sub : xs.Sublist ys) :
    cost xs ≤ cost ys := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [cost]; omega
  | cons_cons _ _ ih => simp only [cost]; omega

theorem minimal_cost (apart : fs.Pairwise Field.apart)
    (within : ∀ x ∈ fs, keep x = true → x.file + x.width ≤ old.size)
    (correct : ∀ x ∈ fs, Holds (queue old.bytes (writes keep fs)) x) :
    (writes (reuse old) fs).length ≤ (writes keep fs).length ∧
    cost (writes (reuse old) fs) ≤ cost (writes keep fs) := by
  have sub := minimal apart within correct
  exact ⟨sub.length_le, count_bytes sub⟩

/-- Transfer byte equality to arbitrary chunk sizes and all schedules
accepted by the generic store, including reorderings of disjoint writes. -/
theorem workers (size : Nat) (b : File) (admit : Allowed size fs)
    (safe : ∀ g ∈ fs, keep g = true → Holds b g)
    (stride : Nat) (schedule : List Write)
    (parallel : schedule.Perm (fast (writes keep fs) (byOffset (writes keep fs)) stride)) :
    store size b (schedule ++ serial (writes keep fs) (byOffset (writes keep fs))) =
      (queue b (fs.map Field.write), true) := by
  have fit : ∀ w ∈ writes keep fs, stop w ≤ size := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have oks := admit.1 _ (List.mem_filter.mp hx).1
    unfold stop
    rw [Field.length]
    exact (of_decide_eq_true ((Bool.and_eq_true _ _).mp oks).1).1
  rw [store_scheduled size b _ (byOffset (writes keep fs)) (List.mergeSort_perm _ _) (offsets_sorted _)
    stride _ parallel fit, commit_ok b fit, full_bytes b admit.2 safe]

private theorem bits_eq (k : Form) (x y : Int) (eq : x % modulus = y % modulus) :
    k.bits x = k.bits y := by
  have div : (256 ^ k.width : Int) ∣ modulus := by
    cases k <;> decide
  unfold Form.bits
  rw [← Int.emod_emod_of_dvd x div, ← Int.emod_emod_of_dvd y div, eq]

/-- Compare *operands* rather than scanning bytes. Any combination of
caller movement, symbol movement and changed addends is permitted. -/
theorem reuse_bits (valid : Valid old) (mem : f ∈ old.fields) (place : f.file = g.file)
    (form : f.kind.form = g.kind.form) {n : Nat} (fits : g.fits n) :
    reuse old g = true ↔ f.kind.form.bits f.expression = g.kind.form.bits g.expression := by
  have wide : f.width = g.width := congrArg Form.width form
  have bounds := (of_decide_eq_true ((Bool.and_eq_true _ _).mp (valid.1.1 f mem)).1).1
  rw [reuse, decide_eq_true_eq, ← place, ← wide, and_iff_right bounds]
  constructor
  · intro held
    have okg : Valid (Image.mk n [g] old.bytes) :=
      ⟨⟨by simpa using fits, by simp⟩, by simpa using held⟩
    have raw := raw_ok valid mem
    have raw' : Relr.value (read old.bytes g.file g.width) = g.kind.form.bits g.expression :=
      raw_ok (image := ⟨n,[g],old.bytes⟩) okg (List.mem_singleton_self _)
    rw [place, wide, raw'] at raw
    exact raw.symm
  · intro eq
    have held := valid.2 _ mem
    unfold Holds Field.write at held ⊢
    rw [place, wide, eq] at held
    exact held

/-- On a common interpretation equality lifts to ELF64. Absolute
byte and halfword fields may share bytes across the sign boundary. -/
theorem reuse_exact (valid : Valid old) (mem : f ∈ old.fields) (place : f.file = g.file)
    (form : f.kind.form = g.kind.form) (sign : f.negative = g.negative)
    {n : Nat} (fits : g.fits n) :
    reuse old g = true ↔ f.expression % modulus = g.expression % modulus := by
  rw [reuse_bits valid mem place form fits]
  constructor
  · intro raw
    have inv := f.kind.form.extend_bits _ ((Bool.and_eq_true _ _).mp (valid.1.1 f mem)).2
    unfold Field.negative at sign
    rw [sign,raw,form] at inv
    exact inv.symm.trans (g.kind.form.extend_bits _ ((Bool.and_eq_true _ _).mp fits).2)
  · intro eq
    rw [form]
    exact bits_eq _ _ _ eq

/-- In particular, a moved target of an otherwise unchanged use forces
the readoption of that use, even if the rest of the caller is unchanged. -/
theorem moved_target (valid : Valid old) (mem : f ∈ old.fields) (file : f.file = g.file)
    (kind : f.kind = g.kind) (place : f.place = g.place) (addend : f.addend = g.addend)
    (sign : f.negative = g.negative) (moved : f.target ≠ g.target) {n : Nat} (fits : g.fits n) :
    reuse old g = false := by
  have l := (of_decide_eq_true ((Bool.and_eq_true _ _).mp (valid.1.1 f mem)).1).2.2.1
  have r := (of_decide_eq_true ((Bool.and_eq_true _ _).mp fits).1).2.2.1
  have base : f.base = g.base := by simp [Field.base, place, kind]
  cases skip : reuse old g with
  | false => rfl
  | true =>
    have eq := (reuse_exact valid mem file (congrArg Kind.form kind) sign fits).mp skip
    simp only [Field.expression, addend, base, modulus] at eq
    omega


theorem literal_ok (v : Valid i) (mem : f ∈ i.fields) (k : f.kind = .literal) :
    (i.bytes f.file : Int) = f.addend := by
  have ok := (Bool.and_eq_true _ _).mp (v.1.1 f mem)
  have zero := (of_decide_eq_true ok.1).2.2.2.2.2 k
  have wr := raw_ok v mem
  simp [k, zero, Field.width, Kind.form, Form.width, Form.bits, Relr.Store.read,
    Field.expression, Field.base, Relr.value, List.range_succ] at wr
  have limits := ok.2
  simp [k, zero, Kind.form, Form.admit, Field.expression, Field.base] at limits
  rw [Int.emod_eq_of_lt limits.1 limits.2] at wr
  exact (congrArg Int.ofNat wr).trans (Int.toNat_of_nonneg limits.1)

/-- Read the actual opcode and displacement. The placement supplies the
file offset and virtual address of the first byte of the instruction. -/
def callAt (i : Image) (offset pc : Nat) : Option Int :=
  if i.bytes offset = 0xe8 then
    some (((pc : Int) + 5 + Form.signed.extend
      (Relr.value (read i.bytes (offset+1) 4))) % modulus)
  else none

theorem callAt_ok (v : Valid i) {offset pc target : Nat}
    (op : Field.mk .literal offset pc 0 0xe8 ∈ i.fields)
    {kind : Kind} (call : kind = .pc32 ∨ kind = .plt32)
    (mem : Field.mk kind (offset+1) (pc+1) target (-4) ∈ i.fields) :
    callAt i offset pc = some target := by
  have byte : (i.bytes offset : Int) = 0xe8 := literal_ok v op rfl
  rw [callAt, ite_eq_left (by omega)]
  have d := call_ok v mem call rfl
  simp only [destination, Int.natCast_add, Int.natCast_one] at d
  rw [← show (pc : Int) + 1 + 4 = (pc : Int) + 5 by omega]
  exact congrArg some d

/-- For fully represented payloads, the byte result is independent of
the original file even when padding differs elsewhere. -/
theorem complete_range (v : Valid i) (w : Valid old) (same : i.fields = old.fields)
    (start len : Nat) (covered : ∀ p, start ≤ p → p < start + len →
      ∃ g ∈ i.fields, g.file ≤ p ∧ p < g.file + g.width) :
    read i.bytes start len = read old.bytes start len := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  rw [read_at, read_at]
  rw [read_length] at h1
  obtain ⟨x, hx, lo, hi⟩ := covered (start+k) (by omega) (by omega)
  have a := (no_effect i.bytes x).mpr (v.2 x hx)
  have b := (no_effect old.bytes x).mpr (w.2 x (same ▸ hx))
  have inRange : x.write.offset ≤ start+k ∧ start+k < x.write.offset + x.write.bytes.length :=
    by rw [Field.length]; exact ⟨lo,hi⟩
  exact (congrFun a (start+k)).symm.trans ((changed _ _ _ inRange).trans
    ((changed old.bytes _ _ inRange).symm.trans (congrFun b (start+k))))

end LinkLayout
