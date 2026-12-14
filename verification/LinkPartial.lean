import LinkTransaction
import LinkPartialMir

/-! Short writes on the loaded Linux cache. All byte functions use absolute
file positions. Each positive write copies its reported prefix into the
same open file. Reads observe that file without another writer. -/
namespace LinkPartial
open LinkTransaction

abbrev Bytes := Nat → UInt8

def copy (old src : Bytes) (atByte n : Nat) : Bytes :=
  fun i => if atByte ≤ i ∧ i < atByte + n then src i else old i

def Agree (a b : Bytes) (atByte n : Nat) :=
  ∀ i, atByte ≤ i → i < atByte + n → a i = b i

theorem append (old src : Bytes) (p n m : Nat) :
    copy (copy old src p n) src (p+n) m = copy old src p (n+m) := by
  funext i
  unfold copy
  repeat' (first | rfl | omega | split)

/-- A finite write_all_at history. Interruptions retry the same slice.
A zero return or a terminal error stops immediately. A single write_field
can instead stop after its first positive short result. -/
inductive Writes (src : Bytes) : Nat → Nat → Bytes → Nat → Bool → Bytes → Prop
  | done {p old} : Writes src p 0 old 0 true old
  | fail {p len old} (more : 0 < len) : Writes src p len old 0 false old
  | interrupted {p len old n ok new} (more : 0 < len)
      (tail : Writes src p len old n ok new) : Writes src p len old n ok new
  | wrote {p len old step n ok new} (pos : 0 < step) (bound : step ≤ len)
      (tail : Writes src (p+step) (len-step) (copy old src p step) n ok new) :
      Writes src p len old (step+n) ok new

theorem exact_prefix {src p len old n ok new}
    (run : Writes src p len old n ok new) :
    n ≤ len ∧ (ok = true ↔ n = len) ∧ new = copy old src p n := by
  induction run with
  | done =>
    refine ⟨Nat.le_refl _,by simp,?_⟩
    funext i
    simp [copy] <;> split <;> first | rfl | omega
  | fail more =>
    refine ⟨Nat.zero_le _,by simp [Nat.ne_of_gt more,Ne.symm (Nat.ne_of_gt more)],?_⟩
    funext i
    simp [copy] <;> split <;> first | rfl | omega
  | interrupted _ _ ih => exact ih
  | wrote pos bound tail ih =>
    rw [ih.2.2,append,ih.2.1]
    exact ⟨by omega,by omega,rfl⟩

/-- A short successful syscall followed by failure is precisely the
observable prefix left by a failed one-shot field write. -/
theorem single (old src : Bytes) (p len n : Nat) (bound : n ≤ len) :
    Writes src p len old n (decide (n = len)) (copy old src p n) := by
  have empty : copy old src p 0 = old := by funext i; simp [copy]; intros; omega
  by_cases z : n = 0
  · subst n
    rw [empty]
    cases len with
    | zero => exact .done
    | succ => exact .fail (by omega)
  · rw [← Nat.add_zero n] at *
    apply Writes.wrote (Nat.pos_of_ne_zero z) bound
    by_cases full : n = len
    · simp [full]
      exact .done
    · simp [full]
      exact .fail (by omega)

/-- An in-place retry of the *same* patch starts over at its beginning.
No matter how many bytes the first attempt wrote, its effects are
subsumed by the successful retry. -/
theorem retry {src p len old n ok interim k final}
    (first : Writes src p len old n ok interim)
    (again : Writes src p len interim k true final) :
    final = copy old src p len := by
  obtain ⟨bound,_,rfl⟩ := exact_prefix first
  obtain ⟨_,complete,rfl⟩ := exact_prefix again
  rw [complete.mp rfl]
  funext i
  unfold copy
  repeat' (first | rfl | omega | split)

/-- The cache's identity agrees with the live stat exactly when changed
bytes outside the landed prefix already match. The digest and spare-file
exemption are separate checks. -/
theorem remaining (old src : Bytes) (p n start width : Nat) :
    Agree (copy old src p n) src start width ↔
      ∀ i, start ≤ i → i < start + width → (i < p ∨ p+n ≤ i) → old i = src i := by
  constructor
  · intro h i lo hi outside
    simpa [copy, show ¬(p ≤ i ∧ i < p+n) by omega] using h i lo hi
  · intro h i lo hi
    unfold copy
    split
    · rfl
    · exact h i lo hi (by omega)

def zeros : Bytes := fun _ => 0

/-- The two write lengths are independent, including after a failure of
the rename write. Offsets and zero values come from the MIR table. -/
def withdraw (old : Bytes) (rename strict : Nat) : Bytes :=
  LinkTransaction.Mir.keys.foldl (fun b (p, _) => copy b zeros p (if p = 112 then rename else strict)) old

theorem words (old : Bytes) (rename strict : Nat) :
    withdraw old rename strict = copy (copy old zeros 112 rename) zeros 32 strict := by
  unfold withdraw
  rw [abandonment.2.2]
  rfl

theorem withdrawal_exact {old after tmp : Bytes} {rename strict : Nat} {r s : Bool}
    (first : Writes zeros 112 8 old rename r tmp)
    (second : Writes zeros 32 8 tmp strict s after) :
    after = withdraw old rename strict ∧
    ((r && s) = true ↔ rename = 8 ∧ strict = 8) ∧
    ∀ i, after i = if (112 ≤ i ∧ i < 112+rename) ∨ (32 ≤ i ∧ i < 32+strict) then 0 else old i := by
  obtain ⟨_,rok,rfl⟩ := exact_prefix first
  obtain ⟨_,sok,rfl⟩ := exact_prefix second
  refine ⟨(words _ _ _).symm,by rw [Bool.and_eq_true,rok,sok],fun i => ?_⟩
  unfold copy zeros
  repeat' (first | rfl | omega | split)

theorem keys_and_identity (old : Bytes) (rename strict : Nat) (r : rename ≤ 8) (s : strict ≤ 8) :
    let after := withdraw old rename strict
    (Agree after old 120 80) ∧
    (Agree after zeros 112 8 ↔ Agree old zeros (112+rename) (8-rename)) ∧
    (Agree after zeros 32 8 ↔ Agree old zeros (32+strict) (8-strict)) := by
  intro after
  dsimp only [after]
  rw [words]
  refine ⟨?_,?_,?_⟩
  · intro i lo hi
    unfold copy
    repeat' (first | rfl | omega | split)
  · constructor
    · intro h i lo hi
      have eq := h i (by omega) (by omega)
      simpa [copy,show ¬(32 ≤ i ∧ i < 32+strict) by omega,
        show ¬(112 ≤ i ∧ i < 112+rename) by omega] using eq
    · intro h i lo hi
      unfold copy
      repeat' (first | rfl | omega | split | exact h i (by omega) (by omega))
  · constructor
    · intro h i lo hi
      have eq := h i (by omega) (by omega)
      simpa [copy,show ¬(32 ≤ i ∧ i < 32+strict) by omega,
        show ¬(112 ≤ i ∧ i < 112+rename) by omega] using eq
    · intro h i lo hi
      unfold copy
      repeat' (first | rfl | omega | split | exact h i (by omega) (by omega))

/-- Interpret the normal MIR return or backedge selected at each step.
A syscall reports the number of bytes written. Only a progress path
may consume bytes, the other paths report none. -/
def replay (src : Bytes) : List (List Mir.Event × Nat) → Nat → Nat → Bytes →
    Option (Nat × Bool × Bytes)
  | [], _, _, _ => none
  | (w,k)::tail, p, len, old => do
    guard (w ∈ Mir.paths)
    guard (w.contains .empty == (len == 0))
    guard (w.contains .progress == (k > 0) && k ≤ len)
    let next := copy old src p k
    if w.contains .again then
      let (n, ok, bytes) ← replay src tail
        (if w.contains .advance then p+k else p)
        (if w.contains .slice then len-k else len) next
      return (k+n,ok,bytes)
    else
      guard tail.isEmpty
      return (k,w.contains .done,next)

private theorem empty_copy (old src : Bytes) (p : Nat) : copy old src p 0 = old := by
  funext i
  simp [copy]
  intros
  omega

private theorem reduce_bind {α β : Type} (f : α → Option β) (a : α) : (some a).bind f = f a := rfl

theorem replay_sound {src steps p len old n ok new}
    (h : replay src steps p len old = some (n,ok,new)) :
    Writes src p len old n ok new := by
  induction steps generalizing p len old n ok new with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨w,k⟩ := pair
    have path : w ∈ Mir.paths := by
      apply Classical.byContradiction; intro no
      simp [replay,guard,no,failure] at h
    simp [Mir.paths] at path
    rcases path with rfl | rfl | rfl | rfl | rfl <;>
      simp [replay,guard,Mir.paths,failure] at h
    all_goals
      split at h <;> first | contradiction | simp only [reduce_bind] at h
      split at h <;> first | contradiction | simp only [reduce_bind] at h
    · split at h <;> first | contradiction | simp only [reduce_bind] at h
      rename_i _ hz _
      rw [hz.1,empty_copy] at h
      cases h
      subst len
      exact .done
    · split at h <;> first | contradiction | simp only [reduce_bind] at h
      rename_i more hz _
      rw [hz.1,empty_copy] at h
      cases h
      exact .fail (by omega)
    · rename_i more hz
      rw [hz.1,empty_copy] at h
      cases sub : replay src tail p len old with
      | none => rw [sub] at h; contradiction
      | some x =>
        obtain ⟨m,b,f⟩ := x
        simp [sub] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact .interrupted (by omega) (ih sub)
    · split at h <;> first | contradiction | simp only [reduce_bind] at h
      rename_i more hz _
      rw [hz.1,empty_copy] at h
      cases h
      exact .fail (by omega)
    · rename_i _ good
      cases sub : replay src tail (p+k) (len-k) (copy old src p k) with
      | none => rw [sub] at h; contradiction
      | some x =>
        obtain ⟨m,b,f⟩ := x
        simp [sub] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact .wrote good.1 good.2 (ih sub)


def same (a b : Bytes) (p n : Nat) :=
  (List.range n).all fun i => a (p+i) == b (p+i)

theorem same_iff (a b : Bytes) (p n : Nat) : same a b p n = true ↔ Agree a b p n := by
  simp only [same, List.all_eq_true, List.mem_range, beq_iff_eq, Agree]
  constructor
  · intro h i lo hi
    have e := h (i-p) (by omega)
    rwa [show p+(i-p)=i by omega] at e
  · exact fun h i hi => h (p+i) (by omega) (by omega)

/-- is_loaded_output for an ordinary reopen without the spare exception.
Equality of a little-endian word is equality of its eight bytes. -/
def ordinary (cache stat : Bytes) :=
  Mir.ordinary (same cache stat 144 16) (same cache stat 136 8) (same cache stat 120 16)

theorem ordinary_iff (cache stat : Bytes) :
    ordinary cache stat = true ↔ Agree cache stat 120 40 := by
  have test : ∀ a b c, Mir.ordinary a b c = true ↔ a = true ∧ b = true ∧ c = true := by decide
  rw [ordinary,test,same_iff,same_iff,same_iff]
  constructor
  · rintro ⟨file,time,size⟩ i lo hi
    by_cases f : i ≥ 144
    · exact file i f (by omega)
    by_cases t : i ≥ 136
    · exact time i t (by omega)
    · exact size i lo (by omega)
  · intro h
    refine ⟨?_,?_,?_⟩ <;> intro i lo hi <;> exact h i (by omega) (by omega)

/-- Even an incomplete marker may match. The omitted bytes of the stat
must have already been correct. This does not decide digest validity. -/
theorem marker {old src stat : Bytes} {p len n ok after}
    (run : Writes src p len old n ok after)
    (requested : ∀ i, p ≤ i → i < p+n → i < 160 → src i = stat i) :
    ordinary after stat = true ↔
      ∀ i, 120 ≤ i → i < 160 → (i < p ∨ p+n ≤ i) → old i = stat i := by
  obtain ⟨_,_,rfl⟩ := exact_prefix run
  have eq : Agree (copy old src p n) stat 120 40 ↔ Agree (copy old stat p n) stat 120 40 := by
    unfold Agree
    refine forall_congr' fun i => imp_congr_right fun lo => imp_congr_right fun hi => ?_
    unfold copy
    split
    · rw [requested i (by omega) (by omega) (by omega)]
    · rfl
  rw [ordinary_iff,eq,remaining]

/-- A disown patch begins with u64::MAX. Once the entire size has
landed, no output with a signed Linux file length passes the stat test.
The call itself can still report failure on a later byte. -/
theorem size_miss {old src stat after : Bytes} {n ok}
    (run : Writes src 120 80 old n ok after) (landed : 8 ≤ n)
    (disowned : src 127 = 255) (valid : stat 127 ≠ 255) :
    ordinary after stat = false := by
  obtain ⟨_,_,rfl⟩ := exact_prefix run
  cases h : ordinary (copy old src 120 n) stat with
  | false => rfl
  | true =>
    have eq := (ordinary_iff _ _).mp h 127 (by decide) (by decide)
    rw [copy, if_pos (by omega),disowned] at eq
    exact False.elim (valid eq.symm)

/-- The eager two-write operation has this boundary outcome when a
file-size limit prevents even the first byte of the rename write, but
still permits all eight bytes of strict-key withdrawal. -/
theorem rename_only (old : Bytes) (present : ¬Agree old zeros 112 8) :
    Agree (withdraw old 0 8) zeros 32 8 ∧ ¬Agree (withdraw old 0 8) zeros 112 8 := by
  obtain ⟨_,rename,strict⟩ := keys_and_identity old 0 8 (by decide) (by decide)
  refine ⟨strict.mpr ?_,fun erased => present (rename.mp erased)⟩
  intro i lo hi
  omega

end LinkPartial
