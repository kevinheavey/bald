import ElfReplaceFirstCopy
import FirstCopy
import LoopRounds

/-! The two questions that Bald asks about the order of files, for `FirstCopy`: which of some files is the first one, and
whether any of them is before a certain one. The caller's answer about two files can be that nothing tells. The functions
then never guess: they answer with an error, or from other files that settle it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace FirstOf
set_option linter.unusedSimpArgs false -- the two translations add differently
open FirstCopy

variable {T File Copy : Type} {o : Order File Copy}

/-- What a caller may say of two files: nothing, or their order in the link. -/
def Truthful (o : Order File Copy) (a b : File) (told : Option Bool) : Prop := ∀ x, told = some x → x = decide (o.place a < o.place b)

theorem truthful {a b : File} {x : Bool} (h : Truthful o a b (some x)) : x = true ↔ o.place a < o.place b := by rw [h x rfl]; simp

private theorem after (i count : Std.Usize) (h : i.val < count.val) : ∃ n : Std.Usize,
    (i + 1#usize = ok n ∧ Std.Usize.wrapping_add i 1#usize = n) ∧ n.val = i.val + 1 := by
  have := UScalar.hmax count
  obtain ⟨n,eq,val⟩ : ∃ n : Std.Usize, i + 1#usize = ok n ∧ n.val = i.val + 1 := by
    have := UScalar.add_equiv i 1#usize
    split at this <;> simp_all
    omega
  refine ⟨n,⟨eq,UScalar.eq_of_val_eq ?_⟩,val⟩
  rw [val,Std.Usize.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (UScalar.hBounds count))

section
variable (fn : core.ops.function.Fn T (Std.Usize × Std.Usize) (Option Bool)) (before : T) (count : Std.Usize)
  (file : Nat → File) (told : Nat → Nat → Option Bool)

private theorem scan (call : ∀ i j : Std.Usize, i.val < count.val → j.val < count.val → fn.call before (i,j) = ok (told i.val j.val))
    (truth : ∀ i j, i < count.val → j < count.val → Truthful o (file i) (file j) (told i j)) :
    ∀ (n : Nat) (best next : Std.Usize), count.val - next.val = n → best.val < next.val →
      (∀ j, j < next.val → o.place (file best.val) ≤ o.place (file j)) →
      (∃ k : Std.Usize, bald_elf_replace_first_copy.first_loop fn count before best next = ok (.Ok k) ∧
        (k = best ∨ k.val < count.val) ∧ ∀ j, j < next.val ∨ j < count.val → o.place (file k.val) ≤ o.place (file j)) ∨
      bald_elf_replace_first_copy.first_loop fn count before best next = ok (.Err ()) ∧ ∃ i j, i < count.val ∧ j < count.val ∧ told i j = none := by
  intro n
  induction n with
  | zero =>
    intro best next left low least
    left
    refine ⟨best,LoopRounds.last ?_,Or.inl rfl,fun j h => least j (by omega)⟩
    simp [bald_elf_replace_first_copy.first_loop.body,show ¬next.val < count.val by omega]
  | succ n ih =>
    intro best next left low least
    have lt : next.val < count.val := by omega
    obtain ⟨more,step,val⟩ := after next count lt
    rcases answer : told next.val best.val with _ | x
    · right
      refine ⟨LoopRounds.last ?_,next.val,best.val,lt,by omega,answer⟩
      simp [bald_elf_replace_first_copy.first_loop.body,lt,call next best lt (by omega),answer]
    · have round : bald_elf_replace_first_copy.first_loop fn count before best next =
          bald_elf_replace_first_copy.first_loop fn count before (if x then next else best) more := by
        refine LoopRounds.more ?_
        cases x <;> simp [bald_elf_replace_first_copy.first_loop.body,lt,call next best lt (by omega),answer,step,lift]
      have order := truthful (answer ▸ truth next.val best.val lt (by omega))
      rw [round]
      have low' : (if x then next else best).val < more.val := by split <;> omega
      have least' : ∀ j, j < more.val → o.place (file (if x then next else best).val) ≤ o.place (file j) := by
        intro j h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (val ▸ h)) with h | rfl
        · have := least j h
          cases x
          · simpa using this
          · have := order.mp rfl
            simp only [ite_true]; omega
        · cases x
          · have : ¬_ := fun h => absurd (order.mpr h) (by simp)
            simp only [Bool.false_eq_true,ite_false]; omega
          · simp
      rcases ih _ more (by omega) low' least' with ⟨k,eq,inside,le⟩ | bad
      · refine Or.inl ⟨k,eq,?_,fun j h => le j (by omega)⟩
        rcases inside with rfl | h
        · cases x
          · exact Or.inl (by simp)
          · exact Or.inr (by simpa using lt)
        · exact Or.inr h
      · exact Or.inr bad

/-- **`first`** gives the first of the files, or fn that nothing tells the order of two of them. -/
theorem first_exact (call : ∀ i j : Std.Usize, i.val < count.val → j.val < count.val → fn.call before (i,j) = ok (told i.val j.val))
    (truth : ∀ i j, i < count.val → j < count.val → Truthful o (file i) (file j) (told i j)) :
    (∃ k, bald_elf_replace_first_copy.first fn count before = ok (.Ok k) ∧ (0 < count.val → k.val < count.val) ∧
      ∀ c : Copies File Copy, (∀ i, i < count.val → c (file i) ≠ none) → 0 < count.val →
        o.First c (fun f => ∃ i, i < count.val ∧ file i = f) (file k.val)) ∨
    bald_elf_replace_first_copy.first fn count before = ok (.Err ()) ∧ ∃ i j, i < count.val ∧ j < count.val ∧ told i j = none := by
  rcases scan fn before count file told call truth _ 0#usize 1#usize rfl (by simp)
    (fun j h => by have : j = 0 := by simpa using h
                   simp [this]) with ⟨k,eq,inside,le⟩ | bad
  · have inside : 0 < count.val → k.val < count.val := fun some => inside.elim (fun h => by simpa [h] using some) id
    exact Or.inl ⟨k,eq,inside,fun c has some =>
      ⟨⟨k.val,inside some,rfl⟩,has _ (inside some),fun g ⟨i,h,is⟩ _ => is ▸ le i (Or.inr h)⟩⟩
  · exact Or.inr bad
end

section
variable (fn : core.ops.function.Fn T Std.Usize (Option Bool)) (before : T) (count : Std.Usize)
  (file : Nat → File) (edited : File) (told : Nat → Option Bool)

private theorem look (call : ∀ i : Std.Usize, i.val < count.val → fn.call before i = ok (told i.val)) :
    ∀ (n : Nat) (sure : Bool) (next : Std.Usize), count.val - next.val = n →
      (sure = true ↔ ∀ i, i < next.val → i < count.val → told i ≠ none) → (∀ i, i < next.val → told i ≠ some true) →
      bald_elf_replace_first_copy.any_before_loop fn count before sure next =
        ok (open Classical in if ∃ i, i < count.val ∧ told i = some true then .Ok true
          else if ∀ i, i < count.val → told i ≠ none then .Ok false else .Err ()) := by
  intro n
  induction n with
  | zero =>
    intro sure next left known none_
    refine LoopRounds.last ?_
    have no : ¬∃ i, i < count.val ∧ told i = some true := fun ⟨i,h,is⟩ => none_ i (by omega) is
    have same : (sure = true) ↔ ∀ i, i < count.val → told i ≠ none :=
      known.trans ⟨fun h i lt => h i (by omega) lt,fun h i _ lt => h i lt⟩
    by_cases all : ∀ i, i < count.val → told i ≠ none
    · have := same.mpr all
      simp only [ite_eq_right no,ite_eq_left all]
      simp [bald_elf_replace_first_copy.any_before_loop.body,show ¬next.val < count.val by omega,this]
    · have : sure = false := by simpa using fun h => all (same.mp h)
      simp only [ite_eq_right no,ite_eq_right all]
      simp [bald_elf_replace_first_copy.any_before_loop.body,show ¬next.val < count.val by omega,this]
  | succ n ih =>
    intro sure next left known none_
    have lt : next.val < count.val := by omega
    obtain ⟨more,step,val⟩ := after next count lt
    rcases answer : told next.val with _ | x
    · rw [show bald_elf_replace_first_copy.any_before_loop fn count before sure next =
          bald_elf_replace_first_copy.any_before_loop fn count before false more from LoopRounds.more
            (by simp [bald_elf_replace_first_copy.any_before_loop.body,lt,call next lt,answer,step,lift])]
      refine ih false more (by omega) ⟨fun h => by simp at h,fun h => absurd answer (h _ (by omega) lt)⟩ fun i h => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (val ▸ h)) with h | rfl
      · exact none_ i h
      · simp [answer]
    · cases x
      · rw [show bald_elf_replace_first_copy.any_before_loop fn count before sure next =
            bald_elf_replace_first_copy.any_before_loop fn count before sure more from LoopRounds.more
              (by simp [bald_elf_replace_first_copy.any_before_loop.body,lt,call next lt,answer]; simp only [step,lift,bind_ok])]
        refine ih sure more (by omega) (known.trans ⟨fun h i less inside => ?_,fun h i less => h i (by omega)⟩) fun i h => ?_
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (val ▸ less)) with less | rfl
          · exact h i less inside
          · simp [answer]
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (val ▸ h)) with h | rfl
          · exact none_ i h
          · simp [answer]
      · refine LoopRounds.last ?_
        rw [ite_eq_left ⟨next.val,lt,answer⟩]
        simp [bald_elf_replace_first_copy.any_before_loop.body,lt,call next lt,answer]

/-- **`any_before`** fn yes only if one of the files is before the edited one, and no only if all are known to be behind
it. Otherwise it fn that nothing tells. -/
theorem any_exact (call : ∀ i : Std.Usize, i.val < count.val → fn.call before i = ok (told i.val))
    (truth : ∀ i, i < count.val → Truthful o (file i) edited (told i)) :
    (bald_elf_replace_first_copy.any_before fn count before = ok (.Ok true) ∧
      ∃ i, i < count.val ∧ o.place (file i) < o.place edited) ∨
    (bald_elf_replace_first_copy.any_before fn count before = ok (.Ok false) ∧
      ∀ i, i < count.val → o.place edited ≤ o.place (file i)) ∨
    bald_elf_replace_first_copy.any_before fn count before = ok (.Err ()) ∧ ∃ i, i < count.val ∧ told i = none := by
  have run : bald_elf_replace_first_copy.any_before fn count before = _ :=
    look fn before count told call _ true 0#usize rfl (by simp) (by simp)
  rw [run]
  by_cases yes : ∃ i, i < count.val ∧ told i = some true
  · obtain ⟨i,lt,is⟩ := yes
    exact Or.inl ⟨by rw [ite_eq_left ⟨i,lt,is⟩],i,lt,(truthful (is ▸ truth i lt)).mp rfl⟩
  by_cases all : ∀ i, i < count.val → told i ≠ none
  · refine Or.inr (Or.inl ⟨by rw [ite_eq_right yes,ite_eq_left all],fun i lt => ?_⟩)
    rcases is : told i with _ | x
    · exact absurd is (all i lt)
    · cases x
      · have := mt (truthful (is ▸ truth i lt)).mpr (by simp)
        omega
      · exact absurd ⟨i,lt,is⟩ yes
  · refine Or.inr (Or.inr ⟨by rw [ite_eq_right yes,ite_eq_right all],?_⟩)
    simpa using all
end

/-! The assumptions hold together: files 0 and 1 of three have the places 5 and 2, and nothing tells the place of file 2. A
callback need not answer for an index behind them. -/
namespace Example

def order : Order Nat Unit := ⟨fun f => if f = 0 then 5 else if f = 1 then 2 else f + 9,fun f g h => by
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega,fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
def told (i j : Nat) : Option Bool := if i < 2 ∧ j < 2 then some (order.place i < order.place j) else none
def asked : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Option Bool) :=
  let f := fun p : Std.Usize × Std.Usize => if p.1.val < 3 ∧ p.2.val < 3 then ok (told p.1.val p.2.val) else fail .arrayOutOfBounds
  ⟨⟨⟨fun _ p => f p⟩,fun _ p => do let x ← f p; ok (x,())⟩,fun _ p => f p⟩

example : (∃ k, bald_elf_replace_first_copy.first asked 2#usize () = ok (.Ok k) ∧ k.val < 2) ∧
    bald_elf_replace_first_copy.first asked 3#usize () ≠ fail .panic := by
  have call (count : Std.Usize) (few : count.val ≤ 3) (i j : Std.Usize) (a : i.val < count.val) (b : j.val < count.val) :
      asked.call () (i,j) = ok (told i.val j.val) := ite_eq_left (show i.val < 3 ∧ j.val < 3 by omega)
  have truth (i j : Nat) : Truthful order i j (told i j) := by
    intro x h; unfold told at h; split at h <;> cases h; rfl
  constructor
  · rcases first_exact asked () 2#usize id told (o := order) (Copy := Unit) (call _ (by simp)) (fun i j _ _ => truth i j) with
      ⟨k,run,inside,_⟩ | ⟨_,i,j,a,b,no⟩
    · exact ⟨k,run,inside (by simp)⟩
    · have : i < 2 ∧ j < 2 := ⟨a,b⟩
      simp [told,this] at no
  · rcases first_exact asked () 3#usize id told (o := order) (Copy := Unit) (call _ (by simp)) (fun i j _ _ => truth i j) with
      ⟨k,run,_⟩ | ⟨run,_⟩ <;> rw [run] <;> simp

end Example

#print axioms first_exact
#print axioms any_exact
end FirstOf
