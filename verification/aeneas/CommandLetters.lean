import CommandSpelled
import LinkReferenceEquivalence
import CommandGrows
open LinkReference.Command CommandWords CommandTables CommandOptions CommandLine CommandRead CommandSettings CommandSpelled
open LinkReference.Equivalence (unshared plugins)
namespace CommandComplete

/-! ## The text of a word -/

theorem whole_cut {w n : String} (h : cut w = (n,none)) : w = n := by
  have whole := List.takeWhile_append_dropWhile (p := (· != '=')) (l := w.toList)
  unfold cut at h
  cases rest : w.toList.dropWhile (· != '=') with
  | nil =>
    rw [rest] at h whole
    simp only [Prod.mk.injEq,and_true] at h
    rw [← h]
    exact String.toList_inj.mp (by simpa using whole.symm)
  | cons _ _ => rw [rest] at h; cases h

theorem cut_dash (r : String) : (cut ("-" ++ r)).1 = "-" ++ (cut r).1 := by
  have front : ∀ w, (cut w).1 = String.ofList (w.toList.takeWhile (· != '=')) := fun w => by
    unfold cut
    dsimp only
    split <;> rfl
  rw [front,front]
  apply String.toList_inj.mp
  simp [String.toList_append,show "-".toList = ['-'] from rfl]

theorem front_text {p arg : String} (h : arg.startsWith p = true) : ∃ r, arg = p ++ r ∧ (arg.drop p.length).toString = r := by
  rw [String.startsWith_string_iff] at h
  obtain ⟨r,e⟩ := h
  have whole : arg = p ++ String.ofList r := String.toList_inj.mp (by rw [String.toList_append,String.toList_ofList,e])
  exact ⟨_,whole,String.toList_inj.mp (by rw [whole]; simp [String.toList_append,← String.length_toList])⟩

theorem dashed_text {arg : String} (h : arg.startsWith "-" = true) : arg = "-" ++ (arg.drop 1).toString := by
  obtain ⟨r,e,d⟩ := front_text h
  rw [show (arg.drop 1).toString = r from d]
  exact e

theorem twice_text {arg : String} (h : arg.startsWith "--" = true) : arg = "--" ++ (arg.drop 2).toString := by
  obtain ⟨r,e,d⟩ := front_text h
  rw [show (arg.drop 2).toString = r from d]
  exact e

/-- GNU ld reads the first letter of the name after one dash as an option. -/
def split (n : String) : Bool := misread.contains n || attaches n

/-- A word with a long name of the tables has two dashes, or one that attaches nothing. -/
theorem long_text {arg raw n : String} {v} (h : longName arg = some raw) (parts : cut raw = (n,v)) (known : n.toList.head? ≠ some '-') :
    arg = "--" ++ raw ∨ split n = false ∧ arg = "-" ++ raw := by
  unfold longName at h
  split at h
  · rename_i two
    rw [← Option.some.inj h]
    exact .inl (twice_text two)
  split at h
  · cases h
  rename_i dash
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,not_or,Bool.not_eq_false] at dash
  dsimp only at h
  have text := dashed_text dash.1
  split at h
  · rw [← Option.some.inj h] at parts
    have := cut_dash (arg.drop 1).toString
    rw [← text,parts] at this
    dsimp only at this
    subst this
    exact (known (by rw [String.toList_append]; rfl)).elim
  split at h
  · cases h
  rename_i a b
  split at h
  · rw [Option.some.inj h] at a b text
    rw [parts] at a b
    exact .inr ⟨by simp only [split,Bool.or_eq_false_iff]; exact ⟨by simpa using a,by simpa using b⟩,text⟩
  · cases h

/-! ## A letter with its value -/

/-- For one-byte characters, taking the first k characters also takes
exactly the first k bytes. -/
private theorem take_bytes (cs : List Char) (ascii : ∀ c ∈ cs, c.utf8Size = 1) (k : Nat) :
    (String.ofList (cs.take k)).toByteArray.data.toList =
      (String.ofList cs).toByteArray.data.toList.take k := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have one : (String.singleton c).toByteArray.data.toList.length = 1 := by
        rw [Array.length_toList,ByteArray.size_data,String.size_toByteArray,String.utf8ByteSize_singleton]
        exact ascii c (by simp)
      have step := List.take_length_add_append (l₁ := (String.singleton c).toByteArray.data.toList)
        (l₂ := (String.ofList cs).toByteArray.data.toList) k
      rw [one,Nat.add_comm] at step
      rw [List.take_succ_cons,String.ofList_cons,String.ofList_cons,String.toByteArray_append,
        String.toByteArray_append,ByteArray.toList_data_append,ByteArray.toList_data_append,step,
        ih (fun a h => ascii a (List.mem_cons_of_mem _ h))]

theorem ascii_prefix : ∀ c ∈ completions, ∀ k ≤ c.toByteArray.data.toList.length,
    (String.ofList (c.toList.take k)).toByteArray.data.toList = c.toByteArray.data.toList.take k := by
  have check : completions.all (fun w => w.toList.all (fun c => c.utf8Size == 1)) = true := by
    decide +kernel
  intro w m k _
  have ascii := List.all_eq_true.mp (List.all_eq_true.mp check w m)
  simpa only [String.ofList_toList] using take_bytes w.toList (fun c h => beq_iff_eq.mp (ascii c h)) k

theorem starts_text {p c : String} (m : c ∈ completions) (h : starts p c = true) : c.startsWith p = true := by
  unfold starts at h
  obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp h
  have le : p.toByteArray.data.toList.length ≤ c.toByteArray.data.toList.length := by rw [← e]; simp
  have same := ascii_prefix c m _ le
  rw [← e,List.take_left] at same
  have : String.ofList (c.toList.take p.toByteArray.data.toList.length) = p :=
    String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp same))
  rw [String.startsWith_string_iff,← this,String.toList_ofList]
  exact List.take_prefix _ _

/-- The reference refuses this word, or finds a long option in it. -/
def sees (w : String) : Bool := (longName w).isSome || abbreviates w

theorem letters_seen : ∀ w ∈ letterWords, w.length ≤ 2 ∨ sees w = true := by decide +kernel
theorem foreign_seen : ∀ w ∈ foreign, let n := (w.drop 1).toString
    misread.contains n = true ∨ attaches n = false ∧ ((nullary n).isSome || (valued n).isSome) = true ∨
      (n.toList.head?).any ("euhmTfbo".toList.contains ·) = true ∧ abbreviated.any (·.startsWith n) = true := by decide +kernel
theorem completions_seen : ∀ w ∈ completions, w = "-" ++ (w.drop 1).toString ∧ abbreviated.contains (w.drop 1).toString = true ∧
    ((w.drop 1).toString.toList.head?).any ("euhmTfbo".toList.contains ·) = true := by decide +kernel

theorem foreign_dash : ∀ w ∈ foreign, w = "-" ++ (w.drop 1).toString := by
  have check : foreign.all (·.startsWith "-") = true := by decide +kernel
  exact fun w mem => dashed_text (List.all_eq_true.mp check w mem)

theorem library_seen : ∀ w ∈ ["-library","-library-path","-large-address-aware"], w = "-" ++ (w.drop 1).toString ∧ misread.contains (w.drop 1).toString = true := by
  decide +kernel

/-- `longName` finds a name after one dash. -/
theorem sees_long {r : String} (first : r.toList.head? ≠ some '-') (size : 2 ≤ r.length)
    (h : misread.contains (cut r).1 = true ∨ attaches (cut r).1 = false ∧ ((nullary (cut r).1).isSome || (valued (cut r).1).isSome) = true) :
    (longName ("-" ++ r)).isSome = true := by
  have text : (("-" ++ r).drop 1).toString = r := String.toList_inj.mp (by simp)
  have two : ("-" ++ r).startsWith "--" = false := by
    rw [String.startsWith_string_eq_false_iff,String.toList_append]
    rintro ⟨t,e⟩
    cases l : r.toList with
    | nil => simp [l,show "-".toList = ['-'] from rfl,show "--".toList = ['-','-'] from rfl] at e
    | cons c cs =>
      simp only [l,show "-".toList = ['-'] from rfl,show "--".toList = ['-','-'] from rfl,List.cons_append,List.nil_append,List.cons.injEq,true_and] at e
      rw [l,← e.1] at first
      exact first rfl
  have one : ("-" ++ r).startsWith "-" = true := by simp
  have three : ¬ ("-" ++ r).length < 3 := by simp only [String.length_append,show "-".length = 1 from rfl]; omega
  unfold longName
  simp only [two,one,three,text,Bool.false_eq_true,↓reduceIte,Bool.not_true,decide_false,Bool.or_self]
  rcases h with h | ⟨h,k⟩
  · simp only [h,↓reduceIte,Option.isSome_some]
  · split
    · rfl
    · simp only [h,Bool.false_eq_true,↓reduceIte,Option.isSome_some]

/-- If the reference reads a letter with its value, so does Bald. -/
theorem clear {l : Char} {x : String} (some_ : x ≠ "") (dash : l ≠ '-') (equals_ : l ≠ '=') (h : sees ("-" ++ String.singleton l ++ x) = false) :
    clash ("-" ++ String.singleton l) x = false := by
  have text : "-" ++ String.singleton l ++ x = "-" ++ (String.singleton l ++ x) := by rw [String.append_assoc]
  have pos : 1 ≤ x.length := by
    rw [← String.length_toList]
    cases e : x.toList with
    | nil => exact (some_ (String.toList_inj.mp (by simpa using e))).elim
    | cons _ _ => simp
  generalize wd : "-" ++ String.singleton l ++ x = w at *
  generalize rest : String.singleton l ++ x = r at *
  subst text
  have size : 2 ≤ r.length := by rw [← rest,String.length_append,String.length_singleton]; omega
  have first : r.toList.head? = some l := by rw [← rest]; simp [String.toList_append]
  have long : ("-" ++ r).length > 2 := by rw [String.length_append,show "-".length = 1 from rfl]; omega
  have second : ("-" ++ r).toList[1]? = some l := by
    rw [String.toList_append,show "-".toList = ['-'] from rfl,List.cons_append,List.getElem?_cons_succ,List.nil_append,← List.head?_eq_getElem?]
    exact first
  have text : (("-" ++ r).drop 1).toString = r := String.toList_inj.mp (by simp)
  simp only [sees,Bool.or_eq_false_iff] at h
  have notlong : ¬ (misread.contains (cut r).1 = true ∨ attaches (cut r).1 = false ∧ ((nullary (cut r).1).isSome || (valued (cut r).1).isSome) = true) :=
    fun k => by
      have := sees_long (by rw [first]; simpa using dash) size k
      rw [h.1] at this; cases this
  have front : (cut ("-" ++ r)).1 = "-" ++ (cut r).1 := cut_dash r
  have injective {a b : String} (e : "-" ++ a = "-" ++ b) : a = b := by
    have := congrArg String.toList e
    simp only [String.toList_append,List.append_cancel_left_eq] at this
    exact String.toList_inj.mp this
  have head : (cut r).1.toList.head? = some l := by
    unfold cut
    dsimp only
    split <;> simp [String.toList_ofList,List.head?_takeWhile,first,equals_]
  have short (n : String) (e : (cut r).1 = n) (c : (n.toList.head?).any ("euhmTfbo".toList.contains ·) = true) (k : abbreviated.any (·.startsWith n) = true) : False := by
    rw [← e,head] at c
    have := h.2
    unfold abbreviates at this
    rw [second,text,e,k,Bool.and_true] at this
    rw [c] at this
    cases this
  rw [clash,wd]
  simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,List.any_eq_false]
  refine ⟨⟨?_,?_⟩,?_⟩
  · cases is : letterWords.contains ("-" ++ r) with
    | false => rfl
    | true =>
      rcases letters_seen _ (List.contains_iff_mem.mp is) with k | k
      · omega
      · rw [sees,h.1,h.2] at k; cases k
  · right
    cases is : ["-library","-library-path","-large-address-aware"].contains (cut ("-" ++ r)).1 with
    | false => rfl
    | true =>
      obtain ⟨e,k⟩ := library_seen _ (List.contains_iff_mem.mp is)
      rw [front] at e k
      exact (notlong (.inl (by rw [injective e]; exact k))).elim
  · right
    constructor
    · cases is : foreign.contains (cut ("-" ++ r)).1 with
      | false => rfl
      | true =>
        have m := List.contains_iff_mem.mp is
        have k := foreign_seen _ m
        have e := foreign_dash _ m
        dsimp only at k
        rw [front] at e k
        rw [← injective e] at k
        rcases k with k | k | ⟨c,k⟩
        · exact (notlong (.inl k)).elim
        · exact (notlong (.inr k)).elim
        · exact (short _ rfl c k).elim
    · intro c m start
      obtain ⟨e,k,kind⟩ := completions_seen c m
      have s := starts_text m start
      rw [front] at s
      have pre : (c.drop 1).toString.startsWith (cut r).1 = true := by
        rw [String.startsWith_string_iff] at s ⊢
        rw [e,String.toList_append,String.toList_append] at s
        exact (List.prefix_append_right_inj _).mp s
      have same : (c.drop 1).toString.toList.head? = some l := by
        rw [String.startsWith_string_iff] at pre
        obtain ⟨t,e⟩ := pre
        rw [← e]
        cases u : (cut r).1.toList with
        | nil => rw [u] at head; cases head
        | cons a rest_ =>
          rw [u] at head
          rw [List.cons_append,List.head?_cons]
          exact head
      rw [same] at kind
      have := h.2
      unfold abbreviates at this
      rw [second,text] at this
      simp only [kind,Bool.true_and,List.any_eq_false] at this
      exact this _ (List.contains_iff_mem.mp k) pre

#print axioms long_text
#print axioms clear
end CommandComplete
