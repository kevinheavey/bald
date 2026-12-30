import SystemLinkMeaning

/-! The condition `GOT words` of the claim about whole ELF links: no variable of the program shares a byte with a word of the GOT, so nothing changes the word later. It follows if each word
that code or the loader uses is `foreign`, for example because the GOT and the program's variables are in different sections of the file. -/
namespace SystemLink.Meaning.GotApart
open SystemLink

/-- An address with a size, and whether it belongs to a variable of the program. -/
abbrev Range := Nat × Nat × Bool

def advance (ends : Option (Nat × Nat)) (x : Range) : Option (Nat × Nat) := do
  let (a,n,mine) := x
  let (variables,words) ← ends
  guard ((if mine then words else variables) ≤ a)
  return if mine then (max variables (a+n),words) else (variables,max words (a+n))

/-- The first range ends before the second starts, or the other way round. -/
def Away (x y : Range) : Prop := x.1+x.2.1 ≤ y.1 ∨ y.1+y.2.1 ≤ x.1

/-- A walk by address finds no overlap if each word and each variable are away from each other. -/
theorem sweep : ∀ (xs : List Range) (v w : Nat), xs.Pairwise (fun x y => x.1 ≤ y.1) → (∀ x ∈ xs, 0 < x.2.1) → (∀ x ∈ xs, ∀ y ∈ xs, x.2.2 ≠ y.2.2 → Away x y) →
    (∀ x ∈ xs, (if x.2.2 then w else v) ≤ x.1) → (xs.foldl advance (some (v,w))).isSome = true
  | [], _, _, _, _, _, _ => rfl
  | (a,n,mine) :: xs, v, w, sorted, some_, away, past => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have here := past _ List.mem_cons_self
    have next : advance (some (v,w)) (a,n,mine) = some (if mine then (max v (a+n),w) else (v,max w (a+n))) := by
      simp only [advance,bind,Option.bind_some,guard,here,ite_true,pure]
    rw [List.foldl_cons,next]
    -- What follows starts at `a` or later, so a range of the other kind starts behind this one.
    have behind (x) (mem : x ∈ xs) (other : x.2.2 ≠ mine) : a+n ≤ x.1 := by
      have big := some_ _ (List.mem_cons_of_mem _ mem)
      have := first _ mem
      rcases away _ List.mem_cons_self _ (List.mem_cons_of_mem _ mem) (Ne.symm other) with h | h <;> dsimp only at h this ⊢ <;> omega
    cases mine with
    | true =>
      refine sweep xs _ _ rest (fun x m => some_ x (List.mem_cons_of_mem _ m)) (fun x m y m' => away x (List.mem_cons_of_mem _ m) y (List.mem_cons_of_mem _ m')) fun x m => ?_
      have old := past x (List.mem_cons_of_mem _ m)
      cases h : x.2.2 with
      | true => simpa [h] using old
      | false =>
        have := behind x m (by simp [h])
        simp only [h,Bool.false_eq_true,ite_false] at old ⊢
        omega
    | false =>
      refine sweep xs _ _ rest (fun x m => some_ x (List.mem_cons_of_mem _ m)) (fun x m y m' => away x (List.mem_cons_of_mem _ m) y (List.mem_cons_of_mem _ m')) fun x m => ?_
      have old := past x (List.mem_cons_of_mem _ m)
      cases h : x.2.2 with
      | false => simpa [h] using old
      | true =>
        have := behind x m (by simp [h])
        simp only [h,ite_true] at old ⊢
        omega

/-- The field at `r` still uses the word at `w`: its rule leads there, and no cheaper instruction replaced it. -/
def Uses (c : Case) (i base : Nat) (r : Reloc) (w : Nat) : Prop := let own := c.data i
  let file := c.program.atoms[i]!.file
  ∃ rule from_ d, X86.rule r.code = some rule ∧
  (if Case.threadCode r.code then (c.access base file own r none none).any (·.change == (r.offset,rule.width)) else c.field base file own r rule == some (r.offset,rule.width)) = true ∧
  (match rule.value with
    | .slotRelative .address | .slotRelative .threadOffset => some (base+r.offset)
    | .slotOffset _ => c.table
    | _ => none) = some from_ ∧
  c.displacement (base+r.offset) rule.width = some d ∧ w = (((from_ : Nat)+d-r.addend) % 2^64).toNat

/-- **The GOT shares no word with a variable** if each word that a field uses, and each that the loader fills for a call, is `foreign`. -/
theorem slots_apart {c : Case} (used : ∀ i base, (i,base) ∈ c.present → ∀ r ∈ (c.data i).relocs, ∀ w, Uses c i base r w → c.foreign w = true)
    (filled : ∀ e ∈ c.view.entries, c.slotted e = true → c.foreign e.site = true) : c.slots = true := by
  unfold Case.slots
  dsimp only
  generalize us : (c.present.flatMap _) = us_
  generalize fs : (c.view.entries.filterMap _) = fs_
  generalize os : (c.present.filterMap _) = os_
  have words : ∀ x ∈ us_ ++ fs_, x.2 = (8,false) ∧ c.foreign x.1 = true := by
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · subst us
      obtain ⟨⟨i,base⟩,here,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,row,hit⟩ := List.mem_filterMap.mp mem
      dsimp only at hit
      simp only [bind,Option.bind_eq_some_iff] at hit
      obtain ⟨rule,known,hit⟩ := hit
      have go {from_ : Nat} {x} {P : Prop} [Decidable P] (is : P → (if Case.threadCode r.code then
            (c.access base c.program.atoms[i]!.file (c.data i) r none none).any (·.change == (r.offset,rule.width)) else c.field base c.program.atoms[i]!.file (c.data i) r rule == some (r.offset,rule.width)) = true)
          (hit : ((guard P : Option Unit).bind fun _ => (c.displacement (base+r.offset) rule.width).bind fun d => pure (((from_+d-r.addend) % 2^64).toNat,8,false)) = some x)
          (start : (match rule.value with
            | .slotRelative .address | .slotRelative .threadOffset => some (base+r.offset)
            | .slotOffset _ => c.table
            | _ => none) = some from_) : x.2 = (8,false) ∧ c.foreign x.1 = true := by
        obtain ⟨_,kept,hit⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨d,read,eq⟩ := Option.bind_eq_some_iff.mp hit
        cases eq
        exact ⟨rfl,used i base here r (Array.mem_toList_iff.mp row) _ ⟨rule,from_,d,known,is (Decidable.byContradiction fun no => by simp [guard,no] at kept),start,read,rfl⟩⟩
      split at hit
      · rename_i v
        exact go id hit (by rw [v])
      · rename_i v
        exact go id hit (by rw [v])
      · rename_i v
        obtain ⟨from_,at_,hit⟩ := Option.bind_eq_some_iff.mp hit
        exact go id hit (by rw [v]; exact at_)
      · cases hit
    · subst fs
      obtain ⟨e,row,hit⟩ := List.mem_filterMap.mp mem
      split at hit
      · cases hit
        exact ⟨rfl,filled e row (by assumption)⟩
      · cases hit
  have variables : ∀ y ∈ os_, y.2.2 = true ∧ 0 < y.2.1 ∧ ∀ w, c.foreign w = true → w+8 ≤ y.1 ∨ y.1+y.2.1 ≤ w := by
    subst os
    intro y mem
    obtain ⟨⟨i,base⟩,here,hit⟩ := List.mem_filterMap.mp mem
    dsimp only at hit
    split at hit
    · rename_i own
      cases hit
      simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at own
      refine ⟨rfl,Nat.pos_of_ne_zero own.2,fun w apart => ?_⟩
      have := List.all_eq_true.mp apart _ here
      simp only [own.1.1,own.1.2,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,own.2,decide_eq_true_eq] at this
      simpa [or_assoc] using this
    · cases hit
  have member {x} : x ∈ (us_ ++ fs_ ++ os_).mergeSort (fun x y => decide (x.1 ≤ y.1)) ↔ x ∈ us_ ++ fs_ ∨ x ∈ os_ := by
    rw [(List.mergeSort_perm _ _).mem_iff,List.mem_append]
  refine sweep _ 0 0 ?_ ?_ ?_ (fun x _ => by split <;> exact Nat.zero_le _)
  · exact (List.pairwise_mergeSort (fun x y z h h' => by simp at *; omega) (fun x y => by simp; omega) _).imp fun h => by simpa using h
  · intro x mem
    rcases member.mp mem with m | m
    · rw [(words x m).1]; decide
    · exact (variables x m).2.1
  · intro x mem y mem' other
    rcases member.mp mem with m | m <;> rcases member.mp mem' with m' | m'
    · rw [(words x m).1,(words y m').1] at other; exact absurd rfl other
    · have := (variables y m').2.2 _ (words x m).2
      unfold Away; rw [(words x m).1]; exact this
    · have := (variables x m).2.2 _ (words y m').2
      unfold Away; rw [(words y m').1]; exact this.symm
    · rw [(variables x m).1,(variables y m').1] at other; exact absurd rfl other

/-- A word inside a range of addresses that holds no variable of the program, such as `.got` or `.got.plt`, is `foreign`. -/
theorem foreign_in {c : Case} {lo hi w : Nat} (inside : lo ≤ w ∧ w+8 ≤ hi)
    (clear : ∀ i base, (i,base) ∈ c.present → (c.data i).writes = true → (c.data i).size ≠ 0 → ((c.data i).zero && (c.data i).tls) = false → base+(c.data i).size ≤ lo ∨ hi ≤ base) :
    c.foreign w = true := by
  refine List.all_eq_true.mpr fun ⟨i,base⟩ here => ?_
  dsimp only
  by_cases h1 : (c.data i).writes = true
  · by_cases h2 : ((c.data i).zero && (c.data i).tls) = true
    · simp [h2]
    · by_cases h3 : (c.data i).size = 0
      · simp [h3]
      · have := clear i base here h1 h3 (by simpa using h2)
        simp only [Bool.or_eq_true,decide_eq_true_eq]
        omega
  · simp [h1]

#print axioms slots_apart
#print axioms foreign_in
end SystemLink.Meaning.GotApart
