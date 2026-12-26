import ScalarEdits

/-! **The words that `scalar_changes` names in a table of relocation records**: each is one of the new table, and each byte that changed is in one of them. A patch in place writes
these words into its cache ([PlanPieces](PlanPieces.lean)). -/
open Aeneas Aeneas.Std Result bald_elf_incr_route
namespace ScalarWords
open ScalarEdits
set_option linter.unusedSimpArgs false

abbrev Word := Nat × Std.U32

/-- The words from number `n` on that `mask` names, for a record whose first word is at `at_` (as `PlanRoutes.named`). -/
def named (at_ mask : Nat) : Nat → List Std.U32 → List Word
  | _, [] => []
  | n, w :: ws => (if mask.testBit n then [(at_ + 4 * n,w)] else []) ++ named at_ mask (n + 1) ws

/-- The words that the changes name (as `PlanRoutes.renamed`). -/
def renamed (table : Nat) (changes : List ScalarChange) : List Word := changes.flatMap fun c => named (table + 24 * c.ordinal.val + 8) c.mask.val 0 c.words.val

private theorem named_mem (at_ mask : Nat) : ∀ (ws : List Std.U32) (n : Nat) (w : Word),
    w ∈ named at_ mask n ws ↔ ∃ i, mask.testBit (n + i) = true ∧ ws[i]? = some w.2 ∧ w.1 = at_ + 4 * (n + i)
  | [], n, w => by simp [named]
  | v :: ws, n, w => by
    rw [named,List.mem_append,named_mem at_ mask ws (n+1) w]
    constructor
    · rintro (h | ⟨i,a,b,c⟩)
      · split at h
        · rename_i yes
          obtain rfl := List.mem_singleton.mp h
          exact ⟨0,yes,rfl,rfl⟩
        · cases h
      · exact ⟨i+1,by rw [show n + (i + 1) = n + 1 + i by omega]; exact a,by simpa using b,by rw [c]; omega⟩
    · rintro ⟨i,a,b,c⟩
      cases i with
      | zero =>
        left
        rw [Nat.add_zero] at a c
        rw [ite_eq_left a,List.mem_singleton]
        exact Prod.ext c (by simpa using b.symm)
      | succ i => exact .inr ⟨i,by rw [show n + 1 + i = n + (i + 1) by omega]; exact a,by simpa using b,by rw [c]; omega⟩

/-- The edits are those of the rows that differ, and in these only the last sixteen bytes do. -/
private theorem edits_rows : ∀ (rows : List (Record × Record)) (k : Nat) (es : List Edit), edits k rows = some es →
    (∀ e ∈ es, ∃ (j : Nat) (o n : Record), rows[j]? = some (o,n) ∧ e = edit (k + j) o n) ∧
      ∀ (j : Nat) (o n : Record), rows[j]? = some (o,n) → o ≠ n → edit (k + j) o n ∈ es ∧ o.val.take 8 = n.val.take 8
  | [], k, es, h => by cases h; simp
  | (a,b) :: rows, k, es, h => by
    rw [edits] at h
    split at h
    · cases h
    rename_i fine
    have fine := Classical.not_not.mp fine
    split at h
    · rename_i same
      obtain ⟨x,y⟩ := edits_rows rows (k+1) es h
      refine ⟨fun e m => ?_,fun j o n at_ ne => ?_⟩
      · obtain ⟨j,o,n,at_,is⟩ := x e m
        exact ⟨j+1,o,n,by simpa using at_,by rw [is]; congr 1; omega⟩
      · cases j with
        | zero => simp at at_; exact absurd (at_.1.symm.trans (same.trans at_.2)) ne
        | succ j => rw [show k + (j + 1) = k + 1 + j by omega]; exact y j o n (by simpa using at_) ne
    split at h
    · cases h
    rename_i differ _
    obtain ⟨tail,run,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,y⟩ := edits_rows rows (k+1) tail run
    refine ⟨fun e m => ?_,fun j o n at_ ne => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨0,a,b,rfl,rfl⟩
      · obtain ⟨j,o,n,at_,is⟩ := x e m
        exact ⟨j+1,o,n,by simpa using at_,by rw [is]; congr 1; omega⟩
    · cases j with
      | zero =>
        simp at at_; obtain ⟨rfl,rfl⟩ := at_
        exact ⟨List.mem_cons_self,(fine.2.resolve_left differ).1⟩
      | succ j =>
        rw [show k + (j + 1) = k + 1 + j by omega]
        exact ⟨List.mem_cons_of_mem _ (y j o n (by simpa using at_) ne).1,(y j o n (by simpa using at_) ne).2⟩

/-- Record `j` of a table. -/
private theorem row_at : ∀ {xs : List Record} {j : Nat} {r : Record}, xs[j]? = some r → ∃ rest, (xs.flatMap (·.val)).drop (24 * j) = r.val ++ rest
  | [], _, _, h => by simp at h
  | x :: xs, 0, r, h => by
    obtain rfl : x = r := by simpa using h
    exact ⟨xs.flatMap (·.val),by simp⟩
  | x :: xs, j+1, r, h => by
    obtain ⟨rest,e⟩ := row_at (xs := xs) (j := j) (by simpa using h)
    have : x.val.length = 24 := x.property
    exact ⟨rest,by rw [List.flatMap_cons,show 24 * (j+1) = x.val.length + 24 * j by omega,← List.drop_drop,List.drop_left,e]⟩

private theorem table_length (xs : List Record) : (xs.flatMap (·.val)).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have : x.val.length = 24 := x.property
    simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,this]; omega

private theorem marked (old new : List Std.U8) (i : Nat) (lt : i < 4) : (mask old new).testBit i = decide (word new i ≠ word old i) := by
  unfold mask
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  by_cases h0 : word new 0 = word old 0 <;> by_cases h1 : word new 1 = word old 1 <;> by_cases h2 : word new 2 = word old 2 <;> by_cases h3 : word new 3 = word old 3 <;>
    rcases this with rfl | rfl | rfl | rfl <;> simp [h0,h1,h2,h3,Nat.testBit]

/-- A table of whole records, record by record. -/
private theorem records : ∀ (n : Nat) (b : List Std.U8), b.length = 24 * n → ∃ xs : List Record, b = xs.flatMap (·.val) ∧ xs.length = n
  | 0, b, h => ⟨[],by simpa using List.eq_nil_of_length_eq_zero (by omega),rfl⟩
  | n+1, b, h => by
    obtain ⟨xs,e,l⟩ := records n (b.drop 24) (by rw [List.length_drop]; omega)
    have first : (b.take 24).length = (24#usize : Std.Usize).val := by rw [List.length_take]; change min 24 _ = 24; omega
    obtain ⟨x,xv⟩ : ∃ x : Record, x.val = b.take 24 := ⟨Std.Array.make 24#usize (b.take 24) first,by simp [Std.Array.make]⟩
    exact ⟨x :: xs,by rw [List.flatMap_cons,← e,xv]; exact (List.take_append_drop 24 b).symm,by simp [l]⟩

/-- **Each word that is named is one of the new table, and each byte that changed is in one.** -/
theorem words_exact {arch : bald_elf_types.Arch} {old new : Slice Std.U8} {changes} (run : scalar_changes arch old new = ok (some changes)) :
    old.val.length = new.val.length ∧
      (∀ w ∈ renamed 0 changes.val, w.1 + 4 ≤ new.val.length ∧ (core.num.U32.to_le_bytes w.2).val = (new.val.drop w.1).take 4) ∧
      ∀ j, old.val[j]? ≠ new.val[j]? → ∃ w ∈ renamed 0 changes.val, w.1 ≤ j ∧ j < w.1 + 4 := by
  by_cases whole : arch = .X86_64 ∧ old.val.length = new.val.length ∧ old.val.length % 24 = 0
  swap
  · have bad : arch ≠ .X86_64 ∨ old.val.length ≠ new.val.length ∨ old.val.length % 24 ≠ 0 := by
      by_contra no
      simp only [not_or,ne_eq,Decidable.not_not] at no
      exact whole ⟨Classical.not_not.mp no.1,no.2⟩
    rw [changes_refused arch old new bad] at run; cases ok_injective run
  obtain ⟨rfl,len,times⟩ := whole
  obtain ⟨olds,ho,lo⟩ := records (old.val.length / 24) old.val (by omega)
  obtain ⟨news,hn,ln⟩ := records (old.val.length / 24) new.val (by omega)
  have cap (xs : List Record) (h : xs.length = old.val.length / 24) : xs.length ≤ Std.Usize.max := by
    have := old.property; omega
  obtain ⟨r,run',view_⟩ := changes_exact old new (Slice.from olds (cap olds lo)) (Slice.from news (cap news ln)) (by simpa using ho) (by simpa using hn) (by simp [lo,ln])
  obtain rfl := ok_injective (run.symm.trans run')
  obtain ⟨es,run_,is⟩ : ∃ es, edits 0 (olds.zip news) = some es ∧ changes.val.map view = es := by
    simp only [Slice.from_val,Option.map_some] at view_
    cases e : edits 0 (olds.zip news) with
    | none => rw [e] at view_; simp [answer] at view_
    | some es =>
      rw [e] at view_
      simp only [answer,List.nil_append] at view_
      split at view_
      · cases view_
      · exact ⟨es,rfl,Option.some.inj view_⟩
  obtain ⟨from_,all⟩ := edits_rows _ _ _ run_
  have nl := table_length news
  have drops {xs : List Record} {j i : Nat} {r : Record} (h : xs[j]? = some r) (lt : i < 4) : ((xs.flatMap (·.val)).drop (0 + 24 * j + 8 + 4 * i)).take 4 = word r.val i := by
    obtain ⟨rest,e⟩ := row_at h
    have : r.val.length = 24 := r.property
    rw [show 0 + 24 * j + 8 + 4 * i = 24 * j + (8 + 4 * i) by omega,← List.drop_drop,e,List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]; rfl
  refine ⟨len,fun w m => ?_,fun p ne => ?_⟩
  · obtain ⟨c,mc,m⟩ := List.mem_flatMap.mp m
    obtain ⟨j,o,n,at_,e⟩ := from_ (view c) (by rw [← is]; exact List.mem_map_of_mem mc)
    obtain ⟨i,_,word_,place⟩ := (named_mem _ _ _ _ _).mp m
    have lt : i < 4 := by have := (List.getElem?_eq_some_iff.mp word_).1; have l4 : c.words.val.length = 4 := c.words.property; omega
    have ord : c.ordinal.val = j := by have := congrArg Edit.ordinal e; simpa [view,edit] using this
    have ws := congrArg (fun x => x.words[i]?) e
    simp only [view,edit,List.getElem?_map,word_,Option.map_some] at ws
    rw [List.getElem?_range lt,Option.map_some] at ws
    have an := (List.getElem?_zip_eq_some.mp at_).2
    have jl := (List.getElem?_eq_some_iff.mp an).1
    refine ⟨by rw [hn,nl,place,ord]; omega,?_⟩
    rw [hn,place,ord,Nat.zero_add i,drops an lt]; exact Option.some.inj ws
  · have pl : p < old.val.length := by
      by_contra far
      exact ne (by rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)])
    obtain ⟨o,ao⟩ : ∃ o, olds[p / 24]? = some o := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨n,an⟩ : ∃ n, news[p / 24]? = some n := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have byte {xs : List Record} {r : Record} (h : xs[p / 24]? = some r) : (xs.flatMap (·.val))[p]? = r.val[p % 24]? := by
      obtain ⟨rest,e⟩ := row_at h
      have : r.val.length = 24 := r.property
      have := congrArg (·[p % 24]?) e
      simp only [List.getElem?_drop] at this
      rw [show 24 * (p / 24) + p % 24 = p by omega,List.getElem?_append_left (by omega)] at this
      exact this
    rw [ho,hn,byte ao,byte an] at ne
    have differ : o ≠ n := fun e => ne (by rw [e])
    obtain ⟨mem,front⟩ := all (p / 24) o n (List.getElem?_zip_eq_some.mpr ⟨ao,an⟩) differ
    have q : 8 ≤ p % 24 := by
      by_contra low
      have := congrArg (·[p % 24]?) front
      simp only [List.getElem?_take,ite_eq_left (show p % 24 < 8 by omega)] at this
      exact ne this
    rw [← is] at mem
    obtain ⟨c,mc,e⟩ := List.mem_map.mp mem
    have ord : c.ordinal.val = p / 24 := by have := congrArg Edit.ordinal e; simpa [view,edit] using this
    have mk : c.mask.val = mask o.val n.val := by have := congrArg Edit.mask e; simpa [view,edit] using this
    let i := (p % 24 - 8) / 4
    have lt : i < 4 := by omega
    have bit : c.mask.val.testBit (0 + i) = true := by
      rw [mk,Nat.zero_add,marked _ _ i lt,decide_eq_true_eq]
      intro same
      have := congrArg (·[(p % 24 - 8) % 4]?) same
      simp only [word,List.getElem?_take,ite_eq_left (show (p % 24 - 8) % 4 < 4 by omega),List.getElem?_drop] at this
      rw [show 8 + 4 * i + (p % 24 - 8) % 4 = p % 24 by omega] at this
      exact ne this.symm
    have cl : c.words.val.length = 4 := c.words.property
    have wl : i < c.words.val.length := by omega
    refine ⟨(0 + 24 * c.ordinal.val + 8 + 4 * (0 + i),c.words.val[i]),List.mem_flatMap.mpr ⟨c,mc,(named_mem _ _ _ _ _).mpr ⟨i,bit,List.getElem?_eq_getElem wl,rfl⟩⟩,?_,?_⟩ <;>
      dsimp only <;> rw [ord] <;> omega

#print axioms words_exact
end ScalarWords
