import SymbolUnescape

/-! Bald reads a pattern of GNU ld as the Lean linker does, and then answers the same for every name. -/
open Aeneas Aeneas.Std Result bald_symbol_pattern
open LinkReference.Dynamic (VersionPattern)
open Relr.Dynamic.Script.Glob (Atom Language accept)
open SymbolClass SymbolClassStep SymbolGlob SymbolGlobLoop SymbolStars SymbolStarSplit SymbolUnescape
namespace SymbolPatternRead
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The numbers of some bytes. The Lean linker keeps names so. -/
abbrev nums (l : List Std.U8) : List Nat := l.map (·.val)

theorem chars_nums (l : List Std.U8) : VersionPattern.chars (nums l) = txt l := by
  simp [VersionPattern.chars,nums,ch,Function.comp_def]

/-- A pattern of Bald is the pattern of the Lean linker. A name is kept as one, and other patterns answer the same. A bare star is known as such. -/
def Stands (p : Pattern) : VersionPattern → Prop
  | .literal n => (∃ t, p = .Exact t ∧ ∀ s, text.Name.as_bytes t = ok s → nums s.val = n) ∨ ∃ r, p = .Raw r ∧ r.exact = true ∧ nums r.bytes.val = n
  | .glob l => ((∀ t, p ≠ .Exact t) ∧ ∀ r, p = .Raw r → r.exact = false) ∧ (p = .Any ↔ l = [.star]) ∧ ∀ s b, Pattern.matches p s = ok b → b = accept l (txt s.val)
  | _ => False

/-- What the Lean linker reads in the bytes of a pattern. -/
def said (l : List Std.U8) : VersionPattern := match bare l with
  | some n => .literal (nums n)
  | none => .glob (text (txt l))

/-! ## Patterns without a backslash -/

theorem bare_plains {l : List Std.U8} (plain : ∀ b ∈ l, Plain b) : bare l = some l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [bare_plain _ (plain b (List.mem_cons_self ..)),ih fun c mem => plain c (List.mem_cons_of_mem _ mem)]; rfl

theorem bare_wilds {l : List Std.U8} (slash : 92#u8 ∉ l) (wild : ¬∀ b ∈ l, Plain b) : bare l = none := by
  induction l with
  | nil => simp at wild
  | cons b l ih =>
    by_cases here : b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8
    · exact bare_wild _ here
    · have no : b ≠ 92#u8 := fun eq => slash (eq ▸ List.mem_cons_self ..)
      have plain : Plain b := by simpa [Plain,no] using here
      rw [bare_plain _ plain,ih (fun mem => slash (List.mem_cons_of_mem _ mem))]
      · rfl
      · exact fun rest => wild fun c mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact plain
          · exact rest c mem

theorem parse_said {l : List Std.U8} (some_ : l ≠ []) (nul : 0#u8 ∉ l) : VersionPattern.parse false false (nums l) = .ok (said l) := by
  have good : (!(nums l).isEmpty && !(nums l).contains 0) = true := by
    have : (0 : Nat) ∉ nums l := by
      intro mem
      obtain ⟨b,mem,eq⟩ := List.mem_map.mp mem
      exact nul (by rw [show 0#u8 = b from UScalar.eq_of_val_eq eq.symm]; exact mem)
    simp [some_]
    simpa using this
  have any_ : ((txt l).any fun c => ['*','?','[','\\'].contains c) = !decide (∀ b ∈ l, Plain b) := by
    have : decide (∀ b ∈ l, Plain b) = l.all fun b => decide (Plain b) := by rw [Bool.eq_iff_iff]; simp
    rw [this,List.not_all_eq_any_not,List.any_map]
    congr 1
    funext b
    rw [Bool.eq_iff_iff]
    simp [Plain,ch_eq,UScalar.eq_equiv]
  unfold VersionPattern.parse
  rw [good]
  simp only [chars_nums,any_,Bool.false_and,Bool.false_or,Bool.not_not]
  show (if decide (∀ b ∈ l, Plain b) = true then _ else _) = _
  unfold said
  by_cases plain : ∀ b ∈ l, Plain b
  · rw [ite_eq_left (by simpa using plain),bare_plains plain]; rfl
  · rw [ite_eq_right (by simpa using plain),unescape_txt]
    cases bare l with
    | none =>
      show (do let as_ ← VersionPattern.atoms false (txt l).length (txt l); _) = _
      rw [atoms_text (Nat.le_refl _)]; rfl
    | some r =>
      show Except.ok (VersionPattern.literal ((txt r).map Char.toNat)) = _
      rw [List.map_map,show Char.toNat ∘ ch = fun b => b.val from funext ch_nat]

/-- Only `*` is a bare star. -/
theorem text_star_only {l : List Std.U8} (h : text (txt l) = [.star]) : l = [42#u8] := by
  have empty {l : List Std.U8} (h : text (txt l) = []) : l = [] := by
    rcases l with _ | ⟨x,l⟩
    · rfl
    · by_cases star : x = 42#u8
      · subst star; rw [show txt (42#u8::l) = '*'::txt l from rfl,text_star] at h; simp at h
      · exact absurd (h ▸ (by simp [Language]) : Language (text (ch x::txt l)) []) (no_empty star)
  rcases l with _ | ⟨x,l⟩
  · rw [show txt [] = [] from rfl,text_nil] at h; simp at h
  by_cases star : x = 42#u8
  · subst star
    rw [show txt (42#u8::l) = '*'::txt l from rfl,text_star] at h
    rw [empty (List.cons.inj h).2]
  · refine absurd (h ▸ ?_ : Language (text (ch x::txt l)) []) (no_empty star)
    exact language_star.mpr ⟨0,Nat.zero_le _,by simp [Language]⟩

/-! ## The translation -/

theorem plain_call (l : Slice Std.U8) : Pattern.parse_impl.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call false () l = ok (decide (∀ b ∈ l.val, Plain b)) := by
  unfold Pattern.parse_impl.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call
  simp only [core.slice.Slice.iter,bind_ok]
  rw [core.slice.iter.IteratorSliceIter.any_eq _ () (fun x => decide (¬Plain x)) (fun x => by
    show Pattern.parse_impl.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool.call_mut false () x = _
    unfold Pattern.parse_impl.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool.call_mut
    split <;> simp_all [Plain,UScalar.eq_equiv,lit])]
  simp only [bind_ok,uncurry,List.drop_zero]
  congr 1
  rw [Bool.eq_iff_iff]
  simp

theorem rest_call (l : Slice Std.U8) : core.slice.iter.IteratorSliceIter.any (Pattern.parse_impl.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool false) ⟨l,0⟩ () =
    ok (l.val.any fun x => decide (x = 63#u8 ∨ x = 91#u8 ∨ x = 92#u8),⟨l,0+core.slice.iter.IteratorSliceIter.visits (fun x => decide (x = 63#u8 ∨ x = 91#u8 ∨ x = 92#u8)) l.val⟩) := by
  rw [core.slice.iter.IteratorSliceIter.any_eq _ () (fun x => decide (x = 63#u8 ∨ x = 91#u8 ∨ x = 92#u8)) (fun x => by
    show Pattern.parse_impl.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut false () x = _
    unfold Pattern.parse_impl.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut
    split <;> simp_all [UScalar.eq_equiv,lit])]
  rw [List.drop_zero]

theorem literal_call (l : Slice Std.U8) : Pattern.is_literal false l = ok (decide (∀ b ∈ l.val, Plain b)) := by
  unfold Pattern.is_literal memchr_1.memchr.memchr3 memchr_1.memchr.memchr
  have found (key : Std.U8 → Bool) : (l.val.findIdx key < l.val.length) ↔ ∃ b ∈ l.val, key b = true := List.findIdx_lt_length
  simp only [bind_ok]
  by_cases a : ∃ b ∈ l.val, (b == 42#u8 || b == 63#u8 || b == 91#u8) = true
  · rw [dite_eq_left ((found _).mpr a)]
    obtain ⟨b,mem,h⟩ := a
    have no : decide (∀ b ∈ l.val, Plain b) = false := by
      rw [decide_eq_false_iff_not]
      intro plain
      have := plain b mem
      simp only [Bool.or_eq_true,beq_iff_eq] at h
      rcases h with (h | h) | h
      · exact this.1 h
      · exact this.2.1 h
      · exact this.2.2.1 h
    rw [no]; rfl
  rw [dite_eq_right (fun h => a ((found _).mp h))]
  by_cases c : ∃ b ∈ l.val, (b == 92#u8) = true
  · rw [dite_eq_left ((found _).mpr c)]
    obtain ⟨b,mem,h⟩ := c
    have no : decide (∀ b ∈ l.val, Plain b) = false := by
      rw [decide_eq_false_iff_not]
      exact fun plain => (plain b mem).2.2.2 (by simpa using h)
    rw [no]; rfl
  · rw [dite_eq_right (fun h => c ((found _).mp h))]
    have yes : decide (∀ b ∈ l.val, Plain b) = true := by
      rw [decide_eq_true_iff]
      intro b mem
      exact ⟨fun h => a ⟨b,mem,by simp [h]⟩,fun h => a ⟨b,mem,by simp [h]⟩,fun h => a ⟨b,mem,by simp [h]⟩,fun h => c ⟨b,mem,by simp [h]⟩⟩
    rw [yes]; rfl

/-- The last two kinds of pattern. -/
def general (s : Str) : Result Pattern := do
  let i ← core.slice.Slice.iter (show Slice Std.U8 from s)
  let (b,_) ← core.slice.iter.IteratorSliceIter.any (Pattern.parse_impl.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool false) i ()
  if b then do
    let t ← alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay s
    ok (Pattern.Glob t)
  else do
    let g ← StarGlob.new s
    ok (Pattern.StarGlob g)

theorem accept_of {l : List Atom} {xs : List Char} {b : Bool} (h : b = true ↔ Language l xs) : b = accept l xs := by
  rw [Bool.eq_iff_iff,Relr.Dynamic.Script.Glob.accept_iff]; exact h

theorem no_star {l : List Std.U8} (h : l ≠ [42#u8]) : text (txt l) ≠ [.star] := fun eq => h (text_star_only eq)

theorem general_ok {s : Str} {p} (ran : general s = ok p) (escaped : Text (Slice.val s) → bare (Slice.val s) = none)
    (wild : ¬∀ b ∈ Slice.val s, Plain b) (not_one : Slice.val s ≠ [42#u8]) : Stands p (said (Slice.val s)) := by
  unfold general at ran
  obtain ⟨i,i_,ran⟩ := PartialLoop.bound ran
  have i_ : (⟨s,0⟩ : core.slice.iter.Iter Std.U8) = i := just i_
  subst i_
  obtain ⟨⟨b,_⟩,b_,ran⟩ := PartialLoop.bound ran
  have b_ := (Prod.mk.inj (just ((rest_call s).symm.trans b_))).1
  subst b_
  simp only [uncurry] at ran
  split at ran
  · obtain ⟨t,t_,ran⟩ := PartialLoop.bound ran
    have ran := just ran
    subst ran
    have text_ : Text (Slice.val s) := by
      apply (valid_iff s).mp
      by_contra no
      unfold alloc.string.ToString.Blanket.to_string at t_
      simp only [Str.Insts.AllocBorrowToOwnedString.to_owned,alloc.string.String.Insts.CoreConvertFromShared0Str.from,String.fromUTF8?] at t_
      unfold Str.utf8 at no
      rw [dite_eq_right no] at t_
      simp at t_
    rw [said,escaped text_]
    refine ⟨by simp,by simp [no_star not_one],fun w b ran => ?_⟩
    simp only [Pattern.matches] at ran
    obtain ⟨u,u_,ran⟩ := PartialLoop.bound ran
    obtain rfl : s = u := just ((owned t_).symm.trans u_)
    exact glob_exact ran
  · rename_i none_
    obtain ⟨g,g_,ran⟩ := PartialLoop.bound ran
    have ran := just ran
    subst ran
    have only_ : ∀ b ∈ Slice.val s, b = 42#u8 ∨ Plain b := by
      intro b mem
      have : ¬(b = 63#u8 ∨ b = 91#u8 ∨ b = 92#u8) := fun h => none_ (List.any_eq_true.mpr ⟨b,mem,by simpa using h⟩)
      by_cases star : b = 42#u8
      · exact .inl star
      · exact .inr ⟨star,fun h => this (.inl h),fun h => this (.inr (.inl h)),fun h => this (.inr (.inr h))⟩
    have slash : 92#u8 ∉ Slice.val s := fun mem => by
      rcases only_ _ mem with h | h
      · exact absurd h (by decide)
      · exact h.2.2.2 rfl
    rw [said,bare_wilds slash wild]
    have two : 2 ≤ (cut (Slice.val s)).length := by
      by_contra few
      have one : (cut (Slice.val s)).length = 1 := by have := List.length_pos_iff.mpr (cut_ne (Slice.val s)); omega
      obtain ⟨q,eq⟩ := List.length_eq_one_iff.mp one
      have whole := glue_cut (Slice.val s)
      rw [eq] at whole
      apply wild
      intro b mem
      rcases only_ b mem with h | h
      · exfalso
        subst h
        obtain ⟨a,c,split_⟩ := List.append_of_mem mem
        rw [split_,cut_star] at one
        have := List.length_pos_iff.mpr (cut_ne a)
        have := List.length_pos_iff.mpr (cut_ne c)
        rw [List.length_append] at one; omega
      · exact h
    have kept := new_ok two g_
    exact ⟨by simp,by simp [no_star not_one],fun w b ran => accept_of (stars_ok kept only_ ran)⟩

/-- The bytes of a name that was made from a text. -/
theorem from_str {s : Str} {t : text.Name} (ran : core.convert.IntoFrom.into text.Name.Insts.CoreConvertFromShared0Str s = ok t) :
    ∀ v, text.Name.as_bytes t = ok v → v.val = Slice.val s := by
  intro v v_
  unfold core.convert.IntoFrom.into at ran
  obtain ⟨t1,one,ran⟩ := PartialLoop.bound (show text.Name.Insts.CoreConvertFromShared0Str.from s = ok t from ran)
  obtain ⟨t2,two,one⟩ := PartialLoop.bound (show text.Text.Insts.CoreConvertFromShared0Str.from s = ok t1 from one)
  obtain ⟨t3,three,one⟩ := PartialLoop.bound (show text.Text.Insts.CoreConvertFromShared0SliceU8.from t2 = ok t1 from one)
  have ran := just ran
  have one := just one
  have two : s = t2 := just two
  have three : t2 = t3 := just three
  subst ran one three two
  have v_ : (s : Slice Std.U8) = v := just v_
  rw [← v_]

theorem from_string {s : String} {b : Slice Std.U8} {t : text.Name} (b_ : alloc.string.String.as_bytes s = ok b)
    (ran : core.convert.IntoFrom.into text.Name.Insts.CoreConvertFromString s = ok t) :
    ∀ v, text.Name.as_bytes t = ok v → v.val = b.val := by
  intro v v_
  unfold core.convert.IntoFrom.into at ran
  obtain ⟨t1,one,ran⟩ := PartialLoop.bound (show text.Name.Insts.CoreConvertFromString.from s = ok t from ran)
  obtain ⟨t2,two,one⟩ := PartialLoop.bound (show text.Text.Insts.CoreConvertFromString.from s = ok t1 from one)
  obtain ⟨t3,three,two⟩ := PartialLoop.bound (show alloc.string.String.into_bytes s = ok t2 from two)
  obtain ⟨t4,four,one⟩ := PartialLoop.bound (show text.Text.Insts.CoreConvertFromVecU8.from t2 = ok t1 from one)
  have same : b = t3 := just (b_.symm.trans three)
  have ran := just ran
  have one := just one
  have two := just two
  subst ran one two same
  have four : (alloc.vec.Vec.from b.val b.property).slice = t4 := by simpa [alloc.vec.Vec.into_boxed_slice] using four
  have v_ : t4 = v := just v_
  rw [← v_,← four]
  exact Slice.from_val ..

theorem one_eq (l : Slice Std.U8) (x : Std.U8) : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 l (Std.Array.make 1#usize [x]) = ok (decide (l.val = [x])) := by
  rcases h : l.val with _ | ⟨y,_ | ⟨z,t⟩⟩ <;> simp [core.array.equality.SliceArray.eq,h,List.allM,UScalar.eq_equiv]
  by_cases a : y.val = x.val <;> simp [a,pure_ok]

theorem str_from {s t : Str} {i : Std.Usize} (ran : core.str.traits.Str.index core.str.traits.SliceIndexRangeFromUsizeStr s {start := i} = ok t) :
    Slice.val t = (Slice.val s).drop i.val := by
  obtain ⟨pair,pair_,ran⟩ := PartialLoop.bound (show (do let pair ← core.str.Str.split_at s i; ok pair.2) = ok t from ran)
  rw [← just ran]
  unfold core.str.Str.split_at at pair_
  split at pair_
  · rw [← just pair_]; simp [Slice.drop]
  · simp at pair_

theorem str_to {s t : Str} {i : Std.Usize} (ran : core.str.traits.Str.index core.str.traits.SliceIndexRangeToUsizeStr s {«end» := i} = ok t) :
    Slice.val t = (Slice.val s).take i.val := by
  obtain ⟨pair,pair_,ran⟩ := PartialLoop.bound (show (do let pair ← core.str.Str.split_at s i; ok pair.1) = ok t from ran)
  rw [← just ran]
  unfold core.str.Str.split_at at pair_
  split at pair_
  · rw [← just pair_]; exact Slice.from_val ..
  · simp at pair_

/-- A last star. -/
theorem prefix_stands {q : List Std.U8} {t : String} {u : Slice Std.U8} (plain : ∀ b ∈ q, Plain b) (t_ : alloc.string.String.as_bytes t = ok u) (u_ : u.val = q) (some_ : q ≠ []) :
    Stands (.Prefix t) (said (q ++ [42#u8])) := by
  have slash : 92#u8 ∉ q ++ [42#u8] := fun mem => by
    rcases List.mem_append.mp mem with h | h
    · exact (plain _ h).2.2.2 rfl
    · exact absurd (List.mem_singleton.mp h) (by decide)
  rw [said,bare_wilds slash fun all => (all 42#u8 (by simp)).1 rfl]
  refine ⟨by simp,⟨fun h => by simp at h,fun h => absurd h (no_star (by cases q <;> simp_all))⟩,fun w b ran => accept_of ?_⟩
  simp only [Pattern.matches] at ran
  rw [t_,bind_ok,core.slice.Slice.starts_with_u8] at ran
  rw [← just ran,List.isPrefixOf_iff_prefix,u_,show txt (q ++ [42#u8]) = txt q ++ ['*'] by simp; rfl,text_lits plain,text_star,text_nil,language_lits]
  constructor
  · intro h
    obtain ⟨v,eq⟩ := h
    obtain ⟨x,y,eq',x_,y_⟩ := List.map_eq_append_iff.mp eq.symm
    refine ⟨y,?_,language_star.mpr ⟨(txt y).length,Nat.le_refl _,by simp [Language]⟩⟩
    rw [eq',List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) x_]
  · rintro ⟨v,eq,_⟩
    rw [eq]; simp

/-- A first star. -/
theorem suffix_stands {q : List Std.U8} {t : String} {u : Slice Std.U8} (plain : ∀ b ∈ q, Plain b) (t_ : alloc.string.String.as_bytes t = ok u) (u_ : u.val = q) (some_ : q ≠ []) :
    Stands (.Suffix t) (said (42#u8::q)) := by
  have slash : 92#u8 ∉ 42#u8::q := fun mem => by
    rcases List.mem_cons.mp mem with h | h
    · exact absurd h (by decide)
    · exact (plain _ h).2.2.2 rfl
  rw [said,bare_wilds slash fun all => (all 42#u8 (by simp)).1 rfl]
  refine ⟨by simp,⟨fun h => by simp at h,fun h => absurd h (no_star (by simpa using some_))⟩,fun w b ran => accept_of ?_⟩
  simp only [Pattern.matches] at ran
  rw [t_,bind_ok] at ran
  have shape_ : text (txt (42#u8::q)) = .star::shape ([] ++ [q]) := by
    rw [show txt (42#u8::q) = '*'::(txt q ++ []) by simp; rfl,text_star,text_lits plain,text_nil,List.append_nil]; rfl
  rw [shape_,between]
  unfold core.slice.Slice.ends_with at ran
  split at ran
  · rename_i fits
    rw [core.slice.cmp.PartialEqSlice.eq_u8] at ran
    rw [← just ran,beq_iff_eq,Slice.from_val]
    have fits : q.length ≤ w.val.length := by rw [← u_]; exact fits
    have len_ : w.length-u.length = w.val.length-q.length := by rw [← u_]
    rw [len_,u_]
    constructor
    · intro h
      have h : q = w.val.drop (w.val.length-q.length) := List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) h
      refine ⟨w.val.take (w.val.length-q.length),?_,trivial⟩
      conv_lhs => rw [← List.take_append_drop (w.val.length-q.length) w.val,← h]
    · rintro ⟨mid,eq,_⟩
      rw [eq,List.length_append,Nat.add_sub_cancel,List.drop_left]
  · rename_i long
    rw [← just ran]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨mid,eq,_⟩
    apply long
    show u.val.length ≤ w.val.length
    rw [eq,u_]; simp

set_option hygiene false in
/-- What is no prefix may be a suffix. -/
local macro "finish_suffix" : tactic => `(tactic| (
  obtain ⟨y,y_,ran⟩ := PartialLoop.bound ran
  have y_ := index_ok y_
  split at ran
  · rename_i first_
    subst first_
    obtain ⟨q,all⟩ : ∃ q, Slice.val s = 42#u8::q := by
      rcases h : Slice.val s with _ | ⟨x,q⟩
      · exact absurd h some_
      · rw [h] at y_; exact ⟨q,by simpa using y_⟩
    obtain ⟨s2,s2_,ran⟩ := PartialLoop.bound ran
    have s2_ := (from_ok s2_).1
    obtain ⟨b4,b4_,ran⟩ := PartialLoop.bound ran
    have b4_ := just ((plain_call s2).symm.trans b4_)
    subst b4_
    split at ran
    · rename_i plain
      obtain ⟨s3,s3_,ran⟩ := PartialLoop.bound ran
      obtain ⟨t,t_,ran⟩ := PartialLoop.bound ran
      have ran := just ran
      subst ran
      rw [all] at s2_ ⊢
      have s3_ : Slice.val s3 = q := by
        rw [str_from s3_,all]; rfl
      exact suffix_stands (by rw [decide_eq_true_iff,s2_] at plain; simpa using plain) (owned t_) s3_ (by rintro rfl; exact not_one all)
    · exact general_ok ran escaped plain_ not_one
  · exact general_ok ran escaped plain_ not_one))

theorem parse_stands {s : Str} {p} (ran : Pattern.parse s = ok p) : Stands p (said (Slice.val s)) := by
  unfold Pattern.parse Pattern.parse_impl at ran
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨b,b_,ran⟩ := PartialLoop.bound ran
  obtain rfl : s = b := just b_
  obtain ⟨q,q_,ran⟩ := PartialLoop.bound ran
  obtain rfl : decide (∀ b ∈ Slice.val s, Plain b) = q := just ((literal_call s).symm.trans q_)
  by_cases plain : ∀ b ∈ Slice.val s, Plain b
  · rw [ite_eq_left (by simpa using plain)] at ran
    obtain ⟨t,t_,ran⟩ := PartialLoop.bound ran
    have ran := just ran
    subst ran
    rw [said,bare_plains plain]
    exact .inl ⟨t,rfl,fun v v_ => by rw [from_str t_ v v_]⟩
  rw [ite_eq_right (by simpa using plain)] at ran
  obtain ⟨o,o_,ran⟩ := PartialLoop.bound ran
  have escaped := escaped_ok o_
  cases o with
  | some n =>
    obtain ⟨t,t_,eq⟩ := escaped
    obtain ⟨u,u_,ran⟩ := PartialLoop.bound ran
    have ran := just ran
    subst ran
    rw [said,eq]
    exact .inl ⟨u,rfl,fun v v_ => by rw [from_string t_ u_ v v_]⟩
  | none =>
    clear q_ o_
    obtain ⟨b2,b2_,ran⟩ := PartialLoop.bound ran
    have b2_ := just ((one_eq s 42#u8).symm.trans b2_)
    subst b2_
    have plain_ := plain
    have some_ : Slice.val s ≠ [] := fun h => plain (by rw [h]; simp)
    split at ran
    · rename_i one
      have ran := just ran
      subst ran
      have one : Slice.val s = [42#u8] := by simpa using one
      rw [one,said,bare_wild _ (.inl rfl)]
      have star : text (txt [42#u8]) = [.star] := by rw [show txt [42#u8] = '*'::[] from rfl,text_star,text_nil]
      rw [star]
      refine ⟨by simp,by simp,fun w b ran => accept_of ?_⟩
      have ran := just ran
      rw [← ran]
      exact ⟨fun _ => language_star.mpr ⟨(txt w.val).length,Nat.le_refl _,by simp [Language]⟩,fun _ => rfl⟩
    rename_i not_one
    have not_one : Slice.val s ≠ [42#u8] := by simpa using not_one
    obtain ⟨i1,i1_,ran⟩ := PartialLoop.bound ran
    obtain ⟨x,x_,ran⟩ := PartialLoop.bound ran
    split at ran
    · rename_i last_
      subst last_
      have x_ := index_ok x_
      have slen : (Slice.len s).val = (Slice.val s).length := Slice.len_val s
      have long := List.length_pos_iff.mpr some_
      have one_ : (1#usize : Std.Usize).val ≤ (Slice.len s).val := by rw [slen]; exact long
      have i1_ := less_val (x := Slice.len s) (y := 1#usize) one_ (by first | exact .inl i1_ | exact .inr i1_)
      have i1_ : i1.val = (Slice.val s).length-1 := by rw [i1_,slen]; rfl
      have all : Slice.val s = (Slice.val s).take ((Slice.val s).length-1) ++ [42#u8] := by
        rw [i1_] at x_
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp x_
        conv_lhs => rw [← List.take_append_drop ((Slice.val s).length-1) (Slice.val s),List.drop_eq_getElem_cons lt,eq,List.drop_eq_nil_of_le (by omega)]
      obtain ⟨i4,i4_,ran⟩ := PartialLoop.bound ran
      have i4_ := less_val (x := Slice.len s) (y := 1#usize) one_ (by first | exact .inl i4_ | exact .inr i4_)
      have i4_ : i4.val = (Slice.val s).length-1 := by rw [i4_,slen]; rfl
      obtain ⟨s1,s1_,ran⟩ := PartialLoop.bound ran
      have s1_ := to_ok s1_
      obtain ⟨b3,b3_,ran⟩ := PartialLoop.bound ran
      have b3_ := just ((plain_call s1).symm.trans b3_)
      subst b3_
      split at ran
      · rename_i plain
        obtain ⟨i5,i5_,ran⟩ := PartialLoop.bound ran
        obtain rfl : Slice.len s = i5 := just i5_
        obtain ⟨i6,i6_,ran⟩ := PartialLoop.bound ran
        have i6_ := less_val (x := Slice.len s) (y := 1#usize) one_ (by first | exact .inl i6_ | exact .inr i6_)
        have i6_ : i6.val = (Slice.val s).length-1 := by rw [i6_,slen]; rfl
        obtain ⟨s2,s2_,ran⟩ := PartialLoop.bound ran
        obtain ⟨t,t_,ran⟩ := PartialLoop.bound ran
        have ran := just ran
        subst ran
        rw [all]
        refine prefix_stands (by rw [decide_eq_true_iff,s1_,i4_] at plain; exact plain) (owned t_) (by rw [← i6_]; exact str_to s2_) (fun none_ => not_one ?_)
        rw [all,none_]; rfl
      · finish_suffix
    · finish_suffix

/-- As `parse_stands`, for a text that Bald keeps. -/
theorem owned_stands {s : String} {t : Slice Std.U8} {p} (t_ : alloc.string.String.as_bytes s = ok t) (ran : Pattern.parse_owned s = ok p) : Stands p (said t.val) := by
  unfold Pattern.parse_owned Pattern.owned_is_exact at ran
  rw [t_,bind_ok] at ran
  simp only [Bool.false_eq_true,ite_false] at ran
  rw [literal_call,bind_ok] at ran
  by_cases plain : ∀ b ∈ t.val, Plain b
  · rw [ite_eq_left (by simpa using plain)] at ran
    obtain ⟨u,u_,ran⟩ := PartialLoop.bound ran
    rw [← just ran,said,bare_plains plain]
    exact .inl ⟨u,rfl,fun v v_ => by rw [from_string t_ u_ v v_]⟩
  · rw [ite_eq_right (by simpa using plain)] at ran
    obtain ⟨u,u_,ran⟩ := PartialLoop.bound ran
    have u_ : t = u := just (t_.symm.trans u_)
    subst u_
    exact parse_stands (s := t) ran

/-- A quoted pattern is a name, whatever is in it. -/
theorem quoted_stands {σ : Type} [Foreign σ] {s : Slice Std.U8} {p} (ran : Pattern.exact_bytes (σ := σ) s = ok p) : Stands p (.literal (nums s.val)) := by
  unfold Pattern.exact_bytes at ran
  obtain ⟨r,r_,ran⟩ := PartialLoop.bound ran
  cases r with
  | Ok t =>
    obtain ⟨u,u_,ran⟩ := PartialLoop.bound ran
    rw [← just ran]
    have t_ : s = t := by
      have r_ := just r_
      split at r_
      · exact core.result.Result.Ok.inj r_
      · simp at r_
    exact .inl ⟨u,rfl,fun v v_ => by rw [from_str u_ v v_,← t_]⟩
  | Err e =>
    obtain ⟨v,v_,ran⟩ := PartialLoop.bound ran
    obtain ⟨r1,new_,ran⟩ := PartialLoop.bound ran
    obtain ⟨rp,rp_,ran⟩ := PartialLoop.bound ran
    rw [← just ran]
    unfold raw.RawPattern.new at new_
    simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok] at new_
    obtain ⟨c,_,new_⟩ := PartialLoop.bound new_
    obtain ⟨d,_,new_⟩ := PartialLoop.bound new_
    rw [← just new_] at rp_
    have rp_ : ({bytes := v,exact := true,display := d} : raw.RawPattern) = rp := by simpa [core.result.Result.unwrap] using rp_
    have same : v.val = s.val := by
      obtain ⟨v',one,two⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by simp))
      rw [v_] at one
      rw [just one,two]; rfl
    exact .inr ⟨rp,rfl,by rw [← rp_],by rw [← rp_,same]⟩

theorem raw_eq {v : alloc.vec.Vec Std.U8} {w : Slice Std.U8} {b : Bool}
    (ran : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq alloc.alloc.Global core.cmp.PartialEqU8 v w = ok b) : b = (nums v.val == nums w.val) := by
  have go : ∀ (l r : List Std.U8), l.length = r.length → ∃ bs : List Bool, (l.zip r).mapM (fun (x,y) => core.cmp.PartialEqU8.eq x y) = ok bs ∧ bs.all id = (nums l == nums r) := by
    intro l
    induction l with
    | nil => intro r h; obtain rfl : r = [] := List.length_eq_zero_iff.mp h.symm; exact ⟨[],rfl,rfl⟩
    | cons x l ih =>
      intro r h
      rcases r with _ | ⟨y,r⟩
      · simp at h
      · obtain ⟨bs,run,eq⟩ := ih r (by simpa using h)
        refine ⟨decide (x = y)::bs,?_,?_⟩
        · rw [List.zip_cons_cons,List.mapM_cons,run]
          simp [core.cmp.PartialEqU8,← bind_pure_comp,pure_ok]
        · simp only [List.all_cons,eq,nums,UScalar.eq_equiv,id]
          rfl
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq at ran
  split at ran
  · rename_i same
    obtain ⟨bs,run,eq⟩ := go _ _ same
    rw [run,bind_ok] at ran
    rw [← just ran,eq]
  · rename_i other
    rw [← just ran,eq_comm,beq_eq_false_iff_ne]
    exact fun h => other (by simpa using congrArg List.length h)

/-- A name that Bald's pattern takes is one that the Lean linker's takes. -/
theorem matches_same {p : Pattern} {v : VersionPattern} {w : Slice Std.U8} {b : Bool} (stands : Stands p v) (ran : Pattern.matches p w = ok b) : b = v.test (nums w.val) := by
  cases v with
  | literal n =>
    show b = (n == nums w.val)
    rcases stands with ⟨t,rfl,bytes⟩ | ⟨r,rfl,exact_,rfl⟩
    · simp only [Pattern.matches] at ran
      obtain ⟨u,u_,ran⟩ := PartialLoop.bound ran
      rw [core.slice.cmp.PartialEqSlice.eq_u8] at ran
      rw [← just ran,← bytes u u_]
    · simp only [Pattern.matches,raw.RawPattern.matches,exact_,ite_true] at ran
      exact raw_eq ran
  | glob l => rw [stands.2.2 w b ran]; show _ = accept l (VersionPattern.chars _); rw [chars_nums]
  | cppLiteral _ => exact stands.elim
  | cppGlob _ => exact stands.elim

/-- **Bald reads and matches patterns as the Lean linker does**, for GNU ld. -/
theorem pattern_exact {s : Str} {p} (some_ : Slice.val s ≠ []) (nul : 0#u8 ∉ Slice.val s) (ran : Pattern.parse s = ok p) :
    ∃ v, VersionPattern.parse false false (nums (Slice.val s)) = .ok v ∧ Stands p v ∧ ∀ w b, Pattern.matches p w = ok b → b = v.test (nums w.val) :=
  ⟨_,parse_said some_ nul,parse_stands ran,fun _ _ => matches_same (parse_stands ran)⟩

#print axioms owned_stands
#print axioms quoted_stands
#print axioms pattern_exact
end SymbolPatternRead
