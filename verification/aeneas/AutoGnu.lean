import AutoShares

/-! **What Bald exports as GNU `ld` if nobody names an export**, by the claim's own rule (`Reserved` in PeLinkReserved). -/
open Aeneas Aeneas.Std Result bald_pe_auto_export
open core.str.pattern
open PeParts (spelled)
open PeLink (origin gnuReserved Machine)
open AutoFilter AutoShares AutoOrigin
namespace AutoGnu
attribute [local implicit_reducible] Str

theorem objects_ok (m : Machine) (s : Str) (plain : 92#u8 ∉ s.val) : (do
    let s ← gnu_allows.base s
    let b ← core.slice.Slice.contains (core.cmp.PartialEqShared core.cmp.PartialEqStr) (Array.to_slice (Array.make 10#usize [toStr "crt0.o",toStr "crt1.o",toStr "crt2.o",
      toStr "dllcrt1.o",toStr "dllcrt2.o",toStr "gcrt0.o",toStr "gcrt1.o",toStr "gcrt2.o",toStr "crtbegin.o",toStr "crtend.o"])) s
    ok (!b)) = ok (!(gnuReserved m).objects.contains (fileName (spelled s.val))) := by
  obtain ⟨r,run,is⟩ := base_ok s plain
  rw [run,bind_ok,← is]
  unfold core.slice.Slice.contains
  rw [text_in _ r (gnuReserved m).objects (by rw [objects_]; decide +kernel),bind_ok]

/-- **The runtime's files share nothing**, as the claim has it. -/
theorem shares_ok (m : Machine) (object : Str) (plain : 92#u8 ∉ object.val) : shares object = ok (!(gnuReserved m).hides #[] #[] (spelled object.val)) := by
  have hides (a : Option String) (f : String) (e : origin (spelled object.val) = (a,f)) :
      (gnuReserved m).hides #[] #[] (spelled object.val) = (gnuReserved m).keeps (a.map fileName) (fileName f) := by
    unfold PeLink.Reserved.hides; rw [e]
    have : (gnuReserved m).bfd = true := rfl
    simp only [this,Bool.not_true,Bool.false_and,Bool.not_false,Bool.true_and]
    cases a <;> simp [fileName]
  -- What follows once the parts of the name are known.
  have rest (member : Option (Str × Str)) (f : Str) (late : Bool) (part : (do
      let o ← core.str.Str.strip_suffix PatternChar object ')'
      core.option.Option.and_then gnu_allows.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2StrOptionPairShared3StrShared4Str o ()) = ok member)
      (runs : core.option.Option.is_some_and gnu_allows.closure_3.Insts.CoreOpsFunctionFnOnceTuplePairShared2StrShared3StrBool member () = ok late)
      (file : core.option.Option.map_or gnu_allows.closure_4.Insts.CoreOpsFunctionFnOnceTuplePairShared2StrShared3StrShared4Str member object () = ok f) (clean : 92#u8 ∉ f.val) :
      shares object = ok (!(late || (gnuReserved m).objects.contains (fileName (spelled f.val)))) := by
    unfold shares
    rw [← Aeneas.Std.bind_assoc,part,bind_ok,runs,bind_ok]
    cases late with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false,Bool.false_or]
      rw [file,bind_ok]
      exact objects_ok m f clean
  have alone (e : origin (spelled object.val) = (none,spelled object.val)) (part : (do
      let o ← core.str.Str.strip_suffix PatternChar object ')'
      core.option.Option.and_then gnu_allows.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2StrOptionPairShared3StrShared4Str o ()) = ok none) :
      shares object = ok (!(gnuReserved m).hides #[] #[] (spelled object.val)) := by
    rw [hides _ _ e,rest none object false part rfl rfl plain]; rfl
  by_cases last : object.val.getLast? = some 41#u8
  case neg =>
    refine alone (origin_plain fun h => ?_) (by rw [strip_ok,ite_eq_right last,bind_ok]; rfl)
    refine absurd ?_ last
    rw [List.getLast?_map] at h
    obtain ⟨x,is,e⟩ := Option.map_eq_some_iff.mp h
    rw [is,SpelledOrder.byte_same (a := x) (b := 41#u8) (e.trans (by decide +kernel))]
  obtain ⟨t,e⟩ := List.getLast?_eq_some_iff.mp last
  have front : (Str.takeBytes object (object.val.length-1)).val = t := by simp [Str.takeBytes,e]
  have step : (do
      let o ← core.str.Str.strip_suffix PatternChar object ')'
      core.option.Option.and_then gnu_allows.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2StrOptionPairShared3StrShared4Str o ()) =
      core.str.Str.rsplit_once PatternChar (Str.takeBytes object (object.val.length-1)) '(' := by
    rw [strip_ok,ite_eq_left last,bind_ok]; rfl
  have text : letters object.val = letters t ++ [')'] := by rw [e]; simp [letters]
  rcases rsplit_ok (Str.takeBytes object (object.val.length-1)) with ⟨no,is⟩ | ⟨a,b,parts,no,is⟩
  · refine alone (origin_plain fun _ => ?_) (step.trans is)
    change '(' ∉ letters object.val
    rw [text]
    have := free (c := '(') (x := 40#u8) (by decide +kernel) no
    rw [front] at this
    simp [this]
  · rw [front] at parts
    have clean : 92#u8 ∉ a.val ∧ 92#u8 ∉ b.val := by
      rw [e,parts] at plain
      simp only [List.mem_append,List.mem_cons,not_or] at plain
      exact ⟨plain.1.1,plain.1.2.2⟩
    have whole : spelled object.val = String.ofList (letters a.val ++ '(' :: (letters b.val ++ [')'])) := by
      rw [spelled_is,text,parts]; congr 1; simp [letters]
    have from_ : origin (spelled object.val) = (some (spelled a.val),spelled b.val) := by
      rw [whole,origin_member (free (x := 40#u8) (by decide +kernel) no)]; rfl
    rw [hides _ _ from_,rest (some (a,b)) b _ (step.trans is) (runtime_ok m a b clean.1) rfl clean.2]
    rfl

/-! ## The names -/

/-- Texts in ASCII are their bytes. -/
def Ascii (x : String) : Prop := letters (bytes x) = x.toList
instance {x} : Decidable (Ascii x) := by unfold Ascii; infer_instance

theorem letters_inj {a b : List Std.U8} (h : letters a = letters b) : a = b :=
  SpelledOrder.spelled_inj (congrArg String.ofList h)
theorem is_word {x : String} (a : Ascii x) (n : List Std.U8) : spelled n = x ↔ n = bytes x := by
  constructor
  · intro h
    apply letters_inj
    rw [a,← h,spelled_is,String.toList_ofList]
  · intro h; rw [h,spelled_is,a,String.ofList_toList]
theorem starts_word {x : String} (a : Ascii x) (n : List Std.U8) : (spelled n).startsWith x = true ↔ bytes x <+: n := by
  rw [String.startsWith_string_iff,spelled_is,String.toList_ofList,← a]
  exact List.prefix_map_iff_of_injective (fun _ _ h => SpelledOrder.byte_same h)
theorem ends_word {x : String} (a : Ascii x) (n : List Std.U8) : (spelled n).endsWith x = true ↔ bytes x <:+ n := by
  show (spelled n).toSlice.endsWith x = true ↔ _
  rw [String.Slice.endsWith_string_iff,String.copy_toSlice,spelled_is,String.toList_ofList,← a]
  exact List.suffix_map_iff_of_injective (fun _ _ h => SpelledOrder.byte_same h)

theorem has_ok (i386 : Bool) (n : List Std.U8) : let r := gnuReserved (if i386 then .i386 else .x64); r.has (spelled n) = decide (In r.names r.prefixes r.suffixes n) := by
  intro r
  have ascii : (∀ x ∈ r.names, Ascii x) ∧ (∀ x ∈ r.prefixes, Ascii x) ∧ ∀ x ∈ r.suffixes, Ascii x := by
    cases i386
    · show (∀ x ∈ (gnuReserved .x64).names, Ascii x) ∧ (∀ x ∈ (gnuReserved .x64).prefixes, Ascii x) ∧ ∀ x ∈ ["_NULL_THUNK_DATA","_iname"], Ascii x
      rw [names64,prefixes64]; decide +kernel
    · show (∀ x ∈ (gnuReserved .i386).names, Ascii x) ∧ (∀ x ∈ (gnuReserved .i386).prefixes, Ascii x) ∧ ∀ x ∈ ["_NULL_THUNK_DATA","_iname"], Ascii x
      rw [names32,prefixes32]; decide +kernel
  obtain ⟨one,two,three⟩ := ascii
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  unfold PeLink.Reserved.has In
  simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,or_assoc]
  refine or_congr ⟨fun h => ⟨_,h,(is_word (one _ h) n).mp rfl⟩,fun ⟨x,h,e⟩ => by rw [(is_word (one x h) n).mpr e]; exact h⟩ (or_congr ?_ ?_)
  · exact exists_congr fun x => and_congr_right fun h => starts_word (two x h) n
  · exact exists_congr fun x => and_congr_right fun h => ends_word (three x h) n

/-- The name without its underscore. -/
theorem plain_text (s : Slice Std.U8) : spelled (AutoFilter.plain s).val = if (spelled s.val).startsWith "_" then ((spelled s.val).drop 1).toString else spelled s.val := by
  have front := starts_word (x := "_") (by decide +kernel) s.val
  have line : bytes "_" = [95#u8] := by decide +kernel
  rw [line] at front
  unfold AutoFilter.plain
  split
  · next b l e =>
    by_cases h : b = 95#u8
    · subst h
      rw [ite_eq_left rfl,ite_eq_left (front.mpr ⟨l,by rw [e]; rfl⟩)]
      apply String.toList_inj.mp
      rw [Slice.from_val]
      simp [spelled,e,String.toList_copy_drop]
    · rw [ite_eq_right h,ite_eq_right fun k => h ?_]
      obtain ⟨r,k⟩ := front.mp k
      rw [e] at k
      exact (List.cons.inj k).1.symm
  · next e => 
    rw [ite_eq_right fun k => ?_]
    obtain ⟨r,k⟩ := front.mp k
    rw [e] at k; cases k

/-- **Bald exports what the claim asks for**, if nobody names an export or a library to leave out. The names of files have no backslash, which Bald takes for a slash. -/
theorem gnu_ok (object : Str) (symbol : Slice Std.U8) (i386 : Bool) (plain : 92#u8 ∉ object.val) : gnu_allows object symbol i386 = ok (
    let r := gnuReserved (if i386 then .i386 else .x64)
    let called := spelled symbol.val
    !r.has (if i386 && called.startsWith "_" then (called.drop 1).toString else called) && !r.hides #[] #[] (spelled object.val)) := by
  have name_ : (if i386 && (spelled symbol.val).startsWith "_" then ((spelled symbol.val).drop 1).toString else spelled symbol.val) =
      spelled (if i386 then AutoFilter.plain symbol else symbol).val := by
    cases i386
    · rfl
    · simpa using (plain_text symbol).symm
  rw [split_]
  dsimp only
  rw [name_,has_ok i386,shares_ok (if i386 then .i386 else .x64) object plain]
  have both (p : Prop) [Decidable p] (c : Bool) : (if p then ok false else ok c : Result Bool) = ok (!decide p && c) := by split <;> simp [*]
  exact both _ _

#print axioms gnu_ok
end AutoGnu
