import AutoFilter
import AutoOrigin
import SpelledOrder

/-! Which files share their names, as `gnu_allows` finds it and as the claim says it. -/
open Aeneas Aeneas.Std Result bald_pe_auto_export
open core.str.pattern
open PeParts (spelled)
open PeLink (origin)
namespace AutoShares
attribute [local implicit_reducible] Str

/-! ## The searches -/

/-- The patterns are single bytes, those for which `P` holds. -/
def Bytes (ps : List (List Std.U8)) (P : Std.U8 → Bool) : Prop := width ps [] = none ∧ ∀ b l, width ps (b :: l) = if P b then some 1 else none

theorem bytes_one (c : Char) (x : Std.U8) (is : character c = [x]) : Bytes [character c] (· == x) := by
  rw [is]
  refine ⟨by simp [width],fun b l => ?_⟩
  by_cases e : b = x
  · simp [width,e]
  · simp [width,e,Ne.symm e]
theorem bytes_two (c d : Char) (x y : Std.U8) (one : character c = [x]) (two : character d = [y]) : Bytes [character c,character d] (fun b => b == x || b == y) := by
  rw [one,two]
  refine ⟨by simp [width],fun b l => ?_⟩
  by_cases e : b = x
  · simp [width,e]
  · by_cases f : b = y
    · subst f
      have ne : ¬x = b := fun h => e h.symm
      simp [width,ne,List.isPrefixOf]
    · simp [width,e,f,Ne.symm e,Ne.symm f]

/-- The search from the end, as the models have it. -/
def lastOf (ps : List (List Std.U8)) (l : List Std.U8) : Option (Nat × Nat) := (List.range l.length).reverse.findSome? fun i => (width ps (l.drop i)).map (i,·)

theorem lastOf_cons (ps : List (List Std.U8)) (b : Std.U8) (l : List Std.U8) : lastOf ps (b :: l) =
    ((lastOf ps l).map fun p => (p.1+1,p.2)).or ((width ps (b :: l)).map (0,·)) := by
  unfold lastOf
  rw [List.length_cons,List.range_succ_eq_map,List.reverse_cons,List.findSome?_append,← List.map_reverse,List.findSome?_map]
  congr 1
  · induction (List.range l.length).reverse with
    | nil => rfl
    | cons i is ih =>
      rw [List.findSome?_cons,List.findSome?_cons]
      simp only [Function.comp,Nat.succ_eq_add_one,List.drop_succ_cons]
      cases width ps (l.drop i) with
      | none => simpa using ih
      | some => rfl
  · simp

theorem last_found {ps : List (List Std.U8)} {P : Std.U8 → Bool} (h : Bytes ps P) : ∀ l : List Std.U8, (∀ x ∈ l, P x = false) ∧ lastOf ps l = none ∨
    ∃ a x b, l = a ++ x :: b ∧ P x = true ∧ (∀ y ∈ b, P y = false) ∧ lastOf ps l = some (a.length,1)
  | [] => .inl ⟨by simp,rfl⟩
  | b :: l => by
    rw [lastOf_cons,h.2]
    rcases last_found h l with ⟨no,is⟩ | ⟨a,x,c,rfl,yes,no,is⟩
    · rw [is]
      by_cases e : P b = true
      · exact .inr ⟨[],b,l,rfl,e,no,by simp [e]⟩
      · refine .inl ⟨fun x mem => ?_,by simp [e]⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · simpa using e
        · exact no x mem
    · exact .inr ⟨b :: a,x,c,rfl,yes,no,by rw [is]; simp⟩

theorem first_found {ps : List (List Std.U8)} {P : Std.U8 → Bool} (h : Bytes ps P) : ∀ l : List Std.U8, (∀ x ∈ l, P x = false) ∧ locate ps l = none ∨
    ∃ a x b, l = a ++ x :: b ∧ P x = true ∧ (∀ y ∈ a, P y = false) ∧ locate ps l = some (a.length,1)
  | [] => .inl ⟨by simp,by simp [locate,h.1]⟩
  | b :: l => by
    unfold locate
    rw [h.2]
    by_cases e : P b = true
    · exact .inr ⟨[],b,l,rfl,e,by simp,by simp [e]⟩
    · rcases first_found h l with ⟨no,is⟩ | ⟨a,x,c,rfl,yes,no,is⟩
      · refine .inl ⟨fun x mem => ?_,by simp [e,is]⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · simpa using e
        · exact no x mem
      · refine .inr ⟨b :: a,x,c,rfl,yes,fun y mem => ?_,by simp [e,is]⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · simpa using e
        · exact no y mem

/-! ## Text -/

theorem spelled_append (a b : List Std.U8) : spelled (a ++ b) = String.ofList (a.map (fun b => Char.ofNat b.val) ++ b.map fun b => Char.ofNat b.val) := by simp [spelled]
def letters (l : List Std.U8) : List Char := l.map fun b => Char.ofNat b.val
theorem spelled_is (l : List Std.U8) : spelled l = String.ofList (letters l) := rfl
theorem free {c : Char} {x : Std.U8} (is : Char.ofNat x.val = c) {l : List Std.U8} (h : ∀ y ∈ l, (y == x) = false) : c ∉ letters l := by
  intro mem
  obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
  have := h y hy
  rw [beq_eq_false_iff_ne] at this
  exact this (SpelledOrder.byte_same (e.trans is.symm))

theorem take_ (s : Str) {a b : List Std.U8} (h : s.val = a ++ b) : (Str.takeBytes s a.length).val = a := by simp [Str.takeBytes,h]
theorem drop_ (s : Str) {a b : List Std.U8} (h : s.val = a ++ b) : (Str.dropBytes s a.length).val = b := by simp [Str.dropBytes,h]

/-! ## The steps of `shares` -/

theorem strip_ok (s : Str) : core.str.Str.strip_suffix PatternChar s ')' =
    ok (if s.val.getLast? = some 41#u8 then some (Str.takeBytes s (s.val.length-1)) else none) := by
  have is : character ')' = [41#u8] := by decide +kernel
  unfold core.str.Str.strip_suffix
  simp only [is,List.find?_cons,List.find?_nil]
  by_cases h : s.val.getLast? = some 41#u8
  · obtain ⟨l,e⟩ := List.getLast?_eq_some_iff.mp h
    have : ([41#u8].isSuffixOf s.val) = true := List.isSuffixOf_iff_suffix.mpr ⟨l,e.symm⟩
    simp [this,h]
  · have : ([41#u8].isSuffixOf s.val) = false := by
      rw [Bool.eq_false_iff]
      intro k
      obtain ⟨l,e⟩ := List.isSuffixOf_iff_suffix.mp k
      exact h (List.getLast?_eq_some_iff.mpr ⟨l,e.symm⟩)
    simp [this,h]

/-- The last `(` splits a text. -/
theorem rsplit_ok (s : Str) : (∀ x ∈ s.val, (x == 40#u8) = false) ∧ core.str.Str.rsplit_once PatternChar s '(' = ok none ∨
    ∃ a b : Str, s.val = a.val ++ 40#u8 :: b.val ∧ (∀ x ∈ b.val, (x == 40#u8) = false) ∧ core.str.Str.rsplit_once PatternChar s '(' = ok (some (a,b)) := by
  have run : core.str.Str.rsplit_once PatternChar s '(' = ok ((lastOf [character '('] s.val).map fun p => (Str.takeBytes s p.1,Str.dropBytes s (p.1+p.2))) := rfl
  rcases last_found (bytes_one '(' 40#u8 (by decide +kernel)) s.val with ⟨no,is⟩ | ⟨a,x,b,e,yes,no,is⟩
  · exact .inl ⟨no,by rw [run,is]; rfl⟩
  · obtain rfl := beq_iff_eq.mp yes
    refine .inr ⟨Str.takeBytes s a.length,Str.dropBytes s (a.length+1),?_,?_,by rw [run,is]; rfl⟩
    · rw [take_ s e]; simp [Str.dropBytes,e]
    · intro y hy; exact no y (by simpa [Str.dropBytes,e] using hy)

/-- What is behind the last slash. -/
theorem base_ok (s : Str) (plain : 92#u8 ∉ s.val) : ∃ r : Str, gnu_allows.base s = ok r ∧ spelled r.val = AutoOrigin.fileName (spelled s.val) := by
  have pats : (Array.make 2#usize [ '/', '\\' ]).val.map character = [character '/',character '\\'] := rfl
  have run : gnu_allows.base s = ok (((lastOf [character '/',character '\\'] s.val).map fun p => Str.dropBytes s (p.1+p.2)).getD s) := by
    unfold gnu_allows.base core.str.Str.rsplit core.str.iter.RSplit.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next
    simp only [bind_ok,pats]
    cases h : lastOf [character '/',character '\\'] s.val with
    | none => unfold lastOf at h; simp only [h,bind_ok,uncurry_apply_pair]; rfl
    | some p => obtain ⟨i,w⟩ := p; unfold lastOf at h; simp only [h,bind_ok,uncurry_apply_pair]; rfl
  rcases last_found (bytes_two '/' '\\' 47#u8 92#u8 (by decide +kernel) (by decide +kernel)) s.val with ⟨no,is⟩ | ⟨a,x,b,e,yes,no,is⟩
  · refine ⟨s,by rw [run,is]; rfl,?_⟩
    rw [spelled_is,AutoOrigin.name_plain (free (x := 47#u8) (by decide +kernel) fun y hy => ?_)]
    have := no y hy
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  · have slash : x = 47#u8 := by
      simp only [Bool.or_eq_true,beq_iff_eq] at yes
      exact yes.resolve_right fun h => plain (by rw [e,h]; simp)
    subst slash
    refine ⟨Str.dropBytes s (a.length+1),by rw [run,is]; rfl,?_⟩
    have back : (Str.dropBytes s (a.length+1)).val = b := by simp [Str.dropBytes,e]
    rw [back,spelled_is,e,spelled_is]
    have : letters (a ++ 47#u8 :: b) = letters a ++ '/' :: letters b := by simp [letters]
    rw [this,AutoOrigin.name_last (free (x := 47#u8) (by decide +kernel) fun y hy => ?_)]
    have := no y hy
    simp only [Bool.or_eq_false_iff] at this
    exact this.1

/-! ## The lists of files -/

theorem libraries_ (m : PeLink.Machine) : (PeLink.gnuReserved m).libraries = ["libgcc","libgcc_s","libstdc++","libmingw32","libmingwex","libg2c","libsupc++","libobjc","libgcj",
    "libmsvcrt","libmsvcrt-os","libucrt","libucrtbase","libcygwin"] := by
  unfold PeLink.gnuReserved; simp only [AutoFilter.space]; decide +kernel
theorem objects_ (m : PeLink.Machine) : (PeLink.gnuReserved m).objects = ["crt0.o","crt1.o","crt2.o","dllcrt1.o","dllcrt2.o","gcrt0.o","gcrt1.o","gcrt2.o","crtbegin.o","crtend.o"] := by
  unfold PeLink.gnuReserved; simp only [AutoFilter.space]; decide +kernel

theorem text_in (l : List Str) (s : Str) (texts : List String) (are : l.map (fun x => spelled x.val) = texts) :
    List.anyM ((core.cmp.PartialEqShared core.cmp.PartialEqStr).eq s) l = ok (texts.contains (spelled s.val)) := by
  refine (AutoFilter.any_ok (good := fun x => decide (s = x)) (fun x => rfl) l).trans ?_
  rw [← are]
  congr 1
  rw [Bool.eq_iff_iff,List.any_eq_true,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨x,mem,e⟩; exact ⟨x,mem,by rw [of_decide_eq_true e]⟩
  · rintro ⟨x,mem,e⟩; exact ⟨x,mem,decide_eq_true ((Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj e).symm)⟩

/-- Whether the name of a library, up to its first dot, is one of the runtime. -/
theorem runtime_ok (m : PeLink.Machine) (a b : Str) (plain : 92#u8 ∉ a.val) :
    gnu_allows.closure_3.Insts.CoreOpsFunctionFnOnceTuplePairShared2StrShared3StrBool.call_once () (a,b) =
      ok (let parts := (AutoOrigin.fileName (spelled a.val)).splitOn "."
        decide (parts.length > 1) && (PeLink.gnuReserved m).libraries.contains parts.head!) := by
  obtain ⟨r,run,name_⟩ := base_ok a plain
  have split_ : core.str.Str.split_once PatternChar r '.' = ok ((locate [character '.'] r.val).map fun p => (Str.takeBytes r p.1,Str.dropBytes r (p.1+p.2))) := rfl
  rw [← name_]
  show Aeneas.Std.bind (gnu_allows.base a) (fun s => Aeneas.Std.bind (core.str.Str.split_once PatternChar s '.') fun o =>
    core.option.Option.is_some_and gnu_allows.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared4StrShared5StrBool o ()) = _
  rw [run,bind_ok,split_,bind_ok]
  rcases first_found (bytes_one '.' 46#u8 (by decide +kernel)) r.val with ⟨no,is⟩ | ⟨x,d,y,e,yes,no,is⟩
  · rw [is,spelled_is,AutoOrigin.lib_plain (free (x := 46#u8) (by decide +kernel) no)]; rfl
  · obtain rfl := beq_iff_eq.mp yes
    have cut : spelled r.val = String.ofList (letters x ++ '.' :: letters y) := by rw [e,spelled_is]; congr 1; simp [letters]
    obtain ⟨z,zs,parts⟩ := AutoOrigin.lib_first (b := letters y) (free (x := 46#u8) (by decide +kernel) no)
    rw [is,cut,parts]
    have front : spelled (Str.takeBytes r x.length).val = String.ofList (letters x) := by rw [take_ r e]; rfl
    unfold core.option.Option.is_some_and
    simp only [Option.map_some]
    unfold gnu_allows.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared4StrShared5StrBool.call_once
    simp only [lift,bind_ok]
    refine (text_in _ _ _ (?_ : _ = (PeLink.gnuReserved m).libraries)).trans ?_
    · rw [libraries_]; decide +kernel
    · rw [front]; simp

#print axioms runtime_ok
end AutoShares
