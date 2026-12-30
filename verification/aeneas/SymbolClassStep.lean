import SymbolClass

/-! One step of the loop that reads a class reads a member as the Lean linker does. -/
open Aeneas Aeneas.Std Result ControlFlow bald_symbol_pattern bald_symbol_class
open LinkReference.Dynamic (VersionPattern)
open LinkReference.Dynamic.VersionPattern (member Member group holds named never)
open Relr.Dynamic.Script.Glob (Atom)
open SymbolClass
namespace SymbolClassStep
set_option linter.unusedSimpArgs false

/-! ## The Lean linker's side -/

theorem ch_le {b : Std.U8} {c : Char} : ch b ≤ c ↔ b.val ≤ c.toNat := by
  rw [← ch_nat]; rfl

theorem le_ch {b : Std.U8} {c : Char} : c ≤ ch b ↔ c.toNat ≤ b.val := by
  rw [← ch_nat]; rfl

theorem ch_le_ch {a b : Std.U8} : ch a ≤ ch b ↔ a.val ≤ b.val := by rw [ch_le,ch_nat]

theorem small_ch (b : Std.U8) : (decide ('a' ≤ ch b) && decide (ch b ≤ 'y')) = small b := by
  simp [small,ch_le,le_ch]

theorem word_ch (l : List Std.U8) : ((txt l).takeWhile fun c => 'a' ≤ c && c ≤ 'y') = txt (l.takeWhile small) := by
  rw [List.takeWhile_map]
  congr 2
  funext b
  exact small_ch b

theorem member_eq (l : List Std.U8) : member (txt l) =
    match if l.take 2 = [91#u8,58#u8] then nameOf (l.drop 2) else none with
    | some w => (match named (txt w) with
      | some set => .several set (txt (l.drop (w.length+4)))
      | none => .unknown (some (txt (l.drop (w.length+4)))))
    | none => plain (txt l) := by
  have two (l : List Std.U8) (a b : Std.U8) : (((l.map ch).take 2 == [ch a,ch b]) = true) ↔ l.take 2 = [a,b] := by
    rw [beq_iff_eq,← List.map_take]
    exact List.map_inj_right (l := l.take 2) (l' := [a,b]) (fun x y eq => UScalar.eq_of_val_eq (by rw [← ch_nat,eq,ch_nat]))
  unfold member
  simp only [← List.map_drop,word_ch,List.length_map]
  by_cases open_ : l.take 2 = [91#u8,58#u8]
  swap
  · rw [ite_eq_right open_,ite_eq_right]
    · rfl
    · rw [Bool.and_eq_true]
      exact fun h => open_ ((two l 91#u8 58#u8).mp h.1)
  rw [ite_eq_left open_]
  unfold nameOf
  dsimp only
  by_cases ends : ((l.drop 2).drop ((l.drop 2).takeWhile small).length).take 2 = [58#u8,93#u8]
  · rw [ite_eq_left ends,ite_eq_left]
    · simp only [List.drop_drop]
      rw [show 2 + ((l.drop 2).takeWhile small).length + 2 = ((l.drop 2).takeWhile small).length + 4 by omega]
      rfl
    · rw [Bool.and_eq_true]
      rw [List.drop_drop] at ends
      exact ⟨(two l 91#u8 58#u8).mpr open_,(two _ 58#u8 93#u8).mpr ends⟩
  · rw [ite_eq_right ends,ite_eq_right]
    · rfl
    · rw [Bool.and_eq_true]
      rw [List.drop_drop] at ends
      exact fun h => ends ((two _ 58#u8 93#u8).mp h.2)

/-- The class matches no such character, nor does the bracket that stands for itself if nothing closes the class. -/
def Refuses (G : Option (Atom × List Char)) (c : Char) : Prop :=
  match G with
  | none => c ≠ '['
  | some (a,_) => a.accepts c = false

theorem byte_shorter {cs rest : List Char} {c : Char} (h : VersionPattern.byte cs = some (c,rest)) : rest.length < cs.length := by
  unfold VersionPattern.byte at h
  split at h <;> simp at h <;> obtain ⟨_,rfl⟩ := h <;> simp
  omega

theorem go_shorter : ∀ {cs rest : List Char}, VersionPattern.collated.go cs = some rest → rest.length < cs.length
  | [], _, h => by simp [VersionPattern.collated.go] at h
  | c::cs, rest, h => by
    rw [VersionPattern.collated.go.eq_def] at h
    split at h
    · simp_all
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have := go_shorter h
      simp; omega
    · simp at h

theorem collated_shorter {cs rest : List Char} (h : VersionPattern.collated cs = some rest) : rest.length < cs.length := by
  unfold VersionPattern.collated at h
  split at h
  · have := go_shorter h
    simp; omega
  · simp at h

/-- The length of the text after a member, and one more. -/
def left : Member → Nat
  | .range _ _ rest | .several _ rest | .unknown (some rest) => rest.length+1
  | .cut _ | .unknown none => 0

theorem left_unknown {cs : List Char} : left (.unknown (VersionPattern.collated cs)) ≤ cs.length := by
  cases c : VersionPattern.collated cs with
  | none => exact Nat.zero_le _
  | some rest => exact collated_shorter c

theorem member_shorter (cs : List Char) : left (member cs) ≤ cs.length := by
  unfold member
  dsimp only
  split
  · rename_i h
    have : 2 ≤ cs.length := by
      rw [Bool.and_eq_true,beq_iff_eq] at h
      have := congrArg List.length h.1
      simp at this; omega
    split <;> simp [left] <;> omega
  · split
    · simp [left]
    · cases b : VersionPattern.byte cs with
      | none => exact left_unknown
      | some p =>
        obtain ⟨low,tail⟩ := p
        have one := byte_shorter b
        dsimp only
        split
        · exact one
        · exact Nat.zero_le _
        · rename_i more _ _
          cases d : VersionPattern.byte more with
          | none => have := left_unknown (cs := more); simp at one ⊢; omega
          | some q => have := byte_shorter d; simp [left] at one ⊢; omega
        · exact one

theorem never_accepts (c : Char) : never.accepts c = false := rfl

/-- After a member that nobody knows, only the characters of those before it can match. -/
theorem group_refuses {neg : Bool} {c : Char} {set : List (Char × Char)} (none_ : holds set c = false) :
    ∀ (fuel : Nat) (first : Bool) (cs : List Char), cs.length < fuel → Refuses (group neg fuel first set false cs) c
  | 0, _, _, short => absurd short (by omega)
  | k+1, first, [], _ => by
    unfold group
    split
    · rename_i h
      intro eq
      subst eq
      simp [none_] at h
    · rfl
  | k+1, first, x::cs, short => by
    unfold group
    split
    · cases neg
      · simpa [Refuses,Atom.accepts,holds] using none_
      · rfl
    · have less := member_shorter (x::cs)
      split
      all_goals rename_i eq; rw [eq] at less; simp only [left] at less
      · rw [ite_eq_right (by simp)]
        exact group_refuses none_ k false _ (by simp at less short; omega)
      · rw [ite_eq_right (by simp)]
        exact group_refuses none_ k false _ (by simp at less short; omega)
      · exact group_refuses none_ k false _ (by simp at less short; omega)
      · rfl
      · split
        · rename_i h
          intro eq
          subst eq
          simp [none_] at h
        · rfl

/-! ## Named classes -/

/-- The names of the classes, as bytes. -/
def words : List (List Std.U8) := [[97#u8,108#u8,110#u8,117#u8,109#u8],[97#u8,108#u8,112#u8,104#u8,97#u8],[98#u8,108#u8,97#u8,110#u8,107#u8],
  [99#u8,110#u8,116#u8,114#u8,108#u8],[100#u8,105#u8,103#u8,105#u8,116#u8],[103#u8,114#u8,97#u8,112#u8,104#u8],[108#u8,111#u8,119#u8,101#u8,114#u8],
  [112#u8,114#u8,105#u8,110#u8,116#u8],[112#u8,117#u8,110#u8,99#u8,116#u8],[115#u8,112#u8,97#u8,99#u8,101#u8],[117#u8,112#u8,112#u8,101#u8,114#u8],
  [120#u8,100#u8,105#u8,103#u8,105#u8,116#u8]]

theorem txt_inj {a b : List Std.U8} (h : txt a = txt b) : a = b :=
  List.map_injective_iff.mpr (fun x y eq => UScalar.eq_of_val_eq (by rw [← ch_nat,eq,ch_nat])) h

theorem unnamed {w : List Std.U8} (h : w ∉ words) : named (txt w) = none := by
  have no (v : List Std.U8) (s : String) (is_ : txt v = s.toList) (mem : v ∈ words) : String.ofList (txt w) ≠ s := by
    intro eq
    have := congrArg String.toList eq
    rw [String.toList_ofList,← is_] at this
    exact h (txt_inj this ▸ mem)
  unfold named
  split
  all_goals try rfl
  all_goals rename_i eq
  · exact absurd eq (no [97#u8,108#u8,110#u8,117#u8,109#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [97#u8,108#u8,112#u8,104#u8,97#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [98#u8,108#u8,97#u8,110#u8,107#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [99#u8,110#u8,116#u8,114#u8,108#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [100#u8,105#u8,103#u8,105#u8,116#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [103#u8,114#u8,97#u8,112#u8,104#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [108#u8,111#u8,119#u8,101#u8,114#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [112#u8,114#u8,105#u8,110#u8,116#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [112#u8,117#u8,110#u8,99#u8,116#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [115#u8,112#u8,97#u8,99#u8,101#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [117#u8,112#u8,112#u8,101#u8,114#u8] _ rfl (by simp [words]))
  · exact absurd eq (no [120#u8,100#u8,105#u8,103#u8,105#u8,116#u8] _ rfl (by simp [words]))

/-- What the loop does at a named class. -/
def NamedStep (i : Nat) (matched : Bool) (c : Std.U8) (w : List Std.U8) (r : ControlFlow (Std.Usize × Bool) ClassMatch) : Prop :=
  match named (txt w) with
  | some set => ∃ j, r = cont (j,matched || holds set (ch c)) ∧ j.val = i+(w.length+4)
  | none => if matched then ∃ j, r = cont (j,true) ∧ j.val = i+(w.length+4) else ∃ n, r = done (.Set false n)

theorem mismatch {w l : Slice Std.U8} {n : Std.Usize} {k} (ran : core.intrinsics.slice_prefix_mismatch w l n = ok k) (all : w.val.length = n.val) (all' : l.val.length = n.val) :
    k = if w.val = l.val then 0#i32 else 1#i32 := by
  unfold core.intrinsics.slice_prefix_mismatch at ran
  split at ran
  · simp only [ok.injEq] at ran
    rw [← ran,List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
  · simp at ran

/-- What one step of the loop does, by the member at its place in the text. -/
def StepAt (l : List Std.U8) (i : Nat) (matched : Bool) (c : Std.U8) (r : ControlFlow (Std.Usize × Bool) ClassMatch) : Member → Prop
  | .range low high rest => ∃ j : Std.Usize, r = cont (j,matched || (decide (low ≤ ch c) && decide (ch c ≤ high))) ∧ i < j.val ∧ j.val ≤ l.length ∧ rest = txt (l.drop j.val)
  | .several set rest => ∃ j : Std.Usize, r = cont (j,matched || holds set (ch c)) ∧ i < j.val ∧ j.val ≤ l.length ∧ rest = txt (l.drop j.val)
  | .unknown (some rest) => if matched then ∃ j : Std.Usize, r = cont (j,true) ∧ i < j.val ∧ j.val ≤ l.length ∧ rest = txt (l.drop j.val)
      else r = done .Never ∨ ∃ n, r = done (.Set false n)
  | .unknown none => r = done .Never
  | .cut low => if matched || low = ch c then r = done .Unclosed else r = done .Never

theorem of_named {l w : List Std.U8} {i : Nat} {matched : Bool} {c : Std.U8} {r} (room : i+(w.length+4) ≤ l.length) (h : NamedStep i matched c w r) :
    StepAt l i matched c r (match named (txt w) with
      | some set => .several set (txt ((l.drop i).drop (w.length+4)))
      | none => .unknown (some (txt ((l.drop i).drop (w.length+4))))) := by
  unfold NamedStep at h
  split at h
  · obtain ⟨j,rfl,j_⟩ := h
    exact ⟨j,rfl,by omega,by omega,by rw [List.drop_drop,j_]⟩
  · split at h
    · rename_i yes
      obtain ⟨j,rfl,j_⟩ := h
      simp only [StepAt,yes,ite_true]
      exact ⟨j,rfl,by omega,by omega,by rw [List.drop_drop,j_]⟩
    · rename_i no
      simp only [StepAt,no]
      exact .inr h

theorem index_ok {s : Slice Std.U8} {i : Std.Usize} {x : Std.U8} (h : s.index_usize i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i eq
    simp only [ok.injEq] at h
    rw [← h]; exact eq

theorem nameOf_room {l w : List Std.U8} (h : nameOf l = some w) : w.length+2 ≤ l.length := by
  unfold nameOf at h
  dsimp only at h
  split at h
  · rename_i ends
    have := congrArg List.length ends
    simp only [Option.some.injEq] at h
    rw [h] at this
    simp at this; omega
  · simp at h

theorem same_word {w l : Slice Std.U8} (h : 0#i32 = if w.val = l.val then 0#i32 else 1#i32) : w.val = l.val := by
  by_contra no
  rw [ite_eq_right no] at h
  exact absurd h (by decide)

theorem other_word {w l : Slice Std.U8} {k : Std.I32} (h : k = if w.val = l.val then 0#i32 else 1#i32) (no : k ≠ 0#i32) : w.val ≠ l.val := by
  intro eq
  rw [ite_eq_left eq] at h
  exact no h

set_option hygiene false in
/-- Take the first step of what ran. -/
local macro "first_step " x:ident h:ident : tactic => `(tactic| (
  obtain ⟨$x,$h,rest_⟩ := PartialLoop.bound ran
  clear ran
  have ran := rest_
  clear rest_))

set_option hygiene false in
/-- The loop at a class with a known name. -/
local macro "known_word" : tactic => `(tactic| (
  have word_ : w.val = _ := same_word k_
  clear k_
  obtain ⟨z1,plus1,wrap1,v1⟩ := Straight.plusSize w.len 4#usize (by rw [Slice.len_val]; have := pat.property; simp; scalar_tac)
  obtain ⟨z2,plus2,wrap2,v2⟩ := Straight.plusSize i z1 (by rw [v1,Slice.len_val]; have := pat.property; simp; scalar_tac)
  have v2 : z2.val = i.val+(w.val.length+4) := by rw [v2,v1,Slice.len_val]; rfl
  simp only [lift,plus1,wrap1,plus2,wrap2,bind_ok,core.num.U8.is_ascii_alphanumeric,core.num.U8.is_ascii_alphabetic,core.num.U8.is_ascii_control,core.num.U8.is_ascii_digit,
    core.num.U8.is_ascii_graphic,core.num.U8.is_ascii_lowercase,core.num.U8.is_ascii_punctuation,core.num.U8.is_ascii_whitespace,core.num.U8.is_ascii_uppercase,core.num.U8.is_ascii_hexdigit] at ran
  repeat' split at ran
  all_goals
    simp only [bind_ok,ok.injEq] at ran
    subst ran
    unfold NamedStep
    rw [word_,show named (txt _) = some _ from rfl]
    refine ⟨z2,?_,by rw [v2,word_]⟩
    refine congrArg (fun b => cont (z2,matched || b)) ?_
    rw [Bool.eq_iff_iff]
    simp [holds,le_ch,ch_le,UScalar.eq_equiv,lit] at * <;> omega
))

set_option hygiene false in
/-- The loop at a class that may have one of the known names. -/
local macro "one_word " h:ident : tactic => `(tactic| (
  try simp only [lift,bind_ok] at ran
  first_step k k_
  have k_ := mismatch k_ size_ rfl
  split at ran
  · known_word
  rename_i no_
  have $h := other_word k_ no_
  clear k_ no_
))

set_option hygiene false in
/-- The loop at a class with another name. -/
local macro "unknown_word" : tactic => `(tactic| (
  unfold NamedStep
  rw [unnamed other_]
  split at ran
  · rename_i yes
    subst yes
    obtain ⟨z1,plus1,wrap1,v1⟩ := Straight.plusSize w.len 4#usize (by rw [Slice.len_val]; have := pat.property; simp; scalar_tac)
    obtain ⟨z2,plus2,wrap2,v2⟩ := Straight.plusSize i z1 (by rw [v1,Slice.len_val]; have := pat.property; simp; scalar_tac)
    simp only [lift,plus1,wrap1,plus2,wrap2,bind_ok,ok.injEq] at ran
    subst ran
    exact ⟨z2,rfl,by rw [v2,v1,Slice.len_val]; rfl⟩
  · rename_i no
    simp only [ok.injEq] at ran
    subst ran
    simp only [no]
    exact ⟨_,rfl⟩
))

set_option hygiene false in
/-- The loop at a class with a name. -/
local macro "finish_named" : tactic => `(tactic| (
  split at ran
  · rename_i size_
    rw [len_eq] at size_
    one_word w1
    one_word w2
    one_word w3
    one_word w4
    one_word w5
    one_word w6
    one_word w7
    one_word w8
    one_word w9
    one_word w10
    one_word w11
    have other_ : w.val ∉ words := by
      intro mem
      simp only [words,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h | h | h | h | h | h | h | h | h | h | h | h
      · exact w1 h
      · exact w2 h
      · exact w3 h
      · exact w4 h
      · exact w5 h
      · exact w6 h
      · exact w7 h
      · exact w8 h
      · exact w9 h
      · exact w10 h
      · exact w11 h
      · rw [h] at size_; exact absurd size_ (by decide)
    unknown_word
  · rename_i five
    rw [len_eq] at five
    split at ran
    · rename_i size_
      rw [len_eq] at size_
      one_word w1
      have other_ : w.val ∉ words := by
        intro mem
        simp only [words,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with h | h | h | h | h | h | h | h | h | h | h | h
        all_goals first | exact w1 h | (rw [h] at size_; exact absurd size_ (by decide))
      unknown_word
    · rename_i six
      rw [len_eq] at six
      have other_ : w.val ∉ words := by
        intro mem
        simp only [words,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with h | h | h | h | h | h | h | h | h | h | h | h
        all_goals first | exact five (by rw [h]; rfl) | exact six (by rw [h]; rfl)
      unknown_word
))

set_option hygiene false in
/-- The loop at a member that is not a named class. -/
local macro "finish_plain" : tactic => `(tactic| (
  first_step cm member_
  have it := class_member_ok member_
  rw [here] at it
  have size := pat.property
  rcases cm with ⟨low,high,n⟩ | ⟨low⟩ | ⟨n⟩
  · obtain ⟨pos,fits,it⟩ := it
    rw [it]
    rw [List.length_drop] at fits
    obtain ⟨z,plus_,wrap_,v⟩ := Straight.plusSize i n (by scalar_tac)
    simp only [lift,plus_,wrap_,bind_ok] at ran
    have both : (do let b ← (if low ≤ c then ok (decide (c ≤ high)) else ok false : Result Bool); ok (cont (z,matched || b)) : Result (ControlFlow (Std.Usize × Bool) ClassMatch)) =
        ok (cont (z,matched || (decide (ch low ≤ ch c) && decide (ch c ≤ ch high)))) := by
      by_cases a : low.val ≤ c.val <;> by_cases b : c.val ≤ high.val <;> simp [ch_le_ch,UScalar.le_equiv,a,b]
    rw [both,ok.injEq] at ran
    exact ⟨z,ran.symm,by omega,by omega,by rw [List.drop_drop,v]⟩
  · rw [show plain _ = _ from it]
    show if _ then _ else _
    by_cases yes : matched = true
    · simp [yes] at ran ⊢
      exact ran.symm
    · by_cases eq : low = c
      · simp [yes,eq] at ran ⊢
        exact ran.symm
      · have : ch low ≠ ch c := fun h => eq (UScalar.eq_of_val_eq (by rw [← ch_nat,h,ch_nat]))
        simp [yes,eq,this] at ran ⊢
        exact ran.symm
  · obtain ⟨fits,it⟩ := it
    rw [it]
    rw [List.length_drop] at fits
    dsimp only at ran
    split at ran
    · rename_i yes
      obtain ⟨z,plus_,wrap_,v⟩ := Straight.plusSize i n (by scalar_tac)
      simp only [lift,plus_,wrap_,bind_ok] at ran
      rw [from_eq (by omega),bind_ok] at ran
      first_step o symbol_
      have there := symbol_ok symbol_
      rw [show (pat.drop z).val = (pat.val.drop i.val).drop n.val by simp [v]] at there
      rcases o with _ | ⟨more⟩
      · rw [show VersionPattern.collated _ = none from there]
        simp only [ok.injEq] at ran
        exact ran.symm
      · obtain ⟨pos,room,there⟩ := there
        rw [there]
        rw [List.length_drop,List.length_drop] at room
        obtain ⟨z1,plus1,wrap1,v1⟩ := Straight.plusSize n more (by scalar_tac)
        obtain ⟨z2,plus2,wrap2,v2⟩ := Straight.plusSize i z1 (by scalar_tac)
        simp only [lift,plus1,wrap1,plus2,wrap2,bind_ok,ok.injEq,yes] at ran
        simp only [StepAt,yes,ite_true]
        exact ⟨z2,ran.symm,by omega,by omega,by rw [List.drop_drop,List.drop_drop,v2,v1]⟩
    · rename_i no
      simp only [ok.injEq] at ran
      cases VersionPattern.collated _ with
      | none => exact ran.symm
      | some rest => simp only [StepAt,no]; exact .inl ran.symm
))

set_option hygiene false in
/-- The loop at a member. -/
local macro "finish_step" : tactic => `(tactic| (
  have here : (pat.drop i).val = pat.val.drop i.val := by simp
  rw [from_eq (by omega),bind_ok,strip_two,bind_ok] at ran
  first_step o named_
  have said : o.map (·.val) = if (pat.val.drop i.val).take 2 = [91#u8,58#u8] then nameOf ((pat.val.drop i.val).drop 2) else none := by
    rw [here] at named_
    split at named_
    · rename_i open_
      rw [ite_eq_left open_]
      have := name_ok named_
      rw [this]; congr 1; simp
    · rename_i open_
      rw [ite_eq_right open_]
      simp only [core.option.Option.and_then,ok.injEq] at named_
      subst named_; rfl
  rw [member_eq,← said]
  rcases o with _ | w
  · dsimp only [Option.map_none] at ran ⊢
    finish_plain
  · simp only [Option.map_some] at said ⊢
    dsimp only at ran
    have room : i.val+(w.val.length+4) ≤ pat.val.length := by
      split at said
      · have := nameOf_room said.symm
        simp at this; omega
      · simp at said
    refine of_named room ?_
    finish_named
))

set_option maxHeartbeats 4000000 in
theorem step_ok {pat : Slice Std.U8} {c : Std.U8} {neg : Bool} {start i : Std.Usize} {matched : Bool} {r}
    (at_ : i.val < pat.val.length) (more : pat.val[i.val]? ≠ some 93#u8 ∨ i = start)
    (ran : match_class_loop.body pat c neg start i matched = ok r) : StepAt pat.val i.val matched c r (member (txt (pat.val.drop i.val))) := by
  unfold match_class_loop.body at ran
  rw [ite_eq_left (by rw [UScalar.lt_equiv,Slice.len_val]; exact at_)] at ran
  first_step b b_
  split at ran
  · finish_step
  · rename_i close
    have close : b = 93#u8 := UScalar.eq_of_val_eq (by simpa using close)
    have start_ : i = start := by
      rcases more with more | more
      · exact absurd (index_ok b_) (close ▸ more)
      · exact more
    rw [ite_eq_left start_] at ran
    finish_step

#print axioms step_ok
end SymbolClassStep
