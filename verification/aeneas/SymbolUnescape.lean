import SymbolStarSplit

/-! A pattern whose wildcards are all escaped is a name for GNU ld. Bald and the Lean linker find the same name in it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_symbol_pattern
open LinkReference.Dynamic.VersionPattern (unescape)
open SymbolClass SymbolClassStep SymbolGlob SymbolStars SymbolStarSplit
namespace SymbolUnescape
set_option linter.unusedSimpArgs false

/-- The name in a pattern, on bytes. -/
def bare : List Std.U8 → Option (List Std.U8)
  | [] => some []
  | b::l => if b = 92#u8 then match l with
      | [] => some [92#u8]
      | c::l => (c::·) <$> bare l
    else if b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8 then none else (b::·) <$> bare l

theorem bare_slash (c : Std.U8) (l : List Std.U8) : bare (92#u8::c::l) = (bare l).map (c::·) := by
  conv_lhs => unfold bare
  rfl

theorem bare_wild {b : Std.U8} (l : List Std.U8) (h : b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8) : bare (b::l) = none := by
  conv_lhs => unfold bare
  rw [ite_eq_right (by rintro rfl; revert h; decide),ite_eq_left h]

theorem bare_plain {b : Std.U8} (l : List Std.U8) (h : Plain b) : bare (b::l) = (bare l).map (b::·) := by
  conv_lhs => unfold bare
  rw [ite_eq_right h.2.2.2,ite_eq_right (by simp [h.1,h.2.1,h.2.2.1])]
  rfl

private theorem unescape_step (b : Std.U8) (l : List Std.U8) (slash : b ≠ 92#u8) : unescape (txt (b::l)) =
    if b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8 then none else (ch b::·) <$> unescape (txt l) := by
  have no : ch b ≠ '\\' := by simpa [ch_eq,UScalar.eq_equiv] using slash
  have step : unescape (ch b::txt l) = if ['*','?','['].contains (ch b) then none else (ch b::·) <$> unescape (txt l) := by
    conv_lhs => unfold unescape
    split <;> simp_all
  show unescape (ch b::txt l) = _
  rw [step]
  by_cases wild : b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8
  · rw [ite_eq_left wild,ite_eq_left (by simpa [ch_eq,UScalar.eq_equiv] using wild)]
  · rw [ite_eq_right wild,ite_eq_right (by simpa [ch_eq,UScalar.eq_equiv] using wild)]

theorem unescape_txt : ∀ l : List Std.U8, unescape (txt l) = (bare l).map txt
  | [] => rfl
  | [b] => by
    by_cases slash : b = 92#u8
    · subst slash; rfl
    rw [unescape_step b [] slash]
    by_cases wild : b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8
    · rw [ite_eq_left wild,bare_wild _ wild]; rfl
    · rw [ite_eq_right wild,bare_plain _ (by simpa [Plain,slash] using wild)]; rfl
  | b::c::l => by
    by_cases slash : b = 92#u8
    · subst slash
      show (ch c::·) <$> unescape (txt l) = _
      rw [unescape_txt l,bare_slash]
      cases bare l <;> rfl
    rw [unescape_step b (c::l) slash,unescape_txt (c::l)]
    by_cases wild : b = 42#u8 ∨ b = 63#u8 ∨ b = 91#u8
    · rw [ite_eq_left wild,bare_wild _ wild]; rfl
    · rw [ite_eq_right wild,bare_plain (b := b) _ (by simpa [Plain,slash] using wild)]
      cases bare (c::l) <;> rfl

/-! ## The bytes of characters -/

/-- The bytes of a text of characters. -/
def coded (cs : List Char) : List Nat := cs.flatMap fun c => (String.utf8EncodeChar c).map (·.toNat)

def Text (l : List Std.U8) : Prop := ∃ cs, l.map (·.val) = coded cs

/-- A character is one byte below 128, or several above. -/
theorem code_shape (c : Char) : (∃ b, (String.utf8EncodeChar c).map (·.toNat) = [b] ∧ b < 128) ∨
    ((String.utf8EncodeChar c).map (·.toNat) ≠ [] ∧ ∀ b ∈ (String.utf8EncodeChar c).map (·.toNat), 128 ≤ b) := by
  unfold String.utf8EncodeChar
  dsimp only
  split
  · refine .inl ⟨_,rfl,?_⟩
    show (UInt8.ofNat _).toNat < 128
    rw [UInt8.toNat_ofNat']; omega
  · refine .inr ⟨by split <;> (try split) <;> simp,?_⟩
    have := c.valid
    split <;> (try split) <;> simp [-Char.toNat_val] <;> omega

theorem bare_high {a l : List Std.U8} (high : ∀ b ∈ a, 128 ≤ b.val) : bare (a ++ l) = (bare l).map (a ++ ·) := by
  induction a with
  | nil => simp
  | cons b a ih =>
    have := high b (List.mem_cons_self ..)
    have no (n : Std.U8) (small : n.val < 128) : b ≠ n := fun eq => by rw [eq] at this; omega
    show bare (b::(a ++ l)) = _
    rw [bare_plain _ ⟨no _ (by decide),no _ (by decide),no _ (by decide),no _ (by decide)⟩,ih fun c mem => high c (List.mem_cons_of_mem _ mem)]
    cases bare l <;> rfl

/-- Texts split where their characters end. -/
theorem split_text {l : List Std.U8} {a b : List Nat} (h : l.map (·.val) = a ++ b) : ∃ x y, l = x ++ y ∧ x.map (·.val) = a ∧ y.map (·.val) = b :=
  List.map_eq_append_iff.mp h

/-- The escapes that go away are whole characters. -/
theorem bare_text : ∀ (n : Nat) (cs : List Char) (l r : List Std.U8), cs.length ≤ n → l.map (·.val) = coded cs → bare l = some r → Text r := by
  intro n
  induction n with
  | zero =>
    intro cs l r short l_ ran
    obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : l = [] := by simpa [coded] using l_
    obtain rfl := Option.some.inj ran
    exact ⟨[],rfl⟩
  | succ n ih =>
    intro cs l r short l_ ran
    rcases cs with _ | ⟨c,cs⟩
    · obtain rfl : l = [] := by simpa [coded] using l_
      obtain rfl := Option.some.inj ran
      exact ⟨[],rfl⟩
    rw [show coded (c::cs) = (String.utf8EncodeChar c).map (·.toNat) ++ coded cs from rfl] at l_
    obtain ⟨x,y,rfl,x_,y_⟩ := split_text l_
    have short : cs.length ≤ n := by simpa using short
    -- One character in front of a text.
    have front {x r : List Std.U8} {c : Char} (x_ : x.map (·.val) = (String.utf8EncodeChar c).map (·.toNat)) (h : Text r) : Text (x ++ r) := by
      obtain ⟨ds,eq⟩ := h
      exact ⟨c::ds,by rw [List.map_append,x_,eq]; rfl⟩
    rcases code_shape c with ⟨b,one,low⟩ | ⟨some_,high⟩
    · rw [one] at x_
      obtain ⟨v,rfl,v_⟩ : ∃ v, x = [v] ∧ v.val = b := by
        rcases x with _ | ⟨v,_ | ⟨w,x⟩⟩ <;> simp at x_
        exact ⟨v,rfl,x_⟩
      by_cases slash : v = 92#u8
      · subst slash
        rcases cs with _ | ⟨d,cs⟩
        · obtain rfl : y = [] := by simpa [coded] using y_
          obtain rfl := Option.some.inj ran
          exact ⟨[c],by rw [show coded [c] = (String.utf8EncodeChar c).map (·.toNat) ++ [] from rfl,one,← v_]; rfl⟩
        rw [show coded (d::cs) = (String.utf8EncodeChar d).map (·.toNat) ++ coded cs from rfl] at y_
        obtain ⟨x',y',rfl,x'_,y'_⟩ := split_text y_
        have short : cs.length ≤ n := by simp at short; omega
        obtain ⟨w,t,rfl,high⟩ : ∃ w t, x' = w::t ∧ ∀ b ∈ t, 128 ≤ b.val := by
          rcases x' with _ | ⟨w,t⟩
          · rcases code_shape d with ⟨b,one,_⟩ | ⟨some_,_⟩
            · rw [one] at x'_; simp at x'_
            · exact absurd x'_.symm some_
          · refine ⟨w,t,rfl,fun b mem => ?_⟩
            rcases code_shape d with ⟨b',one,_⟩ | ⟨_,high⟩
            · rw [one] at x'_
              obtain rfl : t = [] := by simpa using (List.cons.inj x'_).2
              simp at mem
            · exact high b.val (by rw [← x'_]; exact List.mem_map_of_mem (List.mem_cons_of_mem _ mem))
        rw [show [92#u8] ++ (w::t ++ y') = 92#u8::w::(t ++ y') from rfl,bare_slash,bare_high high,Option.map_map] at ran
        obtain ⟨r',r'_,rfl⟩ := Option.map_eq_some_iff.mp ran
        exact front x'_ (ih cs y' r' short y'_ r'_)
      · rw [show [v] ++ y = v::y from rfl] at ran
        by_cases wild : v = 42#u8 ∨ v = 63#u8 ∨ v = 91#u8
        · rw [bare_wild _ wild] at ran; simp at ran
        · rw [bare_plain _ (by simpa [Plain,slash] using wild)] at ran
          obtain ⟨r',r'_,rfl⟩ := Option.map_eq_some_iff.mp ran
          exact front (x := [v]) (x_.trans one.symm) (ih cs y r' short y_ r'_)
    · rw [bare_high (fun b mem => high b.val (by rw [← x_]; exact List.mem_map_of_mem mem))] at ran
      obtain ⟨r',r'_,rfl⟩ := Option.map_eq_some_iff.mp ran
      exact front x_ (ih cs y r' short y_ r'_)

/-- The bytes that make a text for Rust. -/
theorem valid_iff (l : Slice Std.U8) : (Str.utf8 l).IsValidUTF8 ↔ Text l.val := by
  have back (b : Std.U8) : b.val.toUInt8.toNat = b.val := by simp
  constructor
  · rintro ⟨cs,eq⟩
    refine ⟨cs,?_⟩
    have := congrArg (fun a : ByteArray => a.data.toList.map (·.toNat)) eq
    simp only [Str.utf8,List.utf8Encode,List.map_map,List.data_toByteArray,List.toList_toArray,List.map_flatMap] at this
    rw [← show l.val.map ((fun x : UInt8 => x.toNat) ∘ fun b => b.val.toUInt8) = l.val.map (·.val) from List.map_congr_left fun b _ => back b]
    exact this
  · rintro ⟨cs,eq⟩
    refine ⟨cs,?_⟩
    apply ByteArray.ext
    apply Array.ext'
    simp only [Str.utf8,List.utf8Encode,List.data_toByteArray,List.toList_toArray]
    apply List.map_injective_iff.mpr (fun a b h => UInt8.toNat_inj.mp h : Function.Injective UInt8.toNat)
    rw [List.map_map,List.map_flatMap,show l.val.map (UInt8.toNat ∘ fun b => b.val.toUInt8) = l.val.map (·.val) from List.map_congr_left fun b _ => back b]
    exact eq

/-- A name whose bytes make up a text. -/
theorem name_text {v : alloc.vec.Vec Std.U8} {r} (ran : alloc.string.String.from_utf8 v = ok r) (text_ : Text v.val) :
    ∃ s, r = .Ok s ∧ ∃ t, alloc.string.String.as_bytes s = ok t ∧ t.val = v.val := by
  have valid := (valid_iff (alloc.vec.Vec.deref v)).mpr (by rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val ..]; exact text_)
  unfold alloc.string.String.from_utf8 at ran
  have ran := just ran
  subst ran
  obtain ⟨t,made,back⟩ := Str.owned_borrow (alloc.vec.Vec.deref v) valid
  simp only [Str.Insts.AllocBorrowToOwnedString.to_owned,alloc.string.String.Insts.CoreConvertFromShared0Str.from] at made
  have some_ : String.fromUTF8? (Str.utf8 (alloc.vec.Vec.deref v)) = some t := by
    split at made
    · rename_i eq; rw [← just made]; exact eq
    · simp at made
  rw [some_]
  exact ⟨t,rfl,_,back,Slice.from_val ..⟩

theorem name_back {v : alloc.vec.Vec Std.U8} {s} (ran : alloc.string.String.from_utf8 v = ok (.Ok s)) : ∃ t, alloc.string.String.as_bytes s = ok t ∧ t.val = v.val := by
  have valid : (Str.utf8 (alloc.vec.Vec.deref v)).IsValidUTF8 := by
    by_contra no
    unfold alloc.string.String.from_utf8 String.fromUTF8? at ran
    rw [dite_eq_right no] at ran
    simp at ran
  have text_ := (valid_iff _).mp valid
  rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val ..] at text_
  obtain ⟨s',eq,h⟩ := name_text ran text_
  rw [core.result.Result.Ok.inj eq]; exact h

/-! ## The loop -/

/-- The backslash in front of the next byte, which is still in the name. -/
def held (escaped : Bool) : List Std.U8 := if escaped then [92#u8] else []

abbrev Iter := core.slice.iter.Iter Std.U8

def Goes (l : List Std.U8) : ControlFlow (Iter × alloc.vec.Vec Std.U8 × Bool) (Option String) → Prop
  | cont x => x.1.slice.val = l ∧ ∃ pre, x.2.1.val = pre ++ held x.2.2 ∧ bare l = (bare (held x.2.2 ++ l.drop x.1.i)).map (pre ++ ·)
  | done none => Text l → bare l = none
  | done (some s) => ∃ t, alloc.string.String.as_bytes s = ok t ∧ bare l = some t.val

theorem next_some {s : Slice Std.U8} {i : Nat} (lt : i < s.val.length) : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,lt]
  rfl

theorem next_none {s : Slice Std.U8} {i : Nat} (ge : ¬i < s.val.length) : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,ge]

theorem escaped_step {l : List Std.U8} {it : Iter} {v : alloc.vec.Vec Std.U8} {escaped : Bool} {r} (going : Goes l (cont (it,v,escaped)))
    (ran : escaped_literal_loop.body it v escaped = ok r) : Goes l r := by
  obtain ⟨rfl,pre,v_,same⟩ := going
  obtain ⟨s,i⟩ := it
  dsimp only at v_ same
  unfold escaped_literal_loop.body at ran
  by_cases lt : i < s.val.length
  swap
  · rw [next_none lt] at ran
    simp only [bind_ok,uncurry] at ran
    rw [List.drop_eq_nil_of_le (by omega),List.append_nil] at same
    have all : bare s.val = some v.val := by rw [same,v_]; cases escaped <;> simp [held,bare]
    obtain ⟨x,x_,ran⟩ := PartialLoop.bound ran
    cases x with
    | Ok t =>
      simp only [core.result.Result.ok,bind_ok] at ran
      have ran := just ran
      subst ran
      obtain ⟨u,u_,eq⟩ := name_back x_
      exact ⟨u,u_,by rw [eq]; exact all⟩
    | Err e =>
      simp only [core.result.Result.ok,bind_ok] at ran
      have ran := just ran
      subst ran
      rintro ⟨cs,eq⟩
      obtain ⟨t,no,_⟩ := name_text x_ (bare_text _ cs _ _ (Nat.le_refl _) eq all)
      simp at no
  rw [next_some lt] at ran
  simp only [bind_ok,uncurry] at ran
  rw [List.drop_eq_getElem_cons lt] at same
  generalize s.val[i] = x at *
  cases escaped with
  | true =>
    simp only [ite_true] at ran
    simp only [lift,alloc.vec.Vec.deref_mut,core.slice.Slice.last_mut,core.option.Try.branch_mut,bind_ok,uncurry] at ran
    have last_ : v.slice.val.getLast? = some 92#u8 := by
      rw [show v.slice.val = v.val from rfl,v_]; simp [held]
    rw [last_] at ran
    have ran := just ran
    subst ran
    refine ⟨rfl,pre ++ [x],?_,?_⟩
    · show (Slice.from _ _).val = _
      rw [Slice.from_val]
      show v.val.set (v.val.length-1) x = _
      rw [v_]
      simp [held]
    · rw [same]
      show Option.map _ (bare (92#u8::x::s.val.drop (i+1))) = _
      rw [bare_slash]
      show _ = Option.map _ (bare (s.val.drop (i+1)))
      cases bare (s.val.drop (i+1)) <;> simp
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    have same : bare s.val = Option.map (pre ++ ·) (bare (x::s.val.drop (i+1))) := same
    obtain ⟨b,b_,ran⟩ := PartialLoop.bound ran
    by_cases wild : x = 42#u8 ∨ x = 63#u8 ∨ x = 91#u8
    · have b_ : b = true := by
        split at b_
        · exact (just b_).symm
        · exact (just b_).symm
        · exact (just b_).symm
        · rename_i a b c
          rcases wild with h | h | h
          · exact absurd h a
          · exact absurd h b
          · exact absurd h c
      rw [b_,ite_eq_left rfl] at ran
      have ran := just ran
      subst ran
      intro _
      rw [same,bare_wild _ wild]; rfl
    · have b_ : b = false := by
        split at b_
        · exact absurd (.inl rfl) wild
        · exact absurd (.inr (.inl rfl)) wild
        · exact absurd (.inr (.inr rfl)) wild
        · exact (just b_).symm
      rw [b_,ite_eq_right (by simp)] at ran
      obtain ⟨w,w_,ran⟩ := PartialLoop.bound ran
      have w_ := PartialLoop.pushed _ w_
      have ran := just ran
      subst ran
      by_cases slash : x = 92#u8
      · refine ⟨rfl,pre,?_,?_⟩
        · dsimp only
          rw [w_,v_,slash]; simp [held]
        · dsimp only
          rw [same,slash]; simp [held]
      · refine ⟨rfl,pre ++ [x],?_,?_⟩
        · dsimp only
          rw [w_,v_]; simp [held,slash]
        · dsimp only
          rw [same,bare_plain _ (by simpa [Plain,slash] using wild)]
          simp only [slash,held,decide_false,Bool.false_eq_true,ite_false,List.nil_append]
          cases bare (s.val.drop (i+1)) <;> simp

/-- The name that Bald reads in a pattern, if all its wildcards are escaped. -/
theorem escaped_ok {s : Slice Std.U8} {r} (ran : escaped_literal s = ok r) : Goes s.val (done r) := by
  unfold escaped_literal at ran
  obtain ⟨it,it_,ran⟩ := PartialLoop.bound ran
  have it_ : (⟨s,0⟩ : Iter) = it := just it_
  subst it_
  unfold escaped_literal_loop at ran
  refine PartialLoop.returns (fun x => Goes s.val (cont x)) (fun r => Goes s.val (done r)) (fun x r going step => ?_) ⟨rfl,[],by simp [held,alloc.vec.Vec.with_capacity],by simp [held]⟩ ran
  obtain ⟨it,v,escaped⟩ := x
  have := escaped_step going step
  cases r <;> exact this

#print axioms escaped_ok
end SymbolUnescape
