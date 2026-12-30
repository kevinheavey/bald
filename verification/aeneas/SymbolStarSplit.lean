import SymbolStars

/-! Bald prepares a pattern with only stars by splitting its text there, and searches the parts one after the other. -/
open Aeneas Aeneas.Std Result ControlFlow bald_symbol_pattern
open core.iter.traits.iterator
open Relr.Dynamic.Script.Glob (Atom Language)
open SymbolClass SymbolClassStep SymbolGlob SymbolGlobLoop SymbolStars
namespace SymbolStarSplit
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev isStar := StarGlob.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
abbrev Parts := core.slice.iter.Split Std.U8 StarGlob.new.closure

def star (x : Std.U8) : Bool := decide (x = 42#u8)

theorem tested (l : List Std.U8) : (l.mapM fun x => do let (cut,_) ← isStar.call_mut () x; ok cut) = ok (l.map star) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons,ih]
    simp only [isStar,StarGlob.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut,bind_ok,uncurry,pure_ok,← bind_pure_comp,List.map_cons,star]
    rw [show (ok (decide (x = 42#u8)) >>= _ : Result (List Bool)) = _ from bind_tc_ok ..,bind_tc_ok]

/-- The parts that are left. -/
def rest (p : Parts) : List (List Std.U8) := match p.1 with
  | none => []
  | some s => cut s.val

/-- Up to the first star. -/
theorem cut_first (l : List Std.U8) : cut l = l.take ((l.map star).findIdx id)::if (l.map star).findIdx id < (l.map star).length then cut (l.drop ((l.map star).findIdx id+1)) else [] := by
  have none_ (b) (mem : b ∈ l.take ((l.map star).findIdx id)) : b ≠ 42#u8 := by
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.length_take,Nat.lt_min] at lt
    have := List.not_of_lt_findIdx lt.1
    simpa [star] using this
  split
  · rename_i lt
    have at_ : l[(l.map star).findIdx id]'(by simpa using lt) = 42#u8 := by
      have := List.findIdx_getElem (p := id) (w := lt)
      simpa [star] using this
    conv_lhs => rw [← List.take_append_drop ((l.map star).findIdx id) l,List.drop_eq_getElem_cons (by simpa using lt),at_]
    rw [cut_star,cut_none none_]; rfl
  · rename_i ge
    have all : l.take ((l.map star).findIdx id) = l := List.take_of_length_le (by have := Nat.not_lt.mp ge; rwa [List.length_map] at this)
    rw [all] at none_ ⊢
    exact cut_none none_

/-- From the last star. -/
theorem cut_last (l : List Std.U8) : cut l = (if (l.map star).reverse.findIdx id < (l.map star).length then cut (l.take (l.length-(l.map star).reverse.findIdx id-1)) else []) ++
    [l.drop (l.length-(l.map star).reverse.findIdx id)] := by
  simp only [← List.map_reverse]
  have le : (l.reverse.map star).findIdx id ≤ l.length := by simpa using List.findIdx_le_length (p := id) (xs := l.reverse.map star)
  have none_ (b) (mem : b ∈ l.drop (l.length-(l.reverse.map star).findIdx id)) : b ≠ 42#u8 := by
    rw [← List.mem_reverse,List.reverse_drop,show l.length-(l.length-(l.reverse.map star).findIdx id) = (l.reverse.map star).findIdx id by omega] at mem
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.length_take,Nat.lt_min] at lt
    have := List.not_of_lt_findIdx lt.1
    simpa [star] using this
  split
  · rename_i lt
    have lt : (l.reverse.map star).findIdx id < l.length := by simpa using lt
    have at_ : l[l.length-(l.reverse.map star).findIdx id-1]'(by omega) = 42#u8 := by
      have := List.findIdx_getElem (p := id) (xs := l.reverse.map star) (w := by simpa using lt)
      simp only [List.getElem_map,List.getElem_reverse,star,id,decide_eq_true_eq] at this
      rw [← this]; congr 1; omega
    conv_lhs => rw [← List.take_append_drop (l.length-(l.reverse.map star).findIdx id-1) l,List.drop_eq_getElem_cons (by omega),at_,
      show l.length-(l.reverse.map star).findIdx id-1+1 = l.length-(l.reverse.map star).findIdx id by omega]
    rw [cut_star,cut_none none_]
  · rename_i ge
    have all : l.drop (l.length-(l.reverse.map star).findIdx id) = l := by
      rw [show l.length-(l.reverse.map star).findIdx id = 0 by have := Nat.not_lt.mp ge; rw [List.length_map] at this; omega,List.drop_zero]
    rw [all] at none_ ⊢
    exact cut_none none_

theorem rest_if (c : Prop) [Decidable c] (s : Slice Std.U8) (f : StarGlob.new.closure) : rest (if c then some s else none,f) = if c then cut s.val else [] := by
  split <;> rfl

theorem next_ok {p : Parts} {r} (ran : core.slice.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next isStar p = ok r) :
    match rest p with
    | [] => r.1 = none ∧ rest r.2 = []
    | x::xs => ∃ s, r.1 = some s ∧ s.val = x ∧ rest r.2 = xs := by
  obtain ⟨o,f⟩ := p
  unfold core.slice.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next at ran
  cases o with
  | none => simp only [ok.injEq] at ran; subst ran; exact ⟨rfl,rfl⟩
  | some s =>
    dsimp only at ran
    rw [tested,bind_ok] at ran
    simp only [ok.injEq] at ran
    subst ran
    show match cut s.val with | [] => _ | x::xs => _
    rw [cut_first s.val]
    exact ⟨_,rfl,by simp,by rw [rest_if]; split <;> simp⟩

theorem next_back_ok {p : Parts} {r} (ran : core.slice.iter.Split.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedSlice.next_back isStar p = ok r) :
    if rest p = [] then r.1 = none ∧ rest r.2 = [] else ∃ s, r.1 = some s ∧ rest p = rest r.2 ++ [s.val] := by
  obtain ⟨o,f⟩ := p
  unfold core.slice.iter.Split.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedSlice.next_back at ran
  cases o with
  | none => simp only [ok.injEq] at ran; subst ran; exact ⟨rfl,rfl⟩
  | some s =>
    dsimp only at ran
    rw [tested,bind_ok] at ran
    simp only [ok.injEq] at ran
    subst ran
    rw [ite_eq_right (show rest (some s,f) ≠ [] from cut_ne s.val)]
    refine ⟨_,rfl,?_⟩
    rw [rest_if]
    show cut s.val = _
    rw [cut_last s.val]
    split <;> simp

/-- The iterator over the parts gives those that are left. -/
theorem yields : ∀ (n : Nat) (p : Parts), (rest p).length ≤ n →
    ∃ l : List (Slice Std.U8), l.map (·.val) = rest p ∧ (core.slice.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedASlice isStar).Yields p l := by
  have go (p : Parts) : ∃ r, core.slice.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next isStar p = ok r := by
    obtain ⟨o,f⟩ := p
    unfold core.slice.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
    cases o with
    | none => exact ⟨_,rfl⟩
    | some s => dsimp only; rw [tested,bind_ok]; exact ⟨_,rfl⟩
  intro n
  induction n with
  | zero =>
    intro p short
    obtain ⟨⟨o,q⟩,ran⟩ := go p
    have := next_ok ran
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp short)] at this ⊢
    obtain ⟨rfl,_⟩ := this
    exact ⟨[],rfl,.nil ran⟩
  | succ n ih =>
    intro p short
    obtain ⟨⟨o,q⟩,ran⟩ := go p
    have := next_ok ran
    rcases is_ : rest p with _ | ⟨x,xs⟩
    · rw [is_] at this
      obtain ⟨rfl,_⟩ := this
      exact ⟨[],rfl,.nil ran⟩
    · rw [is_] at this short
      obtain ⟨s,rfl,rfl,eq⟩ := this
      obtain ⟨l,l_,more⟩ := ih q (by rw [eq]; simpa using short)
      exact ⟨s::l,by rw [List.map_cons,l_,eq],.cons ran more⟩

theorem just {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem cut_length (l : List Std.U8) : (cut l).length ≤ l.length+1 := by
  induction l with
  | nil => simp [cut]
  | cons x l ih =>
    unfold cut
    split
    · simpa using ih
    · split
      · rename_i eq; rw [eq] at ih; simp at ih ⊢; omega
      · simp

/-- What a pattern with only stars keeps of its text. -/
def Kept (l : List Std.U8) (g : StarGlob) : Prop :=
  (∃ t, alloc.string.String.as_bytes g.text = ok t ∧ t.val = l) ∧ ∃ first ms last, cut l = first::(ms ++ [last]) ∧ g.prefix.val = first.length ∧ g.suffix.val = last.length ∧
    g.pieces.val.map (·.val) = ms.filter fun m => !m.isEmpty

theorem owned {s : Str} {t : String} (ran : Str.Insts.AllocBorrowToOwnedString.to_owned s = ok t) : alloc.string.String.as_bytes t = ok s := by
  by_cases valid : s.utf8.IsValidUTF8
  · obtain ⟨u,one,two⟩ := Str.owned_borrow s valid
    rw [one] at ran
    simp only [ok.injEq] at ran
    rw [← ran]; exact two
  · simp only [Str.Insts.AllocBorrowToOwnedString.to_owned,alloc.string.String.Insts.CoreConvertFromShared0Str.from,String.fromUTF8?] at ran
    unfold Str.utf8 at valid
    rw [dite_eq_right valid] at ran
    simp at ran

theorem new_ok {s : Str} {g : StarGlob} (two : 2 ≤ (cut (Slice.val s)).length) (ran : StarGlob.new s = ok g) : Kept (Slice.val s) g := by
  unfold StarGlob.new at ran
  simp only [core.str.Str.as_bytes,core.slice.Slice.split,bind_ok] at ran
  obtain ⟨s',s_,ran⟩ := PartialLoop.bound ran
  obtain rfl : s = s' := just s_
  obtain ⟨⟨o,p1⟩,one_,ran⟩ := PartialLoop.bound ran
  have one_ := next_ok one_
  have start_ : rest (some s,()) = cut (Slice.val s) := rfl
  rw [start_] at one_
  rcases is_ : cut (Slice.val s) with _ | ⟨first,more⟩
  · exact absurd is_ (cut_ne _)
  rw [is_] at one_ two
  obtain ⟨s1,rfl,rfl,left_⟩ := one_
  simp only [uncurry,core.option.Option.unwrap_or_default,bind_ok] at ran
  obtain ⟨⟨o,p2⟩,two_,ran⟩ := PartialLoop.bound ran
  have two_ := next_back_ok two_
  rw [left_,ite_eq_right (by rintro rfl; simp at two)] at two_
  obtain ⟨s2,rfl,more_⟩ := two_
  simp only [uncurry,core.option.Option.unwrap_or_default,bind_ok] at ran
  obtain ⟨t,t_,ran⟩ := PartialLoop.bound ran
  obtain ⟨parts,parts_,gives⟩ := yields _ p2 (Nat.le_refl _)
  have few : parts.length ≤ (Slice.val s).length := by
    have := cut_length (Slice.val s)
    rw [is_,more_,← parts_] at this
    simp at this; omega
  have gives := (gives.filter StarGlob.new.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SliceU8Bool () (fun m => !m.val.isEmpty) (fun m _ => by
      simp [StarGlob.new.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SliceU8Bool.call_mut,core.slice.Slice.is_empty]
      cases m.val <;> rfl)).map
    StarGlob.new.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Finder () id (fun m _ => by
      simp [StarGlob.new.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Finder.call_mut,memchr_1.memmem.Finder.new,memchr_1.memmem.Finder.into_owned])
  obtain ⟨v,collected,v_⟩ := gives.collect (by rw [List.length_map]; exact (List.length_filter_le _ _).trans (few.trans s.property))
  simp only [Iterator.filter.default,Iterator.map.default,bind_ok] at ran
  rw [collected,bind_ok] at ran
  have ran := just ran
  subst ran
  refine ⟨⟨s,owned t_,rfl⟩,s1.val,rest p2,s2.val,by rw [is_,show more = rest p2 ++ [s2.val] from more_],Slice.len_val _,Slice.len_val _,?_⟩
  dsimp only
  rw [v_,← parts_,List.filter_map]
  simp [Function.comp_def]

/-! ## Matching -/

/-- A sum in either overflow mode. -/
theorem sum_val {x y z : Std.Usize} (room : x.val+y.val ≤ Std.Usize.max) (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) : z.val = x.val+y.val := by
  obtain ⟨w,plus_,wrap_,w_⟩ := Straight.plusSize x y room
  rcases h with h | h
  · rw [plus_] at h; rw [← just h]; exact w_
  · rw [wrap_] at h; rw [← just h]; exact w_

/-- As `sum_val`, for a difference. -/
theorem less_val {x y z : Std.Usize} (room : y.val ≤ x.val) (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) : z.val = x.val-y.val := by
  obtain ⟨w,minus_,wrap_,w_⟩ := Straight.minusSize x y room
  rcases h with h | h
  · rw [minus_] at h; rw [← just h]; exact w_
  · rw [wrap_] at h; rw [← just h]; exact w_

/-- The first place of a text, if it has one. -/
def Found (m w : List Std.U8) : Option Std.Usize → Prop
  | none => ∀ i ≤ w.length, ¬m <+: w.drop i
  | some i => i.val ≤ w.length ∧ m <+: w.drop i.val ∧ ∀ j < i.val, ¬m <+: w.drop j

theorem find_ok {f : memchr_1.memmem.Finder} {s : Slice Std.U8} {r} (ran : memchr_1.memmem.Finder.find f s = ok r) : Found f.val s.val r := by
  unfold memchr_1.memmem.Finder.find at ran
  have ran := just ran
  subst ran
  split
  · rename_i h
    intro i le pre
    have := List.find?_eq_none.mp h i (List.mem_range.mpr (by omega))
    exact this (by simpa [List.isPrefixOf_iff_prefix] using pre)
  · rename_i j h
    obtain ⟨here,lt,before⟩ := List.find?_range_eq_some.mp h
    have lt := List.mem_range.mp lt
    refine ⟨by simp; omega,by simpa [List.isPrefixOf_iff_prefix] using here,fun k less => ?_⟩
    have := before k (by simpa using less)
    intro pre
    rw [List.isPrefixOf_iff_prefix.mpr pre] at this
    simp at this

abbrev Iter := core.slice.iter.Iter memchr_1.memmem.Finder

/-- The search goes on, or ends with the right answer. -/
def Goes (ms : Slice memchr_1.memmem.Finder) (w : List Std.U8) : ControlFlow (Iter × Slice Std.U8) Bool → Prop
  | cont x => x.1.slice = ms ∧ (InOrder ((ms.val.drop x.1.i).map (·.val)) x.2.val ↔ InOrder (ms.val.map (·.val)) w)
  | done b => b = true ↔ InOrder (ms.val.map (·.val)) w

theorem loop_step {ms : Slice memchr_1.memmem.Finder} {i : Nat} {v : Slice Std.U8} {w : List Std.U8} {r}
    (same : InOrder ((ms.val.drop i).map (·.val)) v.val ↔ InOrder (ms.val.map (·.val)) w) (ran : StarGlob.matches_loop.body ⟨ms,i⟩ v = ok r) : Goes ms w r := by
  unfold StarGlob.matches_loop.body core.slice.iter.IteratorSliceIter.next at ran
  by_cases lt : i < ms.val.length
  swap
  · rw [dite_eq_right (by simpa using lt)] at ran
    simp only [bind_ok,uncurry] at ran
    have ran := just ran
    subst ran
    rw [List.drop_eq_nil_of_le (by omega)] at same
    exact ⟨fun _ => same.mp trivial,fun _ => rfl⟩
  rw [dite_eq_left (by simpa using lt)] at ran
  simp only [bind_ok,uncurry] at ran
  rw [List.drop_eq_getElem_cons lt,List.map_cons] at same
  obtain ⟨o,o_,ran⟩ := PartialLoop.bound ran
  have found := find_ok o_
  rcases o with _ | at_
  · have ran := just ran
    subst ran
    simp only [Goes,Bool.false_eq_true,false_iff]
    rw [← same]
    rintro ⟨a,b,eq,_⟩
    exact found a.length (by rw [eq]; simp) (by rw [eq,List.drop_left]; exact ⟨b,rfl⟩)
  · obtain ⟨le,here,before⟩ := found
    simp only [memchr_1.memmem.Finder.needle,bind_ok] at ran
    have len_ : (Slice.len ms[i]).val = (ms.val[i]).val.length := Slice.len_val _
    have fits : at_.val+(ms.val[i]).val.length ≤ v.val.length := by
      have := here.length_le
      rw [List.length_drop] at this
      show at_.val+(ms[i]).val.length ≤ _
      omega
    obtain ⟨z,z_,ran⟩ := PartialLoop.bound ran
    have z_ := sum_val (x := at_) (y := Slice.len ms[i]) (by rw [len_]; have := v.property; scalar_tac) (by first | exact .inl z_ | exact .inr z_)
    rw [len_] at z_
    rw [from_eq (by omega),bind_ok] at ran
    have ran := just ran
    subst ran
    refine ⟨rfl,?_⟩
    dsimp only
    rw [← same,in_order_first (m := (ms.val[i]).val) here before,show (v.drop z).val = v.val.drop z.val by simp,z_]

theorem loop_ok {ms : Slice memchr_1.memmem.Finder} {w : Slice Std.U8} {b : Bool} (ran : StarGlob.matches_loop ⟨ms,0⟩ w = ok b) :
    b = true ↔ InOrder (ms.val.map (·.val)) w.val := by
  unfold StarGlob.matches_loop at ran
  refine PartialLoop.returns (fun x => Goes ms w.val (cont x)) (fun b => Goes ms w.val (done b)) (fun x r going step => ?_) ⟨rfl,by simp⟩ ran
  obtain ⟨⟨s,i⟩,v⟩ := x
  obtain ⟨rfl,same⟩ := going
  have := loop_step same step
  cases r <;> exact this

/-- The text of the parts. -/
def glue : List (List Std.U8) → List Std.U8
  | [] => []
  | [p] => p
  | p::ps => p ++ 42#u8::glue ps

theorem glue_cut (l : List Std.U8) : glue (cut l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold cut
    rcases h : cut l with _ | ⟨p,_ | ⟨q,ps⟩⟩
    · exact absurd h (cut_ne l)
    all_goals
      rw [h] at ih
      split
      · rename_i star; subst star; rw [← ih]; rfl
      · rw [← ih]; rfl

theorem glue_last (ps : List (List Std.U8)) (q : List Std.U8) : ∃ u, glue (ps ++ [q]) = u ++ q := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨u,eq⟩ := ih
    exact ⟨p ++ 42#u8::u,by rw [show glue (p::ps ++ [q]) = p ++ 42#u8::glue (ps ++ [q]) by cases ps <;> rfl,eq]; simp⟩

theorem stars_ok {l : List Std.U8} {g : StarGlob} {s : Slice Std.U8} {b : Bool} (kept : Kept l g) (plain : ∀ b ∈ l, b = 42#u8 ∨ Plain b)
    (ran : StarGlob.matches g s = ok b) : b = true ↔ Language (text (txt l)) (txt s.val) := by
  obtain ⟨⟨t,t_,rfl⟩,first,ms,last,cut_,prefix_,suffix_,pieces_⟩ := kept
  rw [shape_cut plain,cut_,starred]
  unfold StarGlob.matches at ran
  rw [t_,bind_ok] at ran
  have ends : t.val.take first.length = first ∧ t.val.drop (t.val.length-last.length) = last := by
    have whole := glue_cut t.val
    rw [cut_] at whole
    constructor
    · rw [show glue (first::(ms ++ [last])) = first ++ 42#u8::glue (ms ++ [last]) by cases ms <;> rfl] at whole
      rw [← whole,List.take_left]
    · obtain ⟨u,eq⟩ := glue_last (first::ms) last
      rw [List.cons_append,whole] at eq
      rw [eq,List.length_append,Nat.add_sub_cancel,List.drop_left]
  obtain ⟨p,p_,ran⟩ := PartialLoop.bound ran
  have p_ := to_ok p_
  rw [prefix_,ends.1] at p_
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ p rfl,bind_ok] at ran
  have starts : (s.val.take p.length = p.val) ↔ ∃ v, s.val = first ++ v := by
    rw [show p.length = first.length from congrArg List.length p_,p_]
    constructor
    · exact fun h => ⟨s.val.drop first.length,by conv_lhs => rw [← List.take_append_drop first.length s.val,h]⟩
    · rintro ⟨v,eq⟩; rw [eq,List.take_left]
  split at ran
  swap
  · rename_i no
    simp only [core.option.Option.and_then,bind_ok] at ran
    rw [← just ran]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨v,_,eq,_⟩
    exact no (starts.mpr ⟨v,eq⟩)
  rename_i yes
  obtain ⟨v,v_⟩ := starts.mp yes
  have left_ : (s.cutAt p.length).2.val = v := by
    simp [Slice.cutAt,show p.length = first.length from congrArg List.length p_,v_]
  obtain ⟨o,o_,ran⟩ := PartialLoop.bound ran
  simp only [core.option.Option.and_then,StarGlob.matches.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8OptionShared3SliceU8.call_once,uncurry] at o_
  have small : g.suffix.val ≤ (Slice.len t).val := by
    rw [suffix_,Slice.len_val]
    have := congrArg List.length ends.2
    rw [List.length_drop] at this
    show _ ≤ t.val.length
    omega
  obtain ⟨z,z_,o_⟩ := PartialLoop.bound o_
  have z_ := less_val (x := Slice.len t) (y := g.suffix) small (by first | exact .inl z_ | exact .inr z_)
  rw [from_eq (by rw [z_,Slice.len_val]; exact Nat.sub_le _ _),bind_ok] at o_
  have tail_ : (t.drop z).val = last := by
    rw [show (t.drop z).val = t.val.drop z.val by simp,z_,Slice.len_val,suffix_]; exact ends.2
  rw [core.slice.Slice.strip_suffix_u8 _ _ _ (t.drop z) rfl] at o_
  have o_ := just o_
  have ends_ : ((s.cutAt p.length).2.val.drop ((s.cutAt p.length).2.length-(t.drop z).length) = (t.drop z).val) ↔ ∃ mid, v = mid ++ last := by
    rw [show (s.cutAt p.length).2.length = v.length from congrArg List.length left_,show (t.drop z).length = last.length from congrArg List.length tail_,left_,tail_]
    constructor
    · exact fun h => ⟨v.take (v.length-last.length),by conv_lhs => rw [← List.take_append_drop (v.length-last.length) v,h]⟩
    · rintro ⟨mid,rfl⟩; rw [List.length_append,Nat.add_sub_cancel,List.drop_left]
  rw [v_]
  split at o_
  swap
  · rename_i no
    subst o_
    rw [← just ran]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨v',mid,eq,eq',_⟩
    exact no (ends_.mpr ⟨mid,by rw [List.append_cancel_left eq]; exact eq'⟩)
  rename_i fits
  obtain ⟨mid,rfl⟩ := ends_.mp fits
  subst o_
  obtain ⟨iter,iter_,ran⟩ := PartialLoop.bound ran
  have iter_ : (⟨alloc.vec.Vec.deref g.pieces,0⟩ : Iter) = iter := just iter_
  subst iter_
  rw [loop_ok ran,show (alloc.vec.Vec.deref g.pieces).val = g.pieces.val from Slice.from_val ..,pieces_,in_order_filter]
  have mid_ : (((s.cutAt p.length).2.cutAt ((s.cutAt p.length).2.length-(t.drop z).length)).1).val = mid := by
    have : ((s.cutAt p.length).2.cutAt ((s.cutAt p.length).2.length-(t.drop z).length)).1.val =
        (s.cutAt p.length).2.val.take ((s.cutAt p.length).2.length-(t.drop z).length) := by simp [Slice.cutAt]
    rw [this,show (s.cutAt p.length).2.length = (mid ++ last).length from congrArg List.length left_,show (t.drop z).length = last.length from congrArg List.length tail_,
      left_,List.length_append,Nat.add_sub_cancel,List.take_left]
  rw [mid_]
  constructor
  · exact fun h => ⟨_,mid,rfl,rfl,h⟩
  · rintro ⟨v,mid',eq,eq',h⟩
    rw [← List.append_cancel_left eq] at eq'
    rw [List.append_cancel_right eq']; exact h

#print axioms stars_ok
end SymbolStarSplit
