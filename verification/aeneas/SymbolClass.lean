import SymbolPattern
import LinkReferenceDynamicVersionPattern
import PartialLoop

/-! Bald reads the classes of a pattern as the Lean linker does. -/
open Aeneas Aeneas.Std Result bald_symbol_pattern bald_symbol_class
open LinkReference.Dynamic (VersionPattern)
open LinkReference.Dynamic.VersionPattern (byte member Member group)
namespace SymbolClass
set_option linter.unusedSimpArgs false

/-- A byte as the character that the Lean linker has for it. -/
def ch (b : Std.U8) : Char := Char.ofNat b.val

theorem ch_nat (b : Std.U8) : (ch b).toNat = b.val := by
  have : b.val < 256 := b.hBounds
  have valid : b.val.isValidChar := Or.inl (by omega)
  simp [ch,Char.ofNat,valid,Char.toNat,Char.ofNatAux]

theorem ch_eq {b : Std.U8} {c : Char} : ch b = c ↔ b.val = c.toNat := by
  rw [← ch_nat,Char.toNat_inj]

abbrev txt (l : List Std.U8) : List Char := l.map ch

theorem byte_cons (c : Char) (cs : List Char) : byte (c::cs) =
    if c = '[' ∧ cs.head? = some '.' then if cs[2]? = some '.' ∧ cs[3]? = some ']' then cs[1]?.map (·,cs.drop 4) else none
    else if c = '\\' then cs.head?.map (·,cs.tail) else some (c,cs) := by
  rcases cs with _ | ⟨x1,_ | ⟨x2,_ | ⟨x3,_ | ⟨x4,cs⟩⟩⟩⟩ <;> unfold byte
  all_goals split <;> simp_all <;> grind

/-- The value of a number in a pattern of the translation. -/
theorem lit {n : Nat} : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := by simp [UScalar.val]

theorem ch_lit {n : Nat} : ch ⟨BitVec.ofNat 8 n⟩ = Char.ofNat (n % 256) := by rw [ch,lit]

theorem len_ge {s : Slice Std.U8} {n : Std.Usize} : s.len ≥ n ↔ n.val ≤ s.val.length := by
  rw [ge_iff_le,UScalar.le_equiv,Slice.len_val]

theorem len_eq {s : Slice Std.U8} {n : Std.Usize} : s.len = n ↔ s.val.length = n.val := by
  rw [UScalar.eq_equiv,Slice.len_val]

/-- What the bytes of a text start with, and how many of them it takes. -/
def ByteRead (l : List Std.U8) : Option (Std.U8 × Std.Usize) → Prop
  | none => byte (txt l) = none
  | some (b,n) => 0 < n.val ∧ n.val ≤ l.length ∧ byte (txt l) = some (ch b,txt (l.drop n.val))

theorem class_byte_ok {s : Slice Std.U8} {r} (ran : class_byte s = ok r) : ByteRead s.val r := by
  unfold class_byte at ran
  simp only [len_ge,len_eq] at ran
  rcases h : s.val with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,l⟩⟩⟩⟩⟩
  all_goals simp [h,Slice.index_usize] at ran
  all_goals clear h
  · subst ran; rfl
  all_goals
    repeat' split at ran
    all_goals (simp only [ok.injEq] at ran; subst ran)
    all_goals simp_all [ByteRead,byte_cons,ch_eq,UScalar.eq_equiv,lit]

/-- What the text after the first byte of a member makes of it. -/
def tailed (low : Char) (tail : List Char) : Member :=
  match tail with
  | '-'::']'::_ => .range low low tail
  | ['-'] => .cut low
  | '-'::more => match byte more with
    | some (high,rest) => .range low high rest
    | none => .unknown (VersionPattern.collated more)
  | _ => .range low low tail

theorem tailed_one {low c : Char} {cs : List Char} (h : c ≠ '-') : tailed low (c::cs) = .range low low (c::cs) := by
  unfold tailed
  split <;> simp_all

theorem tailed_two {low c : Char} {cs : List Char} (h : c ≠ ']') : tailed low ('-'::c::cs) = match byte (c::cs) with
    | some (high,rest) => .range low high rest
    | none => .unknown (VersionPattern.collated (c::cs)) := by
  unfold tailed
  split <;> simp_all

/-- What a member is that is not a named class. -/
def plain (cs : List Char) : Member :=
  match cs with
  | '['::'='::c::'='::']'::rest => .range c c rest
  | _ => match byte cs with
    | none => .unknown (VersionPattern.collated cs)
    | some (low,tail) => tailed low tail

/-- What the member at the start of a text is, and how many bytes it takes. -/
def MemberRead (l : List Std.U8) : ClassMember → Prop
  | .Range low high n => 0 < n.val ∧ n.val ≤ l.length ∧ plain (txt l) = .range (ch low) (ch high) (txt (l.drop n.val))
  | .Open low => plain (txt l) = .cut (ch low)
  | .Broken at_ => at_.val ≤ l.length ∧ plain (txt l) = .unknown (VersionPattern.collated (txt (l.drop at_.val)))

theorem ne_ok (o : Option Std.U8) (b : Std.U8) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU8)) o (some b) = ok (decide (o ≠ some b)) := by
  cases o <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,UScalar.eq_equiv]

theorem eq_ok (o : Option Std.U8) (b : Std.U8) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some b) = ok (decide (o = some b)) := by
  cases o <;> simp [core.option.PartialEqOption.eq]

theorem from_ok {s t : Slice Std.U8} {i : Std.Usize}
    (ran : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s {start := i} = ok t) :
    t.val = s.val.drop i.val ∧ i.val ≤ s.val.length := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at ran
  split at ran <;> simp at ran
  subst ran; simp [*]

theorem from_eq {s : Slice Std.U8} {i : Std.Usize} (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s {start := i} = ok (s.drop i) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,h]

theorem plain_else {cs : List Char} (other : ∀ c rest, cs ≠ '['::'='::c::'='::']'::rest) : plain cs = match byte cs with
    | none => .unknown (VersionPattern.collated cs)
    | some (low,tail) => tailed low tail := by
  unfold plain
  split
  · exact absurd rfl (other _ _)
  · rfl

theorem get_drop {l : List Std.U8} {n : Nat} : l[n]? = (l.drop n).head? := by simp

theorem get_ok (s : Slice Std.U8) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i = ok s.val[i.val]? := rfl

set_option hygiene false in
/-- What follows the first byte, for a text without an equivalence class. -/
local macro "finish_member" : tactic => `(tactic| (
  obtain ⟨o,byte_,ran⟩ := PartialLoop.bound ran
  have here := class_byte_ok byte_
  rcases o with _ | ⟨first,len⟩
  · simp only [ok.injEq] at ran
    subst ran
    simp only [ByteRead] at here
    simp [MemberRead,plain_else other,here]
  obtain ⟨pos,room,here⟩ := here
  have at_ : s.val[len.val]? = (s.val.drop len.val).head? := get_drop
  simp only [uncurry,get_ok,bind_ok] at ran
  rcases rest_ : s.val.drop len.val with _ | ⟨x,rest⟩
  · simp [at_,rest_] at ran
    subst ran
    simp [MemberRead,plain_else other,here,rest_,pos,room,tailed]
  have long : s.val.length = len.val+1+rest.length := by
    have := congrArg List.length rest_
    simp at this; omega
  have size := s.property
  obtain ⟨z,plus_,wrap_,z_⟩ := Straight.plusSize len 1#usize (by simp; scalar_tac)
  have z_ : z.val = len.val+1 := by simpa using z_
  have rest' : s.val.drop z.val = rest := by rw [z_,← List.drop_drop,rest_]; rfl
  have next : s.val[z.val]? = rest.head? := by rw [get_drop,rest']
  simp only [at_,rest_,List.head?_cons] at ran
  simp only [lift,plus_,wrap_,bind_ok] at ran
  simp only [next,len_eq] at ran
  try simp only [Option.some.injEq] at ran
  by_cases dash : x = 45#u8
  swap
  · simp [dash] at ran
    subst ran
    have : ch x ≠ '-' := by rw [ne_eq,ch_eq]; simpa [UScalar.eq_equiv] using dash
    simp only [MemberRead,plain_else other,here,rest_,pos,room,true_and,List.map_cons,tailed_one this]
  subst dash
  have hyphen : ch 45#u8 = '-' := rfl
  simp only [ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false] at ran
  rcases rest with _ | ⟨y,rest⟩
  · rw [ite_eq_right (by simp),ite_eq_left (by rw [eq_comm,len_eq,long,z_]; rfl)] at ran
    simp only [ok.injEq] at ran
    subst ran
    simp [MemberRead,plain_else other,here,rest_,hyphen,tailed]
  by_cases close : y = 93#u8
  · subst close
    simp at ran
    subst ran
    have : ch 93#u8 = ']' := rfl
    simp [MemberRead,plain_else other,here,rest_,pos,room,hyphen,this,tailed]
  rw [ite_eq_right (by simp [close]),ite_eq_right (by rw [eq_comm,len_eq,long,z_]; simp),from_eq (by rw [z_,long]; omega),bind_ok] at ran
  have open_ : ch y ≠ ']' := by rw [ne_eq,ch_eq]; simpa [UScalar.eq_equiv] using close
  have said : plain (txt s.val) = match byte (txt (y::rest)) with
      | some (high,rest) => .range (ch first) high rest
      | none => .unknown (VersionPattern.collated (txt (y::rest))) := by
    simp only [plain_else other,here,rest_,hyphen,List.map_cons,tailed_two open_]
  obtain ⟨o,byte',ran⟩ := PartialLoop.bound ran
  have there := class_byte_ok byte'
  rw [show (s.drop z).val = s.val.drop z.val by simp,rest'] at there
  rcases o with _ | ⟨last,more⟩
  · simp only [ok.injEq] at ran
    subst ran
    simp only [ByteRead] at there
    simp only [MemberRead,said,there,rest',and_true]
    omega
  obtain ⟨pos',room',there⟩ := there
  obtain ⟨w,plus',wrap',w_⟩ := Straight.plusSize z more (by simp at room'; scalar_tac)
  simp only [lift,plus',wrap',bind_ok,ok.injEq] at ran
  subst ran
  simp only [MemberRead,said,there,w_,← List.drop_drop,rest',and_true]
  simp at room' long
  omega
))

theorem class_member_ok {s : Slice Std.U8} {r} (ran : class_member s = ok r) : MemberRead s.val r := by
  unfold class_member at ran
  simp only [len_ge,ne_ok,eq_ok,bind_ok] at ran
  by_cases eqv : ∃ c rest, s.val = (91#uscalar : Std.U8)::(61#uscalar : Std.U8)::c::(61#uscalar : Std.U8)::(93#uscalar : Std.U8)::rest
  · obtain ⟨c,rest,eqv⟩ := eqv
    simp [eqv,Slice.index_usize] at ran
    subst ran
    simp [MemberRead,eqv,plain,ch_lit]
  have other : ∀ c rest, txt s.val ≠ '['::'='::c::'='::']'::rest := by
    intro c rest eq
    apply eqv
    rcases h : s.val with _ | ⟨x0,_ | ⟨x1,_ | ⟨x2,_ | ⟨x3,_ | ⟨x4,l⟩⟩⟩⟩⟩ <;> simp [h,ch_eq] at eq
    exact ⟨x2,l,by simp [UScalar.eq_equiv,lit,eq]⟩
  split at ran
  · rename_i long
    have long : 5 ≤ s.val.length := by simpa using long
    obtain ⟨a,a_,ran⟩ := PartialLoop.bound ran
    split at ran
    swap
    · finish_member
    obtain ⟨b,b_,ran⟩ := PartialLoop.bound ran
    split at ran
    swap
    · finish_member
    obtain ⟨d,d_,ran⟩ := PartialLoop.bound ran
    split at ran
    swap
    · finish_member
    obtain ⟨e,e_,ran⟩ := PartialLoop.bound ran
    split at ran
    swap
    · finish_member
    rcases h : s.val with _ | ⟨x0,_ | ⟨x1,_ | ⟨x2,_ | ⟨x3,_ | ⟨x4,l⟩⟩⟩⟩⟩ <;> simp [h] at long
    simp [Slice.index_usize,h] at a_ b_ d_ e_
    exact absurd ⟨x2,l,by simp [h,a_,b_,d_,e_]⟩ eqv
  · finish_member

/-! ## Collating symbols -/

theorem pure_ok {α : Type} (x : α) : (pure x : Result α) = ok x := rfl

theorem go_cons (x : Std.U8) (l : List Std.U8) : VersionPattern.collated.go (txt (x::l)) =
    if (x::l).take 2 = [46#u8,93#u8] then some (txt (l.drop 1)) else VersionPattern.collated.go (txt l) := by
  rcases l with _ | ⟨y,l⟩
  · simp [VersionPattern.collated.go]
  · by_cases h : ch x = '.' ∧ ch y = ']'
    · have : x = 46#u8 ∧ y = 93#u8 := by simpa [ch_eq,UScalar.eq_equiv] using h
      obtain ⟨rfl,rfl⟩ := this
      rfl
    · have : ¬(x = 46#u8 ∧ y = 93#u8) := fun g => h (by obtain ⟨rfl,rfl⟩ := g; exact ⟨rfl,rfl⟩)
      rw [ite_eq_right (by simpa using this)]
      simp only [List.map_cons]
      rw [VersionPattern.collated.go.eq_def]
      split <;> simp_all

/-- Where a collating symbol ends, after its first two bytes. -/
def CloseRead (l : List Std.U8) : Option Std.Usize → Prop
  | none => VersionPattern.collated.go (txt l) = none
  | some n => n.val+2 ≤ l.length ∧ VersionPattern.collated.go (txt l) = some (txt (l.drop (n.val+2)))

theorem closes (u : Unit) (s : Slice Std.U8) : collating_symbol.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool.call_mut u s =
    ok (decide (s.val = [46#u8,93#u8]),()) := by
  rcases h : s.val with _ | ⟨x,_ | ⟨y,_ | ⟨z,l⟩⟩⟩ <;>
    simp [collating_symbol.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool.call_mut,core.array.equality.SliceArray.eq,h,List.allM,UScalar.eq_equiv]
  by_cases a : x.val = 46 <;> by_cases b : y.val = 93 <;> simp [a,b,pure_ok]

open core.iter.traits.iterator in
theorem close_at {l : Slice Std.U8} {w : core.slice.iter.Windows Std.U8} {r}
    (cut : core.slice.Slice.windows l 2#usize = ok w)
    (ran : Iterator.position.default (IteratorWindows Std.U8) collating_symbol.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool w () = ok r) :
    CloseRead l.val r.1 := by
  unfold Iterator.position.default at ran
  refine PartialLoop.returns (fun (s : core.slice.iter.Windows Std.U8 × Unit × Std.Usize) => s.1.width = 2#usize ∧ s.1.rest.val = l.val.drop s.2.2.val ∧
      VersionPattern.collated.go (txt l.val) = VersionPattern.collated.go (txt (l.val.drop s.2.2.val)))
    (fun (r : Option Std.Usize × core.slice.iter.Windows Std.U8) => CloseRead l.val r.1) ?_ ?_ ran
  · clear ran
    rintro ⟨⟨rest,width,_⟩,_,j⟩ r ⟨two,left,same⟩ ran
    dsimp only at two left same
    subst two
    simp only [Iterator.positionStep,core.slice.iter.IteratorWindows.next,closes,uncurry] at ran
    by_cases more : 2 ≤ rest.val.length
    · rw [ite_eq_left (by simpa using more)] at ran
      simp only [bind_ok,uncurry,Slice.from_val] at ran
      have long : j.val+2 ≤ l.val.length := by rw [left] at more; simp at more; omega
      rcases rest_ : rest.val with _ | ⟨x,t⟩
      · simp [rest_] at more
      have t_ : t = l.val.drop (j.val+1) := by rw [← List.drop_drop,← left,rest_]; rfl
      have here := go_cons x t
      rw [← left,rest_] at same
      split at ran
      · rename_i hit
        simp only [ok.injEq] at ran
        subst ran
        refine ⟨long,?_⟩
        rw [same,here,ite_eq_left (by simpa [rest_] using hit),t_,List.drop_drop]
      · rename_i miss
        obtain ⟨z,plus_,_,z_⟩ := Straight.plusSize j 1#usize (by have := l.property; simp; scalar_tac)
        rw [plus_,bind_ok] at ran
        simp only [ok.injEq] at ran
        subst ran
        have z_ : z.val = j.val+1 := by simpa using z_
        refine ⟨rfl,?_,?_⟩
        · simp [z_,t_,rest_]
        · rw [same,here,ite_eq_right (by simpa [rest_] using miss),t_]; simp only [z_]
    · rw [ite_eq_right (by simpa using more)] at ran
      simp at ran
      subst ran
      show _ = none
      rw [same,← left]
      rcases h : rest.val with _ | ⟨x,_ | ⟨y,l⟩⟩ <;> simp [h,VersionPattern.collated.go] at more ⊢
  · simp [core.slice.Slice.windows] at cut
    subst cut
    simp

/-- A collating symbol, and how many bytes it takes. -/
def SymbolRead (l : List Std.U8) : Option Std.Usize → Prop
  | none => VersionPattern.collated (txt l) = none
  | some n => 0 < n.val ∧ n.val ≤ l.length ∧ VersionPattern.collated (txt l) = some (txt (l.drop n.val))

theorem collated_cons (l : List Std.U8) : VersionPattern.collated (txt l) =
    if l.take 2 = [91#u8,46#u8] then VersionPattern.collated.go (txt (l.drop 2)) else none := by
  rcases l with _ | ⟨x,_ | ⟨y,l⟩⟩
  · rfl
  · simp [VersionPattern.collated]
  · by_cases h : ch x = '[' ∧ ch y = '.'
    · have : x = 91#u8 ∧ y = 46#u8 := by simpa [ch_eq,UScalar.eq_equiv] using h
      obtain ⟨rfl,rfl⟩ := this
      rfl
    · have : ¬(x = 91#u8 ∧ y = 46#u8) := fun g => h (by obtain ⟨rfl,rfl⟩ := g; exact ⟨rfl,rfl⟩)
      rw [ite_eq_right (by simpa using this)]
      simp only [List.map_cons]
      unfold VersionPattern.collated
      split <;> simp_all

theorem strip_two (s : Slice Std.U8) (a b : Std.U8) :
    core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 2#usize) core.cmp.PartialEqU8 s (Std.Array.make 2#usize [a,b]) =
      ok (if s.val.take 2 = [a,b] then some (s.drop 2#usize) else none) := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.make 2#usize [a,b]).to_slice rfl]
  have two : (Std.Array.make 2#usize [a,b]).to_slice.length = 2 := rfl
  have is_ : (Std.Array.make 2#usize [a,b]).to_slice.val = [a,b] := rfl
  rw [two,is_]
  congr 3

theorem symbol_ok {s : Slice Std.U8} {r} (ran : collating_symbol s = ok r) : SymbolRead s.val r := by
  unfold collating_symbol at ran
  rw [strip_two,bind_ok] at ran
  split at ran
  · rename_i open_
    simp only [core.option.Try.branch,bind_ok] at ran
    obtain ⟨w,cut,ran⟩ := PartialLoop.bound ran
    obtain ⟨⟨o,w'⟩,found,ran⟩ := PartialLoop.bound ran
    have there := close_at cut found
    have two : (s.drop 2#usize).val = s.val.drop 2 := by simp
    have long : 2 ≤ s.val.length := by have := congrArg List.length open_; simp at this; omega
    rw [two] at there
    simp only [uncurry,core.option.Option.map] at ran
    rcases o with _ | ⟨n⟩
    · simp at ran
      subst ran
      show _ = none
      rw [collated_cons,ite_eq_left open_]
      exact there
    · obtain ⟨room,there⟩ := there
      obtain ⟨z,plus_,wrap_,z_⟩ := Straight.plusSize n 4#usize (by have := s.property; simp at room ⊢; scalar_tac)
      simp [collating_symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,plus_,wrap_] at ran
      subst ran
      have z_ : z.val = n.val+4 := by simpa using z_
      refine ⟨by omega,by simp at room; omega,?_⟩
      rw [collated_cons,ite_eq_left open_,there,List.drop_drop,z_]
      congr 3; omega
  · rename_i open_
    simp [core.option.Try.branch,core.option.FromResidual.from_residual] at ran
    subst ran
    show _ = none
    rw [collated_cons,ite_eq_right open_]

/-! ## Names of classes -/

theorem to_ok {s t : Slice Std.U8} {i : Std.Usize}
    (ran : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s {«end» := i} = ok t) :
    t.val = s.val.take i.val := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at ran
  split at ran <;> simp at ran
  subst ran; simp [*]

/-- Whether a byte can be in the name of a class. -/
def small (b : Std.U8) : Bool := decide (97 ≤ b.val ∧ b.val ≤ 121)

theorem small_ok (u : Unit) (b : Std.U8) :
    match_class.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3U8Bool.call_mut u b = ok (small b,()) := by
  unfold match_class.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3U8Bool.call_mut small
  by_cases h : 97 ≤ b.val <;> by_cases g : b.val ≤ 121 <;> simp [UScalar.le_equiv,h,g]

/-- A name and the two bytes that end it, in the text after the bytes that start it. -/
def nameOf (l : List Std.U8) : Option (List Std.U8) :=
  let word := l.takeWhile small
  if (l.drop word.length).take 2 = [58#u8,93#u8] then some word else none

theorem name_ok {s : Slice Std.U8} {r}
    (ran : match_class.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionShared2SliceU8.call_once () s = ok r) :
    r.map (·.val) = nameOf s.val := by
  unfold match_class.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionShared2SliceU8.call_once at ran
  have yields := core.iter.traits.iterator.Iterator.Yields.takeWhile (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0)
    match_class.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3U8Bool () small fun x _ => small_ok () x
  rw [List.drop_zero] at yields
  have short := (List.takeWhile_sublist (p := small) (l := s.val)).length_le
  obtain ⟨all,collected,all_⟩ := yields.collect (short.trans s.property)
  simp only [core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.take_while.trait_default,core.iter.traits.iterator.Iterator.take_while.default,
    core.iter.traits.iterator.Iterator.count.default,collected] at ran
  have len_ : (alloc.vec.Vec.len all).val = (s.val.takeWhile small).length := by simp [all_]
  rw [from_eq (by rw [len_]; exact short),bind_ok] at ran
  simp only [lift,bind_ok,core.slice.Slice.starts_with_u8] at ran
  unfold nameOf
  dsimp only
  have same : (([58#u8,93#u8] : List Std.U8).map UScalar.val).isPrefixOf ((s.val.drop (s.val.takeWhile small).length).map UScalar.val) =
      decide ((s.val.drop (s.val.takeWhile small).length).take 2 = [58#u8,93#u8]) := by
    rcases (s.val.drop (s.val.takeWhile small).length) with _ | ⟨x,_ | ⟨y,l⟩⟩ <;> simp [List.isPrefixOf,UScalar.eq_equiv]
    by_cases a : x.val = 58 <;> by_cases b : y.val = 93 <;> simp [a,b,eq_comm (a := 58),eq_comm (a := 93)]
  have view : (Std.Array.make 2#usize [58#u8,93#u8]).to_slice.val = [58#u8,93#u8] := rfl
  rw [view,show (s.drop (alloc.vec.Vec.len all)).val = s.val.drop (s.val.takeWhile small).length by simp [all_],same] at ran
  unfold core.bool.Bool.then at ran
  split at ran
  · rename_i ends
    rw [ite_eq_left (by simpa using ends)]
    simp only [match_class.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8.call_once,uncurry] at ran
    obtain ⟨t,cut,ran⟩ := PartialLoop.bound ran
    simp only [ok.injEq] at ran
    subst ran
    rw [Option.map_some,to_ok cut,len_]
    congr 1
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix small)).symm
  · rename_i ends
    rw [ite_eq_right (by simpa using ends)]
    simp only [ok.injEq] at ran
    subst ran
    rfl

#print axioms symbol_ok
#print axioms small_ok
end SymbolClass
