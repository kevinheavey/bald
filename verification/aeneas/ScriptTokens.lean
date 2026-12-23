import Aeneas

/-! The integer literals that GNU ld's lexer (`ldlex.l`) and lld read in a linker script, as sets of texts with their values.
GNU ld takes the longest text at the start of the source that one of its rules matches. -/
open Aeneas Aeneas.Std
namespace ScriptTokens

/-- What an ASCII digit or letter is worth as a digit; no radix has a digit 36. -/
def digit (b : Std.U8) : Nat :=
  if 48 ≤ b.val ∧ b.val ≤ 57 then b.val - 48
  else if 65 ≤ b.val ∧ b.val ≤ 90 then b.val - 55
  else if 97 ≤ b.val ∧ b.val ≤ 122 then b.val - 87
  else 36

/-- A nonempty run of digits. -/
def Digits (r : Nat) (ds : List Std.U8) : Prop := ds ≠ [] ∧ ∀ b ∈ ds, digit b < r

/-- The digits that a text starts with. -/
def run (r : Nat) (t : List Std.U8) : List Std.U8 := t.takeWhile fun b => digit b < r

def number (r : Nat) (ds : List Std.U8) : Nat := ds.foldl (fun n b => n * r + digit b) 0

/-- C's `strtoul`: it stops at the first byte that is no digit, and saturates. -/
def strtoul (r : Nat) (t : List Std.U8) : Nat := min (number r (run r t)) (2^64 - 1)

/-- `K` and `M`. -/
def kilo (b : Std.U8) : Option Nat :=
  if b.val = 75 ∨ b.val = 107 then some 10 else if b.val = 77 ∨ b.val = 109 then some 20 else none

/-- `K`, `M` and bald's own `G`. -/
def giga (b : Std.U8) : Option Nat := if b.val = 71 ∨ b.val = 103 then some 30 else kilo b

/-- The letters that end a number and give its radix. -/
def letter (b : Std.U8) : Option Nat :=
  if b.val = 72 ∨ b.val = 104 ∨ b.val = 88 ∨ b.val = 120 then some 16
  else if b.val = 79 ∨ b.val = 111 then some 8
  else if b.val = 66 ∨ b.val = 98 then some 2
  else if b.val = 68 ∨ b.val = 100 then some 10 else none

/-- Digits, then at most one multiplier. The product wraps to 64 bits. -/
def Scaled (r : Nat) (scale : Std.U8 → Option Nat) (value : List Std.U8 → Nat) (t : List Std.U8) (v : Nat) : Prop :=
  ∃ ds m s, t = ds ++ m ∧ Digits r ds ∧ (m = [] ∧ s = 0 ∨ ∃ k, m = [k] ∧ scale k = some s) ∧ v = value ds * 2^s % 2^64

/-- Decimal digits are octal ones after a leading zero. -/
def decimal (ds : List Std.U8) : Nat := strtoul (if 1 < ds.length ∧ ds.head? = some 48#u8 then 8 else 10) ds

def isX (b : Std.U8) : Prop := b.val = 120 ∨ b.val = 88

/-- `[0-9]+[KMG]?` and `0[xX][0-9A-Fa-f]+[KMG]?`. -/
def CToken (t : List Std.U8) (v : Nat) : Prop :=
  Scaled 10 giga decimal t v ∨ ∃ x u, isX x ∧ t = 48#u8 :: x :: u ∧ Scaled 16 giga (strtoul 16) u v

/-- `[0-9A-Fa-f]+[HXOBD]`. -/
def SuffixToken (t : List Std.U8) (v : Nat) : Prop :=
  ∃ ds c r, t = ds ++ [c] ∧ Digits 16 ds ∧ letter c = some r ∧ v = strtoul r ds

/-- `"$"[0-9A-Fa-f]+[KM]?`. -/
def DollarToken (t : List Std.U8) (v : Nat) : Prop := ∃ u, t = 36#u8 :: u ∧ Scaled 16 kilo (strtoul 16) u v

/-- A number that fits in 64 bits. -/
def fit (n : Nat) : Option Nat := if n < 2^64 then some n else none

/-- The words that lld's `parseInt` reads: `[0-9A-Fa-f]+[hH]`, `0[xX][0-9A-Fa-f]+` and `[0-9]+[KM]?`, whose digits must fit in 64 bits.
Only the product with the multiplier wraps. -/
def LldToken (t : List Std.U8) (v : Nat) : Prop :=
  (∃ ds h, (h.val = 72 ∨ h.val = 104) ∧ t = ds ++ [h] ∧ Digits 16 ds ∧ fit (number 16 ds) = some v) ∨
  (∃ x ds, isX x ∧ t = 48#u8 :: x :: ds ∧ Digits 16 ds ∧ fit (number 16 ds) = some v) ∨
  ∃ ds m s n, t = ds ++ m ∧ Digits 10 ds ∧ (m = [] ∧ s = 0 ∨ ∃ k, m = [k] ∧ kilo k = some s) ∧ fit (number 10 ds) = some n ∧
    v = n * 2^s % 2^64

/-- The first `n` bytes of `l` are its longest prefix in `T`, which has only the value `v`. -/
structure Longest (T : List Std.U8 → Nat → Prop) (l : List Std.U8) (v n : Nat) : Prop where
  within : n ≤ l.length
  token : T (l.take n) v
  longest : ∀ t w, t <+: l → T t w → t.length ≤ n ∧ (t.length = n → w = v)

/-- A byte of a symbol's name. -/
def symbol (b : Std.U8) : Bool := digit b < 36 ∨ b.val = 95 ∨ b.val = 46 ∨ b.val = 36 ∨ b.val = 92

/-! # Digits, then a multiplier -/

/-- The length and the shift of the longest scaled number at the start of `l`. -/
def scaledAt (r : Nat) (scale : Std.U8 → Option Nat) (l : List Std.U8) : Nat × Nat :=
  match l[(run r l).length]?.bind scale with
  | some s => ((run r l).length + 1,s)
  | none => ((run r l).length,0)

theorem run_digits (r : Nat) (l : List Std.U8) : ∀ b ∈ run r l, digit b < r := by
  intro b h; simpa using List.all_eq_true.mp (List.all_takeWhile (p := fun b => decide (digit b < r)) (l := l)) b h

theorem run_take (r : Nat) (l : List Std.U8) : l.take (run r l).length = run r l :=
  (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

theorem run_append {r : Nat} {ds : List Std.U8} (h : ∀ b ∈ ds, digit b < r) (rest : List Std.U8) :
    run r (ds ++ rest) = ds ++ run r rest := by
  unfold run; exact List.takeWhile_append_of_pos (by simpa using h)

theorem run_all {r : Nat} {ds : List Std.U8} (h : ∀ b ∈ ds, digit b < r) : run r ds = ds := by
  simpa [run] using run_append h []

theorem run_nonempty {r : Nat} {b : Std.U8} {l : List Std.U8} (h : digit b < r) : run r (b :: l) ≠ [] := by
  simp [run,h]

/-- The byte after a run is not a digit. -/
theorem run_ends (r : Nat) (l : List Std.U8) (b : Std.U8) (h : l[(run r l).length]? = some b) : ¬ digit b < r := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases d : digit a < r
    · rw [show run r (a :: l) = a :: run r l by simp [run,d]] at h
      exact ih (by simpa using h)
    · rw [show run r (a :: l) = [] by simp [run,d]] at h
      simp only [List.length_nil,List.getElem?_cons_zero,Option.some.injEq] at h
      exact h ▸ d

theorem scaled_longest (r : Nat) (scale : Std.U8 → Option Nat) (value : List Std.U8 → Nat) (l : List Std.U8)
    (some_ : run r l ≠ []) (apart : ∀ k s, scale k = some s → ¬ digit k < r) :
    Longest (Scaled r scale value) l (value (run r l) * 2^(scaledAt r scale l).2 % 2^64) (scaledAt r scale l).1 := by
  have size : (run r l).length ≤ l.length := (List.takeWhile_prefix _).length_le
  have good : Digits r (run r l) := ⟨some_,run_digits r l⟩
  -- A token is a part of the run, or the whole run and the multiplier after it.
  have shape : ∀ ds rest, (∀ b ∈ ds, digit b < r) → l = ds ++ rest → run r l = ds ++ run r rest :=
    fun ds rest h e => by rw [e,run_append h]
  have parts : ∀ t w, t <+: l → Scaled r scale value t w →
      (t.length ≤ (run r l).length ∧ (t.length = (run r l).length → w = value (run r l) % 2^64)) ∨
      ∃ k s, l[(run r l).length]? = some k ∧ scale k = some s ∧ t.length = (run r l).length + 1 ∧
        w = value (run r l) * 2^s % 2^64 := by
    rintro t w ⟨rest,e⟩ ⟨ds,m,s,rfl,d,(⟨rfl,rfl⟩ | ⟨k,rfl,ks⟩),rfl⟩
    · left
      rw [List.append_nil] at e ⊢
      have := shape ds rest d.2 e.symm
      refine ⟨by rw [this]; simp,fun same => ?_⟩
      have nil : run r rest = [] := by rw [this] at same; simpa using same
      rw [this,nil]; simp
    · right
      have e : l = ds ++ (k :: rest) := by rw [← e]; simp
      have whole := shape ds _ d.2 e
      have : run r (k :: rest) = [] := by simp [run,apart k s ks]
      rw [this,List.append_nil] at whole
      exact ⟨k,s,by rw [whole,e]; simp,ks,by rw [whole]; simp,by rw [whole]⟩
  unfold scaledAt
  cases next : l[(run r l).length]?.bind scale with
  | none =>
    refine ⟨size,⟨run r l,[],0,by rw [run_take]; simp,good,.inl ⟨rfl,rfl⟩,rfl⟩,fun t w pre tok => ?_⟩
    rcases parts t w pre tok with ⟨le,same⟩ | ⟨k,s,here,ks,_⟩
    · exact ⟨le,fun h => by simpa using same h⟩
    · rw [here] at next; simp [ks] at next
  | some s =>
    obtain ⟨k,here,ks⟩ := Option.bind_eq_some_iff.mp next
    have inside : (run r l).length < l.length := (List.getElem?_eq_some_iff.mp here).1
    refine ⟨inside,⟨run r l,[k],s,?_,good,.inr ⟨k,rfl,ks⟩,rfl⟩,fun t w pre tok => ?_⟩
    · rw [List.take_add_one,run_take,here]; rfl
    · rcases parts t w pre tok with ⟨le,_⟩ | ⟨k',s',here',ks',len,val⟩
      · exact ⟨by dsimp only; omega,fun h => by dsimp only at h; omega⟩
      · rw [here] at here'; cases here'; rw [ks] at ks'; cases ks'
        exact ⟨len.le,fun _ => val⟩

/-- Reading after a fixed start. -/
theorem Longest.after {T : List Std.U8 → Nat → Prop} {l : List Std.U8} {v n : Nat} (h : Longest T l v n) (hd : List Std.U8) :
    Longest (fun t w => ∃ u, t = hd ++ u ∧ T u w) (hd ++ l) v (hd.length + n) := by
  refine ⟨by simpa using h.within,⟨l.take n,by simp [List.take_append],h.token⟩,?_⟩
  rintro _ w pre ⟨u,rfl,tok⟩
  have := h.longest u w ((List.prefix_append_right_inj _).mp pre) tok
  simp only [List.length_append]
  exact ⟨by omega,fun e => this.2 (by omega)⟩

theorem Longest.congr {T U : List Std.U8 → Nat → Prop} {l : List Std.U8} {v n : Nat} (h : Longest T l v n) (e : ∀ t w, t <+: l → (T t w ↔ U t w)) :
    Longest U l v n :=
  ⟨h.within,(e _ _ (List.take_prefix _ _)).mp h.token,fun t w pre tok => h.longest t w pre ((e t w pre).mpr tok)⟩

/-- The longer of two longest tokens, when the longest ones differ in length. -/
theorem Longest.either {T U : List Std.U8 → Nat → Prop} {l : List Std.U8} {v n : Nat} (h : Longest T l v n)
    (other : ∀ t w, t <+: l → U t w → t.length < n) : Longest (fun t w => T t w ∨ U t w) l v n := by
  refine ⟨h.within,.inl h.token,fun t w pre tok => ?_⟩
  rcases tok with tok | tok
  · exact h.longest t w pre tok
  · have := other t w pre tok; exact ⟨this.le,fun e => by omega⟩

theorem giga_apart (r : Nat) (h : r ≤ 16) (k : Std.U8) (s : Nat) (e : giga k = some s) : ¬ digit k < r := by
  unfold giga kilo at e; unfold digit
  split_ifs at e <;> split_ifs <;> omega

theorem kilo_apart (r : Nat) (h : r ≤ 16) (k : Std.U8) (s : Nat) (e : kilo k = some s) : ¬ digit k < r := by
  unfold kilo at e; unfold digit
  split_ifs at e <;> split_ifs <;> omega

theorem x_apart (x : Std.U8) (h : isX x) : ¬ digit x < 16 ∧ giga x = none := by
  unfold isX at h; unfold digit giga kilo
  constructor <;> split_ifs <;> first | rfl | omega

/-- Without hex digits after `0x`, the C forms are the decimal ones. -/
theorem c_decimal (l : List Std.U8) (some_ : run 10 l ≠ []) (plain : ∀ x u, isX x → l = 48#u8 :: x :: u → run 16 u = []) :
    Longest CToken l (decimal (run 10 l) * 2^(scaledAt 10 giga l).2 % 2^64) (scaledAt 10 giga l).1 := by
  refine (scaled_longest 10 giga decimal l some_ (giga_apart 10 (by omega))).congr fun t w pre => ?_
  refine ⟨.inl,fun h => h.elim id ?_⟩
  rintro ⟨x,u,isx,rfl,ds,m,s,rfl,d,_⟩
  obtain ⟨rest,e⟩ := pre
  have := plain x (ds ++ m ++ rest) isx (by rw [← e]; simp)
  rw [List.append_assoc,run_append d.2] at this
  exact absurd (List.append_eq_nil_iff.mp this).1 d.1

theorem c_hex (x : Std.U8) (u : List Std.U8) (isx : isX x) (some_ : run 16 u ≠ []) :
    Longest CToken (48#u8 :: x :: u) (strtoul 16 (run 16 u) * 2^(scaledAt 16 giga u).2 % 2^64) (2 + (scaledAt 16 giga u).1) := by
  have h := (scaled_longest 16 giga (strtoul 16) u some_ (giga_apart 16 (by omega))).after [48#u8,x]
  have large : 1 ≤ (scaledAt 16 giga u).1 := by
    have := List.length_pos_iff.mpr some_
    unfold scaledAt; split <;> dsimp only <;> omega
  refine (h.either (U := Scaled 10 giga decimal) ?_).congr fun t w pre => ?_
  · rintro _ w ⟨rest,e⟩ ⟨ds,m,s,rfl,d,_,_⟩
    -- Only the `0` is a decimal number.
    have : run 10 (48#u8 :: x :: u) = [48#u8] := by
      have : ¬ digit x < 10 := fun h => (x_apart x isx).1 (by omega)
      have zero : digit 48#u8 < 10 := by decide
      simp [run,this,zero]
    have parts := (scaled_longest 10 giga decimal (48#u8 :: x :: u) (by rw [this]; simp) (giga_apart 10 (by omega))).longest _ _ ⟨rest,e⟩
      ⟨ds,m,s,rfl,d,by assumption,by assumption⟩
    have small : (scaledAt 10 giga (48#u8 :: x :: u)).1 = 1 := by
      unfold scaledAt; rw [this]; simp [(x_apart x isx).2]
    simp only [List.length_cons,List.length_nil]
    omega
  · constructor
    · rintro (⟨u',rfl,tok⟩ | tok)
      · exact .inr ⟨x,u',isx,rfl,tok⟩
      · exact .inl tok
    · rintro (tok | ⟨x',u',_,rfl,tok⟩)
      · exact .inr tok
      · obtain ⟨rest,e⟩ := pre
        simp only [List.cons_append,List.cons.injEq] at e
        exact .inl ⟨u',by rw [e.2.1]; rfl,tok⟩

/-! # Digits, then the letter of a radix -/

/-- Letters that are also hex digits. -/
def inner (b : Std.U8) : Bool := b.val = 66 ∨ b.val = 98 ∨ b.val = 68 ∨ b.val = 100

theorem inner_iff (b : Std.U8) (r : Nat) (h : letter b = some r) : inner b = true ↔ digit b < 16 := by
  unfold letter at h; unfold digit; simp only [inner,decide_eq_true_eq]
  split_ifs at h <;> split_ifs <;> omega

theorem inner_letter (b : Std.U8) (h : inner b = true) : ∃ r, letter b = some r := by
  simp only [inner,decide_eq_true_eq] at h
  unfold letter; split_ifs <;> first | exact ⟨_,rfl⟩ | omega

/-- A suffix token is the whole run and the letter after it, or ends inside the run. -/
theorem suffix_parts {l t : List Std.U8} {w : Nat} (pre : t <+: l) (tok : SuffixToken t w) :
    (∃ c r, l[(run 16 l).length]? = some c ∧ ¬ digit c < 16 ∧ letter c = some r ∧ t.length = (run 16 l).length + 1) ∨
    (∃ c, 2 ≤ t.length ∧ (run 16 l)[t.length - 1]? = some c ∧ inner c = true) := by
  obtain ⟨rest,e⟩ := pre
  obtain ⟨ds,c,r,rfl,d,rad,_⟩ := tok
  have e : l = ds ++ (c :: rest) := by rw [← e]; simp
  have whole : run 16 l = ds ++ run 16 (c :: rest) := by rw [e,run_append d.2]
  have := List.length_pos_iff.mpr d.1
  by_cases h : digit c < 16
  · right
    refine ⟨c,by simp; omega,?_,(inner_iff c r rad).mpr h⟩
    rw [whole]; simp [run,h]
  · left
    have nil : run 16 (c :: rest) = [] := by simp [run,h]
    rw [nil,List.append_nil] at whole
    exact ⟨c,r,by rw [whole,e]; simp,h,rad,by rw [whole]; simp⟩

/-- The texts of one length have one value. -/
theorem suffix_value {l t : List Std.U8} {w : Nat} (pre : t <+: l) (tok : SuffixToken t w) (c : Std.U8) (r : Nat)
    (at_ : l[t.length - 1]? = some c) (rad : letter c = some r) : w = strtoul r (l.take (t.length - 1)) := by
  obtain ⟨rest,e⟩ := pre
  obtain ⟨ds,c',r',rfl,d,rad',rfl⟩ := tok
  subst e
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel,List.append_assoc,
    List.cons_append,List.nil_append,List.getElem?_append_right,Nat.le_refl,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at at_
  subst at_
  rw [rad'] at rad; cases rad
  simp

theorem suffix_longest (l : List Std.U8) (n : Nat) (c : Std.U8) (r : Nat) (d : Digits 16 (l.take n)) (at_ : l[n]? = some c) (rad : letter c = some r)
    (last : ∀ t w, t <+: l → SuffixToken t w → t.length ≤ n + 1) :
    Longest SuffixToken l (strtoul r (l.take n)) (n + 1) := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨inside,⟨l.take n,c,r,by rw [List.take_add_one,at_]; rfl,d,rad,rfl⟩,fun t w pre tok => ⟨last t w pre tok,fun e => ?_⟩⟩
  have := suffix_value pre tok c r (by rw [e]; exact at_) rad
  rwa [e] at this

/-- A C number never ends in the letter of a radix, unless it has an `x`. -/
theorem apart {l t u : List Std.U8} {v w : Nat} (_ : t <+: l) (_ : u <+: l) (same : t.length = u.length) (c : CToken t v)
    (s : SuffixToken u w) : False := by
  have : t = u := by
    rw [List.prefix_iff_eq_take.mp ‹t <+: l›,List.prefix_iff_eq_take.mp ‹u <+: l›,same]
  subst this
  obtain ⟨ds,k,r,e,d,rad,_⟩ := s
  rcases c with ⟨ds',m,s,e',d',tail,_⟩ | ⟨x,u',isx,e',ds',m,s,rfl,d',_⟩
  · have bad : ¬ digit k < 10 ∧ giga k = none := by
      unfold letter at rad; unfold digit giga kilo
      split_ifs at rad <;> constructor <;> split_ifs <;> first | rfl | omega
    rcases tail with ⟨rfl,_⟩ | ⟨k',rfl,ks⟩
    · refine bad.1 (d'.2 k ?_)
      rw [List.append_nil] at e'; rw [← e',e]; simp
    · have := (List.append_inj' (e.symm.trans e') rfl).2
      cases this; rw [bad.2] at ks; cases ks
  · refine (x_apart x isx).1 (d.2 x ?_)
    have := d'.1
    have : ds = 48#u8 :: x :: (ds' ++ m).dropLast := by
      have := congrArg List.dropLast (e.symm.trans e')
      rw [List.dropLast_concat] at this
      rw [this,List.dropLast_cons_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil (by simp [d'.1])]
    rw [this]; simp

/-! # The words of lld -/

/-- A word that ends in `h` is hex. -/
theorem lld_h (ds : List Std.U8) (z : Std.U8) (h : z.val = 72 ∨ z.val = 104) (some_ : ds ≠ []) (v : Nat) :
    LldToken (ds ++ [z]) v ↔ (∀ b ∈ ds, digit b < 16) ∧ fit (number 16 ds) = some v := by
  have big : ¬ digit z < 16 := by unfold digit; split_ifs <;> omega
  constructor
  · rintro (⟨ds',z',_,e,d,f⟩ | ⟨x,ds',_,e,d,_⟩ | ⟨ds',m,s,n,e,d,(⟨rfl,_⟩ | ⟨k,rfl,ks⟩),_⟩)
    · obtain ⟨rfl,_⟩ := List.append_inj' e rfl; exact ⟨d.2,f⟩
    · have last := congrArg List.getLast? e
      obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil d.1
      rw [List.getLast?_concat,List.getLast?_cons_cons,List.getLast?_cons_cons] at last
      exact absurd (d.2 z (List.mem_of_getLast? last.symm)) big
    · rw [List.append_nil] at e
      exact absurd (d.2 z (by rw [← e]; simp)) (by omega)
    · cases (List.append_inj' e rfl).2
      unfold kilo at ks; split_ifs at ks <;> omega
  · rintro ⟨d,f⟩; exact .inl ⟨ds,z,h,rfl,⟨some_,d⟩,f⟩

/-- So is another word that starts with `0x`. -/
theorem lld_x (x : Std.U8) (u : List Std.U8) (isx : isX x) (last : ∀ z ∈ (48#u8 :: x :: u).getLast?, ¬ (z.val = 72 ∨ z.val = 104)) (v : Nat) :
    LldToken (48#u8 :: x :: u) v ↔ u ≠ [] ∧ (∀ b ∈ u, digit b < 16) ∧ fit (number 16 u) = some v := by
  constructor
  · rintro (⟨ds',z',h,e,_⟩ | ⟨x',ds',_,e,d,f⟩ | ⟨ds',m,s,n,e,d,tail,_⟩)
    · exact absurd h (last z' (by rw [e]; simp))
    · cases e; exact ⟨d.1,d.2,f⟩
    · exfalso
      have big : ¬ digit x < 10 := fun h => (x_apart x isx).1 (by omega)
      have mem : x ∈ ds' ∨ m = [x] := by
        match ds', d.1 with
        | [a], _ => rcases tail with ⟨rfl,_⟩ | ⟨k,rfl,_⟩ <;> simp at e; exact .inr (by rw [e.2.1])
        | a :: b :: l, _ => simp at e; exact .inl (by simp [e.2.1])
      rcases mem with mem | rfl
      · exact big (d.2 x mem)
      · rcases tail with ⟨no,_⟩ | ⟨k,no,ks⟩
        · cases no
        · cases no
          unfold isX at isx; unfold kilo at ks; split_ifs at ks <;> omega
  · rintro ⟨some_,d,f⟩; exact .inr (.inl ⟨x,u,isx,rfl,⟨some_,d⟩,f⟩)

/-- The others are decimal, before a multiplier. -/
theorem lld_scaled (ds : List Std.U8) (z : Std.U8) (s : Nat) (ks : kilo z = some s) (plain : ∀ x u, isX x → ds ++ [z] ≠ 48#u8 :: x :: u)
    (some_ : ds ≠ []) (v : Nat) :
    LldToken (ds ++ [z]) v ↔ ∃ n, (∀ b ∈ ds, digit b < 10) ∧ fit (number 10 ds) = some n ∧ v = n * 2^s % 2^64 := by
  constructor
  · rintro (⟨ds',z',h,e,_⟩ | ⟨x,ds',isx,e,_⟩ | ⟨ds',m,s',n,e,d,(⟨rfl,_⟩ | ⟨k,rfl,ks'⟩),f,rfl⟩)
    · cases (List.append_inj' e rfl).2
      unfold kilo at ks; split_ifs at ks <;> omega
    · exact absurd e (plain x ds' isx)
    · rw [List.append_nil] at e
      exact absurd (d.2 z (by rw [← e]; simp)) (kilo_apart 10 (by omega) z s ks)
    · obtain ⟨rfl,same⟩ := List.append_inj' e rfl
      cases same; rw [ks] at ks'; cases ks'
      exact ⟨n,d.2,f,rfl⟩
  · rintro ⟨n,d,f,rfl⟩; exact .inr (.inr ⟨ds,[z],s,n,rfl,⟨some_,d⟩,.inr ⟨z,rfl,ks⟩,f,rfl⟩)

theorem lld_plain (t : List Std.U8) (some_ : t ≠ []) (last : ∀ z ∈ t.getLast?, ¬ (z.val = 72 ∨ z.val = 104) ∧ kilo z = none)
    (plain : ∀ x u, isX x → t ≠ 48#u8 :: x :: u) (v : Nat) :
    LldToken t v ↔ (∀ b ∈ t, digit b < 10) ∧ fit (number 10 t) = some v := by
  have small : ∀ n m, fit n = some m → m * 2^0 % 2^64 = m := by
    intro n m h; unfold fit at h; split at h <;> cases h; omega
  constructor
  · rintro (⟨ds',z',h,rfl,_⟩ | ⟨x,ds',isx,rfl,_⟩ | ⟨ds',m,s',n,rfl,d,(⟨rfl,rfl⟩ | ⟨k,rfl,ks'⟩),f,rfl⟩)
    · exact absurd h (last z' (by simp)).1
    · exact absurd rfl (plain x ds' isx)
    · rw [List.append_nil,small _ _ f]; exact ⟨d.2,f⟩
    · rw [(last k (by simp)).2] at ks'; cases ks'
  · rintro ⟨d,f⟩; exact .inr (.inr ⟨t,[],0,v,by simp,⟨some_,d⟩,.inl ⟨rfl,rfl⟩,f,(small _ _ f).symm⟩)

/-- A word has at most one value. -/
theorem lld_one (t : List Std.U8) (b : Std.U8) (l : List Std.U8) (e : t = b :: l) (first : digit b < 10) (v w : Nat)
    (hv : LldToken t v) (hw : LldToken t w) : v = w := by
  have some_ : t ≠ [] := by rw [e]; simp
  obtain ⟨ds,z,shape⟩ : ∃ ds z, t = ds ++ [z] := ⟨t.dropLast,t.getLast some_,(List.dropLast_concat_getLast some_).symm⟩
  have last : t.getLast? = some z := by rw [shape]; simp
  have long : ¬ digit z < 10 → ds ≠ [] := by
    rintro h rfl; rw [shape] at e; cases e; exact h first
  by_cases h : z.val = 72 ∨ z.val = 104
  · have big : ¬ digit z < 10 := by unfold digit; split_ifs <;> omega
    rw [shape,lld_h ds z h (long big)] at hv hw
    exact Option.some.inj (hv.2.symm.trans hw.2)
  by_cases x : ∃ x u, isX x ∧ t = 48#u8 :: x :: u
  · obtain ⟨x,u,isx,e'⟩ := x
    have last' : ∀ z ∈ (48#u8 :: x :: u).getLast?, ¬ (z.val = 72 ∨ z.val = 104) := by
      rw [← e',last]; rintro _ ⟨⟩; exact h
    rw [e',lld_x x u isx last'] at hv hw
    exact Option.some.inj (hv.2.2.symm.trans hw.2.2)
  have plain : ∀ x u, isX x → t ≠ 48#u8 :: x :: u := fun a u isx e => x ⟨a,u,isx,e⟩
  cases k : kilo z with
  | some s =>
    rw [shape] at plain
    rw [shape,lld_scaled ds z s k plain (long (kilo_apart 10 (by omega) z s k))] at hv hw
    obtain ⟨n,_,f,rfl⟩ := hv; obtain ⟨m,_,g,rfl⟩ := hw
    rw [f] at g; cases g; rfl
  | none =>
    rw [lld_plain t some_ (by rw [last]; rintro _ ⟨⟩; exact ⟨h,k⟩) plain] at hv hw
    exact Option.some.inj (hv.2.symm.trans hw.2)

#print axioms scaled_longest
#print axioms suffix_longest
#print axioms apart
#print axioms lld_one
end ScriptTokens
