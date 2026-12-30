import RustLines
import MachoLinkOptions

/-! A list of symbols, one on each line: the names that the Lean linker finds in the characters, from the bytes. -/
open Aeneas Aeneas.Std Result
namespace SymbolLines
open RustText MachoLink.Options

/-- White space around a name, as a byte. -/
def blank (b : Std.U8) : Bool := b.val = 32 || (9 ≤ b.val && b.val ≤ 13)

/-- The line that the bytes start with, and the name on it. -/
def line (bs : List Std.U8) : List Std.U8 := bs.takeWhile (· ≠ 10#u8)
def name_ (bs : List Std.U8) : List Std.U8 := ((((line bs).takeWhile (· ≠ 35#u8)).dropWhile blank).reverse.dropWhile blank).reverse

theorem apart {c : Char} {b k : Std.U8} (v : b.val = c.toNat) (d : Char) (e : k.val = d.toNat) : decide (b ≠ k) = decide (c ≠ d) := by
  rw [decide_eq_decide,not_iff_not]
  constructor
  · rintro rfl; exact Char.ext (UInt32.toNat_inj.mp (v.symm.trans e))
  · rintro rfl; exact UScalar.eq_of_val_eq (v.trans e.symm)

theorem not_ (d : Char) (k : Std.U8) (l : d.toNat < 128) (e : k.val = d.toNat) : Tests (· ≠ d) (· ≠ k) true where
  low _ _ _ v := apart v d e
  char c h := by simp only [ne_eq,decide_eq_true_eq]; rintro rfl; omega
  byte b h := by simp only [ne_eq,decide_eq_true_eq]; rintro rfl; omega

theorem ends : Tests (· ≠ '\n') (· ≠ 10#u8) true := not_ _ _ (by decide) (by decide)
theorem comment : Tests (· ≠ '#') (· ≠ 35#u8) true := not_ _ _ (by decide) (by decide)
theorem blanks : Tests space blank false where
  low c b _ v := by simp only [space,blank,v]
  char c h := by simp [space]; omega
  byte b h := by simp [blank]; omega

/-- The rest after the first line. -/
def after_ (cs : List Char) : List Char := (cs.dropWhile (· ≠ '\n')).tail

theorem name_enc (cs : List Char) : name_ (enc cs) = enc (nameOn (cs.takeWhile (· ≠ '\n'))) := by
  rw [name_,line,while_enc ends,while_enc comment,skip_enc blanks,trim_enc blanks,nameOn]

theorem after_enc (cs : List Char) : (enc cs).drop ((line (enc cs)).length+1) = enc (after_ cs) := by
  have e := (List.takeWhile_append_dropWhile (p := (· ≠ '\n')) (l := cs)).symm
  have b : enc cs = enc (cs.takeWhile (· ≠ '\n')) ++ enc (cs.dropWhile (· ≠ '\n')) := by rw [← enc_append,← e]
  rw [line,while_enc ends]
  conv => lhs; rw [b]
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left,after_]
  cases r : cs.dropWhile (· ≠ '\n') with
  | nil => simp [enc_nil]
  | cons c rest =>
    have first := List.head?_dropWhile_not (· ≠ '\n') cs
    rw [r] at first
    have first : c = '\n' := by simpa using first
    subst first
    rw [enc_cons,(by decide +kernel : enc ['\n'] = [10#u8])]
    rfl

/-- The names from here on. -/
def names_ (cs : List Char) : List (List Char) := ((lines cs).map nameOn).filter (!·.isEmpty)

theorem names_nil : names_ [] = [] := by decide

theorem lines_cut (cs : List Char) : lines cs = cs.takeWhile (· ≠ '\n') :: (match cs.dropWhile (· ≠ '\n') with | [] => [] | _::rest => lines rest) := by
  induction cs with
  | nil => rfl
  | cons c cs step =>
    show (if c = '\n' then []::lines cs else match lines cs with | l::ls => (c::l)::ls | [] => [[c]]) = _
    by_cases h : c = '\n'
    · subst h; simp
    · rw [ite_eq_right h,step]
      simp only [List.takeWhile_cons,List.dropWhile_cons,ne_eq,h,not_false_eq_true,decide_true,↓reduceIte]

theorem names_cut (cs : List Char) : names_ cs = (if nameOn (cs.takeWhile (· ≠ '\n')) = [] then [] else [nameOn (cs.takeWhile (· ≠ '\n'))]) ++ names_ (after_ cs) := by
  rw [names_,lines_cut,List.map_cons,List.filter_cons]
  have rest : ((match cs.dropWhile (· ≠ '\n') with | [] => [] | _::rest => lines rest).map nameOn).filter (!·.isEmpty) = names_ (after_ cs) := by
    rw [after_]
    cases cs.dropWhile (· ≠ '\n') with
    | nil => exact names_nil.symm
    | cons => rfl
  rw [rest]
  cases e : nameOn (cs.takeWhile (· ≠ '\n')) <;> simp

theorem after_less {cs : List Char} (h : cs ≠ []) : (after_ cs).length < cs.length := by
  have := (List.dropWhile_suffix (l := cs) (· ≠ '\n')).length_le
  rw [after_,List.length_tail]
  have : 0 < cs.length := List.length_pos_iff.mpr h
  omega
/-- The names in the bytes. -/
inductive Found : List Std.U8 → List (List Std.U8) → Prop
  | nil : Found [] []
  | skip {bs ns} : bs ≠ [] → name_ bs = [] → Found (bs.drop ((line bs).length+1)) ns → Found bs ns
  | take {bs ns} : bs ≠ [] → name_ bs ≠ [] → Found (bs.drop ((line bs).length+1)) ns → Found bs (name_ bs::ns)

theorem found_names : ∀ (n : Nat) {cs : List Char} {ns}, cs.length ≤ n → Found (enc cs) ns → ns = (names_ cs).map enc := by
  intro n
  induction n with
  | zero =>
    intro cs ns h f
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    rw [enc_nil] at f
    cases f with
    | nil => rfl
    | skip n => exact absurd rfl n
    | take n => exact absurd rfl n
  | succ n step =>
    intro cs ns h f
    generalize b : enc cs = bs at f
    cases f with
    | nil => obtain rfl := enc_empty.mp b; rfl
    | skip some_ no f =>
      subst b
      have some_ : cs ≠ [] := fun e => some_ (by rw [e,enc_nil])
      rw [after_enc] at f
      rw [names_cut,step (by have := after_less some_; omega) f]
      rw [name_enc,enc_empty] at no
      rw [ite_eq_left no]; rfl
    | take some_ yes f =>
      subst b
      have some_ : cs ≠ [] := fun e => some_ (by rw [e,enc_nil])
      rw [after_enc] at f
      rw [names_cut,step (by have := after_less some_; omega) f]
      rw [name_enc,ne_eq,enc_empty] at yes
      rw [ite_eq_right yes,name_enc]; rfl

/-- Two names on a line, as bytes. -/
def pair_ (line : List Std.U8) : Option (List Std.U8 × List Std.U8) :=
  let target := line.takeWhile (!blank ·)
  let other := (line.dropWhile (!blank ·)).dropWhile blank
  if other.isEmpty || other.any blank then none else some (target,other)

theorem texts_ : Tests (!space ·) (!blank ·) true where
  low c b l v := by rw [blanks.low c b l v]
  char c h := by rw [blanks.char c h]; rfl
  byte b h := by rw [blanks.byte b h]; rfl

theorem drop_enc {p q} (t : Tests p q true) (cs : List Char) : (enc cs).dropWhile q = enc (cs.dropWhile p) := by
  have e := (List.takeWhile_append_dropWhile (p := p) (l := cs)).symm
  have f := (List.takeWhile_append_dropWhile (p := q) (l := enc cs))
  have b : enc cs = enc (cs.takeWhile p) ++ enc (cs.dropWhile p) := by rw [← enc_append,← e]
  rw [while_enc t] at f
  exact List.append_cancel_left (f.trans b)

theorem pair_enc (cs : List Char) : pair_ (enc cs) = (pairOn cs).map fun p => (enc p.1,enc p.2) := by
  simp only [pair_,pairOn]
  rw [while_enc texts_,drop_enc texts_,skip_enc blanks,any_enc blanks]
  have : (enc (((cs.dropWhile (!space ·))).dropWhile space)).isEmpty = (((cs.dropWhile (!space ·))).dropWhile space).isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,List.isEmpty_iff,enc_empty]
  rw [this]
  split <;> rfl
end SymbolLines
