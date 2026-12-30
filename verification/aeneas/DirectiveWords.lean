import CoffDirectives
import CoreLinkCommand
import StubBytes
import Straight
import LoopRounds

/-! **Bald cuts the text of a `.drectve` section into the words that the Lean linker cuts it into.** Bald
reads whole runs of ordinary bytes and of backslashes, and copies a word only if marks are left out. The Lean linker goes
one character at a time. -/
open Aeneas Aeneas.Std Result bald_coff_directives CoreLink.Command
namespace DirectiveWords

/-- Bytes as characters. -/
def chars (l : List Std.U8) : List Char := l.map fun b => Char.ofNat b.val

def text (l : List Std.U8) : String := String.ofList (chars l)

/-- A word so far, as the scanner keeps it. -/
def word (l : List Std.U8) : Word := some (chars l).reverse

/-- The Lean linker between two bytes, with no backslash just before. -/
def scan (quoted : Bool) (w : Word) (done : List String) (l : List Std.U8) : List String := windowsFrom quoted w 0 done (chars l)

private theorem code (b : Std.U8) : (Char.ofNat b.val).toNat = b.val := by
  have : b.val < 256 := by scalar_tac
  have valid : Nat.isValidChar b.val := .inl (by omega)
  unfold Char.ofNat; rw [dite_eq_left valid]; rfl

private theorem is_char (b : Std.U8) (c : Char) : (Char.ofNat b.val = c) ↔ b.val = c.toNat := by
  constructor
  · rintro rfl; exact (code b).symm
  · intro h; rw [h]; exact Char.ofNat_toNat c

def blank (b : Std.U8) : Bool := b.val == 32 || b.val == 9 || b.val == 13 || b.val == 10 || b.val == 0

private theorem space (b : Std.U8) : windowsSpace (Char.ofNat b.val) = blank b := by
  unfold windowsSpace blank
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,beq_iff_eq,is_char]
  simp only [show ' '.toNat = 32 from rfl,show '\t'.toNat = 9 from rfl,show '\r'.toNat = 13 from rfl,show '\n'.toNat = 10 from rfl,show '\x00'.toNat = 0 from rfl]

private theorem chars_append (a b : List Std.U8) : chars (a ++ b) = chars a ++ chars b := List.map_append

theorem word_push (l : List Std.U8) (b : Std.U8) : (word l).push (Char.ofNat b.val) = word (l ++ [b]) := by
  simp [word,Word.push,chars]

theorem word_slashes (l : List Std.U8) (n : Nat) : slashes n (word l) = word (l ++ List.replicate n 92#u8) := by
  induction n generalizing l with
  | zero => simp [slashes]
  | succ n ih =>
    rw [slashes,show (word l).push '\\' = word (l ++ [92#u8]) from word_push l 92#u8,ih,List.append_assoc]; rfl

/-- What an ordinary byte does after `n` backslashes. -/
private theorem ordinary (q : Bool) (w : Word) (n : Nat) (d : List String) (b : Std.U8) (l : List Char) (s : b.val ≠ 92) (m : b.val ≠ 34) :
    windowsFrom q w n d (Char.ofNat b.val :: l) = if !q && blank b then windowsFrom false none 0 ((slashes n w).finish d) l
      else windowsFrom q ((slashes n w).push (Char.ofNat b.val)) 0 d l := by
  rw [windowsFrom.eq_def]
  split
  · rename_i h; exact absurd h (by simp)
  · rename_i h; simp only [List.cons.injEq] at h; exact absurd ((is_char b _).mp h.1) s
  · rename_i h; simp only [List.cons.injEq] at h; exact absurd ((is_char b _).mp h.1) m
  · rename_i h; simp only [List.cons.injEq] at h
    rw [← h.1,← h.2,space]

theorem runs (n : Nat) (q : Bool) (w : Word) (k : Nat) (d : List String) (l : List Char) :
    windowsFrom q w k d (List.replicate n '\\' ++ l) = windowsFrom q w (k+n) d l := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append]
    rw [windowsFrom,ih]
    congr 1; omega

private theorem chars_slashes (n : Nat) (l : List Std.U8) : chars (List.replicate n 92#u8 ++ l) = List.replicate n '\\' ++ chars l := by
  rw [chars_append]; congr 1; simp [chars]

/-- Bytes that only a blank could end, in a word. -/
theorem scan_plain {q : Bool} (r : List Std.U8) (plain : ∀ b ∈ r, b.val ≠ 92 ∧ b.val ≠ 34 ∧ (q = false → blank b = false)) (o l : List Std.U8) (d : List String) :
    scan q (word o) d (r ++ l) = scan q (word (o ++ r)) d l := by
  induction r generalizing o with
  | nil => simp
  | cons b r ih =>
    obtain ⟨s,m,no⟩ := plain b List.mem_cons_self
    show windowsFrom q (word o) 0 d (Char.ofNat b.val :: chars (r ++ l)) = _
    rw [ordinary _ _ _ _ _ _ s m,ite_eq_right (by cases q <;> simp_all),slashes,word_push]
    exact (ih (fun x h => plain x (List.mem_cons_of_mem _ h)) _).trans (by rw [List.append_assoc]; rfl)

/-- Backslashes before a quotation mark. -/
theorem scan_marked (q : Bool) (n : Nat) (o l : List Std.U8) (d : List String) :
    scan q (word o) d (List.replicate n 92#u8 ++ 34#u8 :: l) =
      if n%2 = 1 then scan q (word (o ++ List.replicate (n/2) 92#u8 ++ [34#u8])) d l else scan q (word (o ++ List.replicate (n/2) 92#u8)) d (34#u8 :: l) := by
  unfold scan
  rw [chars_slashes,runs,Nat.zero_add]
  show windowsFrom q (word o) n d ('"' :: chars l) = _
  split
  · rename_i odd
    rw [windowsFrom.eq_def]
    simp only [odd,beq_self_eq_true,ite_true]
    rw [word_slashes,show (word (o ++ List.replicate (n/2) 92#u8)).push '"' = _ from word_push _ 34#u8]
  · rename_i even
    show _ = windowsFrom q _ 0 d ('"' :: chars l)
    rw [windowsFrom.eq_def,windowsFrom.eq_def q _ 0]
    have e : (n%2 == 1) = false := by simpa using even
    simp only [e,word_slashes,Nat.zero_div,Nat.zero_mod,List.replicate_zero,List.append_nil]
    rfl

/-- Other backslashes are ordinary. -/
theorem scan_slashes (q : Bool) (n : Nat) (o l : List Std.U8) (d : List String) (s : l.head? ≠ some 92#u8) (m : l.head? ≠ some 34#u8) :
    scan q (word o) d (List.replicate n 92#u8 ++ l) = scan q (word (o ++ List.replicate n 92#u8)) d l := by
  unfold scan
  rw [chars_slashes,runs,Nat.zero_add]
  cases l with
  | nil => show windowsFrom _ _ _ _ [] = windowsFrom _ _ _ _ []; rw [windowsFrom,windowsFrom,word_slashes,slashes]
  | cons b l =>
    have s : b.val ≠ 92 := fun h => s (by rw [List.head?_cons]; exact congrArg some (UScalar.eq_of_val_eq h))
    have m : b.val ≠ 34 := fun h => m (by rw [List.head?_cons]; exact congrArg some (UScalar.eq_of_val_eq h))
    show windowsFrom _ _ _ _ (Char.ofNat b.val :: _) = windowsFrom _ _ _ _ (Char.ofNat b.val :: _)
    rw [ordinary _ _ _ _ _ _ s m,ordinary _ _ _ _ _ _ s m,word_slashes,slashes]

theorem scan_open (o l : List Std.U8) (d : List String) : scan false (word o) d (34#u8 :: l) = scan true (word o) d l := by
  show windowsFrom false (word o) 0 d ('"' :: chars l) = _
  rw [windowsFrom.eq_def]; simp [slashes,scan,word]

theorem scan_twice (o l : List Std.U8) (d : List String) : scan true (word o) d (34#u8 :: 34#u8 :: l) = scan true (word (o ++ [34#u8])) d l := by
  show windowsFrom true (word o) 0 d ('"' :: '"' :: chars l) = _
  rw [windowsFrom.eq_def]
  simp only [slashes,Nat.zero_div,Nat.zero_mod]
  rw [show (word o).push '"' = _ from word_push o 34#u8]; rfl

theorem scan_close (o l : List Std.U8) (d : List String) (m : l.head? ≠ some 34#u8) : scan true (word o) d (34#u8 :: l) = scan false (word o) d l := by
  show windowsFrom true (word o) 0 d ('"' :: chars l) = _
  rw [windowsFrom.eq_def]
  simp only [slashes,Nat.zero_div,Nat.zero_mod]
  cases l with
  | nil => rfl
  | cons b l =>
    have m : b.val ≠ 34 := fun h => m (by rw [List.head?_cons]; exact congrArg some (UScalar.eq_of_val_eq h))
    show (match Char.ofNat b.val :: chars l with | '"'::cs => _ | cs => _) = _
    split
    · rename_i h; simp only [List.cons.injEq] at h; exact absurd ((is_char b _).mp h.1) m
    · rfl

/-- A word starts at the first byte that is not blank. -/
theorem scan_starts (b : Std.U8) (l : List Std.U8) (d : List String) (no : blank b = false) : scan false none d (b :: l) = scan false (word []) d (b :: l) := by
  by_cases s : b.val = 92
  · have later : ∀ (l : List Char) (n : Nat), windowsFrom false none (n+1) d l = windowsFrom false (word []) (n+1) d l := by
      have same : ∀ n, slashes (n+1) none = slashes (n+1) (word []) := fun n => rfl
      intro l
      induction l with
      | nil => intro n; rw [windowsFrom,windowsFrom,same]
      | cons c l ih =>
        intro n
        rw [windowsFrom.eq_def,windowsFrom.eq_def false (word [])]
        split
        · rfl
        · rename_i h; simp only [List.cons.injEq] at h; rw [← h.2]; exact ih _
        · by_cases one : (n+1)%2 = 1
          · simp only [one,beq_self_eq_true,ite_true]
            by_cases z : (n+1)/2 = 0
            · rw [z]; rfl
            · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero z; rw [hk,same]
          · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (n+1)/2 ≠ 0 by omega)
            rw [hk,same]
        · rw [same]
    show windowsFrom _ _ _ _ (Char.ofNat b.val :: _) = windowsFrom _ _ _ _ (Char.ofNat b.val :: _)
    rw [s]
    show windowsFrom _ _ _ _ ('\\' :: _) = windowsFrom _ _ _ _ ('\\' :: _)
    rw [windowsFrom,windowsFrom]; exact later _ 0
  · by_cases m : b.val = 34
    · show windowsFrom _ _ _ _ (Char.ofNat b.val :: _) = windowsFrom _ _ _ _ (Char.ofNat b.val :: _)
      rw [m]
      show windowsFrom _ _ _ _ ('"' :: _) = windowsFrom _ _ _ _ ('"' :: _)
      rw [windowsFrom.eq_def,windowsFrom.eq_def false (word [])]; rfl
    · show windowsFrom _ _ _ _ (Char.ofNat b.val :: _) = windowsFrom _ _ _ _ (Char.ofNat b.val :: _)
      rw [ordinary _ _ _ _ _ _ s m,ordinary _ _ _ _ _ _ s m,no]; rfl

theorem not_mark {b : Std.U8} (h : blank b = true) : b.val ≠ 92 ∧ b.val ≠ 34 := by
  simp only [blank,Bool.or_eq_true,beq_iff_eq] at h; omega

/-- A blank between words, and one that ends a word. -/
theorem scan_blank (b : Std.U8) (l : List Std.U8) (d : List String) (is : blank b = true) : scan false none d (b :: l) = scan false none d l := by
  show windowsFrom _ _ _ _ (Char.ofNat b.val :: _) = _
  rw [ordinary _ _ _ _ _ _ (not_mark is).1 (not_mark is).2,is]; rfl

theorem scan_ends (o l : List Std.U8) (d : List String) (is : ∀ b, l.head? = some b → blank b = true) : scan false (word o) d l = scan false none (text o :: d) l := by
  have fin : (word o).finish d = text o :: d := by simp [word,Word.finish,text]
  cases l with
  | nil => show windowsFrom _ _ _ _ [] = windowsFrom _ _ _ _ []; rw [windowsFrom,windowsFrom,slashes,slashes,fin]; rfl
  | cons b l =>
    have is := is b rfl
    rw [scan_blank b l _ is]
    show windowsFrom _ _ _ _ (Char.ofNat b.val :: _) = _
    rw [ordinary _ _ _ _ _ _ (not_mark is).1 (not_mark is).2,is,slashes,fin]; rfl

/-- The end of the text ends a word inside quotation marks, too. -/
theorem scan_unclosed (o : List Std.U8) (d : List String) : scan true (word o) d [] = scan false (word o) d [] := by
  show windowsFrom _ _ _ _ [] = windowsFrom _ _ _ _ []; rw [windowsFrom,windowsFrom]

/-- Words done already come first. -/
theorem scan_done (q : Bool) (w : Word) (d : List String) (l : List Std.U8) : scan q w d l = d.reverse ++ scan q w [] l := by
  have fin : ∀ (w : Word) (d e : List String), w.finish (d ++ e) = w.finish d ++ e := fun w d e => by cases w <;> rfl
  have all : ∀ (q : Bool) (w : Word) (n : Nat) (d e : List String) (l : List Char), windowsFrom q w n (d ++ e) l = e.reverse ++ windowsFrom q w n d l := by
    intro q w n d e l
    fun_induction windowsFrom q w n d l with
    | case1 q w n d => rw [windowsFrom,fin,List.reverse_append]
    | case2 q w n d cs ih => rw [windowsFrom,ih]
    | case3 q w n d cs w' h ih => rw [windowsFrom.eq_def]; simp only [h,ite_true]; exact ih
    | case4 w n d w' h cs ih => rw [windowsFrom.eq_def]; simp only [h]; exact ih
    | case5 w n d w' h cs no ih => rw [windowsFrom.eq_def]; simp only [h]; exact ih
    | case6 q w n d cs w' h q' ih => rw [windowsFrom.eq_def]; simp only [h,q']; exact ih
    | case7 q w n d c cs s m w' h ih => rw [windowsFrom.eq_def]; simp only [h,ite_true]; rw [fin]; exact ih
    | case8 q w n d c cs s m w' h ih => rw [windowsFrom.eq_def]; simp only [h]; exact ih
  exact all q w 0 [] d (chars l)

end DirectiveWords
