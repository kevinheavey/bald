/-!
Canonical response-file transport. Each argument is enclosed in double
quotes and followed by LF. These readers only need the language emitted
by the writer. They are not validators for arbitrary response files.
-/
namespace CliResponse

abbrev Bytes := List UInt8

def slash : UInt8 := 92
def quote : UInt8 := 34
def lf : UInt8 := 10

inductive ByteKind where
  | plain | space | syntax

/-- Outside quotes, GNU also separates arguments on VT and FF. -/
def byteKind (gnu : Bool) (n : Nat) : ByteKind :=
  if n = 9 ∨ n = 10 ∨ n = 13 ∨ n = 32 ∨ (gnu ∧ (n = 11 ∨ n = 12)) then .space
  else if n = 34 ∨ n = 39 ∨ n = 92 then .syntax
  else .plain

def emitPosix : Bytes → Bytes
  | [] => [quote, lf]
  | b :: bs =>
    if b = slash ∨ b = quote then slash :: b :: emitPosix bs
    else b :: emitPosix bs

def prepend (chunk : Bytes) (r : Option (Bytes × Bytes)) :=
  r.map fun (word, rest) => (chunk ++ word, rest)

def posix : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b = quote then
      match bs with
      | n :: rest => if n = lf then some ([], rest) else none
      | _ => none
    else if b = slash then
      match bs with
      | c :: rest => prepend [c] (posix rest)
      | _ => none
    else prepend [b] (posix bs)

theorem posix_word (word rest : Bytes) :
    posix (emitPosix word ++ rest) = some (word, rest) := by
  induction word with
  | nil => rfl
  | cons b bs ih =>
    rw [emitPosix]
    split
    · simp only [List.cons_append]
      rw [posix]
      simp [show slash ≠ quote by decide, ih, prepend]
    · rename_i h
      simp only [List.cons_append]
      rw [posix.eq_def]
      simp [not_or.mp h, ih, prepend]

def slashes (n : Nat) := List.replicate n slash

def emitWindows (n : Nat) : Bytes → Bytes
  | [] => slashes (2*n) ++ [quote, lf]
  | b :: bs =>
    if b = slash then emitWindows (n+1) bs
    else slashes (if b = quote then 2*n+1 else n) ++ b :: emitWindows 0 bs

/-- Count a run before deciding how much of it quotes the next byte. -/
def windows (n : Nat) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b = slash then windows (n+1) bs
    else if b = quote then
      if n % 2 = 1 then prepend (slashes (n/2) ++ [quote]) (windows 0 bs)
      else match bs with
        | c :: rest => if c = lf then some (slashes (n/2), rest) else none
        | [] => none
    else prepend (slashes n ++ [b]) (windows 0 bs)

theorem count (n k : Nat) (bs : Bytes) :
    windows k (slashes n ++ bs) = windows (k+n) bs := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [slashes, List.replicate_succ, List.cons_append, windows.eq_def]
    simp only [↓reduceIte]
    rw [← slashes, ih, show k+1+n = k+n.succ by omega]

theorem windows_word (word rest : Bytes) (n : Nat) :
    windows 0 (emitWindows n word ++ rest) = some (slashes n ++ word, rest) := by
  have diff : quote ≠ slash := by decide
  induction word generalizing n with
  | nil =>
    rw [emitWindows, List.append_assoc, count, Nat.zero_add, windows.eq_def]
    simp [diff, show 2*n / 2 = n by omega]
  | cons b bs ih =>
    rw [emitWindows]
    split
    · subst b
      rw [ih]
      simp [slashes, List.replicate_succ']
    · rename_i h
      rw [List.append_assoc, List.cons_append, count, Nat.zero_add, windows.eq_def]
      by_cases q : b = quote
      · subst b
        simp [diff, show (2*n+1) % 2 = 1 by omega, show (2*n+1) / 2 = n by omega,
          ih, prepend, slashes]
      · simp [h, q, ih, prepend, slashes]

def emit (win : Bool) (word : Bytes) :=
  quote :: (if win then emitWindows 0 word else emitPosix word)

def readWord (win : Bool) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs => if b = quote then (if win then windows 0 bs else posix bs) else none

theorem word_suffix (win : Bool) (word rest : Bytes) :
    readWord win (emit win word ++ rest) = some (word, rest) := by
  cases win
  · exact posix_word word rest
  · exact windows_word word rest 0

def readAll (win : Bool) : Nat → Bytes → Option (List Bytes)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, b :: bs => do
    let (word, rest) ← readWord win (b :: bs)
    return word :: (← readAll win fuel rest)

theorem transport (win : Bool) (argv : List Bytes) (fuel : Nat) (h : argv.length ≤ fuel) :
    readAll win fuel (argv.flatMap (emit win)) = some argv := by
  induction argv generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons w ws ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [List.flatMap_cons]
      have one := word_suffix win w (ws.flatMap (emit win))
      simp only [emit, List.cons_append] at one ⊢
      rw [readAll, one]
      simp [ih fuel (by simpa using h)]

theorem enough (win : Bool) (argv : List Bytes) :
    argv.length ≤ (argv.flatMap (emit win)).length := by
  induction argv with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, emit, List.length_cons]
    omega

theorem roundtrip (win : Bool) (argv : List Bytes) :
    let raw := argv.flatMap (emit win)
    readAll win raw.length raw = some argv :=
  transport win argv _ (enough win argv)

end CliResponse
