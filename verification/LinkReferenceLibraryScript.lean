import LinkReferenceSuits

/-! The script that stands for a library, such as glibc's `libc.so`. GNU ld reads the names in it with
rules of their own: `-lNAME` and `a,b` are one word, and most punctuation belongs to a name. This reader
takes the scripts on which GNU ld's rules and those of a larger grammar agree, and refuses the others. -/
namespace LinkReference.LibraryScript

/-- The words of a script. A quoted one is a name, whatever it spells. -/
inductive Token where
  /-- One of `(`, `)`, `,` and `;`. -/
  | mark (byte : UInt8)
  | plain (bytes : List UInt8)
  | quoted (bytes : List UInt8)
  deriving Repr, DecidableEq

def space (b : UInt8) : Bool := b == 32 || b == 10 || b == 9 || b == 13
def marks (b : UInt8) : Bool := b == 40 || b == 41 || b == 44 || b == 59
def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def letter (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)

/-- Letters, digits and `_./+-:=$~`. -/
def named (b : UInt8) : Bool :=
  letter b || digit b || b == 95 || b == 46 || b == 47 || b == 43 || b == 45 || b == 58 || b == 61 || b == 36 || b == 126

/-- What follows the end of a comment. -/
def comment : List UInt8 → Option (List UInt8)
  | 42 :: 47 :: bs => some bs
  | _ :: bs => comment bs
  | [] => none

/-- What stands before the next quote, and what follows it. -/
def quote : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: bs => if b == 34 then some ([],bs) else (quote bs).map fun (w,r) => (b :: w,r)

/-- How many parentheses are open behind this mark. -/
def depth (d : Nat) (b : UInt8) : Nat := if b == 40 then d+1 else if b == 41 then d-1 else d

/-- Split a script of at most so many bytes, inside `d` parentheses. GNU ld takes a comma behind a name into the
name, but not one behind a number. A `#` starts a comment, except in a list: there GNU ld takes the words behind it for names. -/
def tokens : Nat → Nat → List UInt8 → Option (List Token)
  | _,_,[] => some []
  | 0,_,_ :: _ => none
  | k+1,d,b :: bs =>
    if space b then tokens k d bs
    else if marks b then (tokens k (depth d b) bs).map (.mark b :: ·)
    else if b == 35 then if d == 0 then tokens k d (bs.dropWhile (· != 10)) else none
    else if b == 47 && bs.head? == some 42 then (comment bs.tail).bind (tokens k d)
    else if b == 34 then (quote bs).bind fun (w,r) => (tokens k d r).map (.quoted w :: ·)
    else
      let w := (b :: bs).takeWhile named
      let r := (b :: bs).dropWhile named
      if w.isEmpty || (r.head? == some 44 && !digit b) then none else (tokens k d r).map (.plain w :: ·)

/-- A file that a script names. -/
structure Name where
  text : String
  quoted : Bool := false
  /-- Whether AS_NEEDED holds it. -/
  needed : Bool := false
  deriving Repr, DecidableEq

inductive Command where
  | files (group : Bool) (names : List Name)
  /-- OUTPUT_FORMAT with one name, or three. -/
  | format (names : List String)
  | arch (name : String)
  | target (name : String)
  | dir (path : String)
  /-- Whether the number of an ASSERT is not zero. -/
  | assert (holds : Bool) (message : String)
  /-- The commands of another file. -/
  | «include» (name : String)
  deriving Repr, DecidableEq

def spell (bytes : List UInt8) : Option String := String.fromUTF8? ⟨bytes.toArray⟩

/-- Whether GNU ld takes an unquoted word for the name of a file or `-lNAME`. -/
def isFile : List UInt8 → Bool
  | 45 :: 108 :: _ :: _ => true
  | b :: _ => letter b || b == 95 || b == 46 || b == 47 || b == 36 || b == 126 || b == 61
  | [] => false

def word (name : String) : Token := .plain name.toUTF8.data.toList

/-- The names up to the end of a list. `want` says that a name has to come: a list is not empty, and a comma is
between two names. -/
def list (needed want : Bool) : List Token → Option (List Name × List Token)
  | .mark 41 :: ts => if want then none else if needed then list false false ts else some ([],ts)
  | .mark 44 :: ts => if want then none else list needed true ts
  | .quoted w :: ts => do
    let text ← spell w
    let (ns,r) ← list needed false ts
    if w.isEmpty then none else some (⟨text,true,needed⟩ :: ns,r)
  | .plain w :: ts =>
    if .plain w == word "AS_NEEDED" then
      match ts with
      | .mark 40 :: ts => if needed then none else list true true ts
      | _ => none
    else do
      let text ← spell w
      let (ns,r) ← list needed false ts
      if isFile w then some (⟨text,false,needed⟩ :: ns,r) else none
  | _ => none

/-- The name of a machine. -/
def value : Token → Option String
  | .plain w | .quoted w => spell w
  | .mark _ => none

/-- The path of a directory or of a script. GNU ld wants quotes around one that starts with `=`. -/
def path : Token → Option String
  | .quoted w => if w.isEmpty then none else spell w
  | .plain w => if isFile w && !([45,61,36].contains (w.headD 0)) then spell w else none
  | .mark _ => none

/-- Whether a number is not zero. GNU ld keeps only 64 bits of one, and reads one that starts with 0 as octal. -/
def nonzero : Token → Option Bool
  | .plain w => if w == [48] then some false else if w.all digit && w.length ≤ 19 && w.headD 48 != 48 then some true else none
  | _ => none

/-- The name of a format. -/
def formatName : Token → Option String
  | .plain w | .quoted w => if w.isEmpty || !w.all named then none else spell w
  | .mark _ => none

/-- Read one command. -/
def command : List Token → Option (Command × List Token)
  | t :: .mark 40 :: ts =>
    if t == word "INPUT" then (list false true ts).map fun (ns,r) => (.files false ns,r)
    else if t == word "GROUP" then (list false true ts).map fun (ns,r) => (.files true ns,r)
    else match ts with
    | a :: .mark 41 :: ts =>
      if t == word "OUTPUT_FORMAT" then (formatName a).map fun a => (.format [a],ts)
      else if t == word "OUTPUT_ARCH" then (value a).map fun a => (.arch a,ts)
      else if t == word "TARGET" then (value a).map fun a => (.target a,ts)
      else if t == word "SEARCH_DIR" then (path a).map fun a => (.dir a,ts)
      else none
    | a :: .mark 44 :: .quoted m :: .mark 41 :: ts => do
      if t == word "ASSERT" then some (.assert (← nonzero a) (← spell m),ts) else none
    | a :: .mark 44 :: b :: .mark 44 :: c :: .mark 41 :: ts => do
      if t == word "OUTPUT_FORMAT" then some (.format [← formatName a,← formatName b,← formatName c],ts) else none
    | _ => none
  | t :: a :: ts => if t == word "INCLUDE" then (path a).map fun a => (.include a,ts) else none
  | _ => none

/-- Read at most so many commands. -/
def commands : Nat → List Token → Option (List Command)
  | _,[] => some []
  | 0,_ :: _ => none
  | k+1,.mark 59 :: ts => commands k ts
  | k+1,ts => do
    let (c,r) ← command ts
    return c :: (← commands k r)

end LinkReference.LibraryScript
