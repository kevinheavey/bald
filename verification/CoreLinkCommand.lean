import CoreLinkDisk

/-! Split a line of text into arguments, and read `@FILE` arguments. Unix
linkers and LLVM's use the GNU rules, and `lld-link` and PE directives the
Windows ones. Options themselves belong to each format. -/
namespace CoreLink.Command

/-- The argument read so far, last character first. None between arguments. -/
abbrev Word := Option (List Char)

def Word.push (w : Word) (c : Char) : Word := some (c :: w.getD [])

def Word.finish (w : Word) (done : List String) : List String :=
  match w with
  | none => done
  | some cs => String.ofList cs.reverse :: done

/-- A vertical tab and a form feed count too. -/
def unixSpace (c : Char) : Bool := c.isWhitespace || c == '\x0b' || c == '\x0c'

/-- LLVM's rules, and those of GNU binutils before 2.43. `quote` is the open quotation mark, and `done`
holds the arguments so far, last first. A backslash takes the next character literally, also
inside either kind of quotes. -/
def llvmFrom (lld : Bool) (quote : Option Char) (word : Word) (done : List String) : List Char → List String
  | [] => (word.finish done).reverse
  | '\\'::cs =>
    match cs with
    | [] => (Word.finish (some (if lld then '\\' :: word.getD [] else word.getD [])) done).reverse
    | c::cs => llvmFrom lld quote (word.push c) done cs
  | c::cs =>
    match quote with
    | some q => if c == q then llvmFrom lld none word done cs else llvmFrom lld quote (word.push c) done cs
    | none =>
      if c == '"' || c == '\'' then llvmFrom lld (some c) (some (word.getD [])) done cs
      else if (if lld then c.isWhitespace else unixSpace c) then llvmFrom lld none none (word.finish done) cs
      else llvmFrom lld none (word.push c) done cs

def splitLlvm (s : String) : List String := llvmFrom false none none [] s.toList

/-- What a backslash still escapes inside double quotes. -/
def escapes (c : Char) : Bool := c == '\n' || c == '"' || c == '$' || c == '\\' || c == '`'

/-- The rules of GNU binutils since 2.43. A backslash is an ordinary character inside single quotes, and inside
double quotes before a character that it does not escape. Together with a line break it stands for nothing. -/
def gnuFrom (quote : Option Char) (word : Word) (done : List String) : List Char → List String
  | [] => (word.finish done).reverse
  | '\\'::cs =>
    if quote == some '\'' then gnuFrom quote (word.push '\\') done cs
    else match cs with
      | [] => (Word.finish (some (word.getD [])) done).reverse
      | c::cs =>
        let word := if quote == some '"' && !escapes c then word.push '\\' else some (word.getD [])
        gnuFrom quote (if c == '\n' then word else word.push c) done cs
  | c::cs =>
    match quote with
    | some q => if c == q then gnuFrom none word done cs else gnuFrom quote (word.push c) done cs
    | none =>
      if c == '"' || c == '\'' then gnuFrom (some c) (some (word.getD [])) done cs
      else if unixSpace c then gnuFrom none none (word.finish done) cs
      else gnuFrom none (word.push c) done cs

def splitGnu (s : String) : List String := gnuFrom none none [] s.toList

def windowsSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\x00'

/-- Add backslashes that no quotation mark follows, or half of those before one. -/
def slashes : Nat → Word → Word
  | 0, w => w
  | n+1, w => slashes n (w.push '\\')

/-- `count` backslashes come just before. They are ordinary characters
unless a quotation mark follows, which an odd number makes literal. Two
marks inside quotes are one literal mark. -/
def windowsFrom (quoted : Bool) (word : Word) (count : Nat) (done : List String) : List Char → List String
  | [] => ((slashes count word).finish done).reverse
  | '\\'::cs => windowsFrom quoted word (count+1) done cs
  | '"'::cs =>
    let word := slashes (count/2) word
    if count%2 == 1 then windowsFrom quoted (word.push '"') 0 done cs
    else if quoted then
      match cs with
      | '"'::cs => windowsFrom true (word.push '"') 0 done cs
      | cs => windowsFrom false word 0 done cs
    else windowsFrom true (some (word.getD [])) 0 done cs
  | c::cs =>
    let word := slashes count word
    if !quoted && windowsSpace c then windowsFrom false none 0 (word.finish done) cs
    else windowsFrom quoted (word.push c) 0 done cs

def splitWindows (s : String) : List String := windowsFrom false none 0 [] s.toList

/-- UTF-16 code units as characters. A unit without its partner is replaced. -/
def utf16 (big : Bool) (b : ByteArray) (p : Nat) (out : List Char) : List Char :=
  if p+2 ≤ b.size then
    let unit := fun q => if big then (b.get! q).toNat*256+(b.get! (q+1)).toNat else (b.get! q).toNat+(b.get! (q+1)).toNat*256
    let x := unit p
    let y := if p+4 ≤ b.size then unit (p+2) else 0
    if 0xd800 ≤ x && x < 0xdc00 && 0xdc00 ≤ y && y < 0xe000 then
      utf16 big b (p+4) (Char.ofNat (0x10000+(x-0xd800)*1024+(y-0xdc00)) :: out)
    else utf16 big b (p+2) ((if 0xd800 ≤ x && x < 0xe000 then '\ufffd' else Char.ofNat x) :: out)
  else out.reverse
termination_by b.size-p

/-- How a platform writes response files. -/
inductive Style where
  | gnu
  | llvm
  /-- LLVM ELF response files keep VT, FF and a final backslash. -/
  | lld
  /-- The text can also be UTF-16, and start with a byte order mark. -/
  | windows
  deriving DecidableEq, Repr, Inhabited

def Style.split : Style → String → List String
  | .gnu => splitGnu
  | .llvm => splitLlvm
  | .lld => fun s => llvmFrom true none none [] s.toList
  | .windows => splitWindows

/-- GNU tools hold the file as a C string, so its first zero byte ends it. -/
def Style.text (style : Style) (b : ByteArray) : Option String :=
  let mark := (b.extract 0 2).toList
  if style == .windows && mark == [0xff,0xfe] then some (String.ofList (utf16 false b 2 []))
  else if style == .windows && mark == [0xfe,0xff] then some (String.ofList (utf16 true b 2 []))
  else if style == .windows && (b.extract 0 3).toList == [0xef,0xbb,0xbf] then String.fromUTF8? (b.extract 3 b.size)
  else if style == .gnu then String.fromUTF8? ⟨b.data.takeWhile (· != 0)⟩
  else String.fromUTF8? b

/-- Replace each `@FILE` by the arguments in the file. A name that cannot be
opened stays an ordinary argument. The depth bound stops a file that
includes itself. -/
def expand [Disk m] (style : Style) : Nat → List String → m (List String)
  | 0,_ => Disk.fail "response files are nested too deeply"
  | fuel+1,args => do
    let parts ← args.mapM fun arg => do
      let path := (arg.drop 1).toString
      if ← pure (arg.startsWith "@") <&&> Disk.present path then
        let some text := style.text (← Disk.read path) | Disk.fail s!"{path} is not UTF-8 text"
        expand style fuel (style.split text)
      else pure [arg]
    return parts.flatten

/-! Any list of arguments can be written so that it reads back the same. -/

def quoteUnix (arg : String) : List Char :=
  '"' :: arg.toList.flatMap (fun c => if c == '"' || c == '\\' then ['\\',c] else [c]) ++ ['"']

def quoteWindows (arg : String) : List Char := '"' :: body 0 arg.toList ++ ['"']
where
  /-- Backslashes are doubled only before a quotation mark. -/
  body (count : Nat) : List Char → List Char
    | [] => List.replicate (2*count) '\\'
    | '\\'::cs => body (count+1) cs
    | '"'::cs => List.replicate (2*count+1) '\\' ++ '"' :: body 0 cs
    | c::cs => List.replicate count '\\' ++ c :: body 0 cs

/-- Both kinds of Unix linkers read a quoted argument to its closing mark. -/
private theorem unix_body (word : Word) (done : List String) (cs rest : List Char) :
    llvmFrom false (some '"') word done (cs.flatMap (fun c => if c == '"' || c == '\\' then ['\\',c] else [c]) ++ rest) =
        llvmFrom false (some '"') (cs.foldl Word.push word) done rest ∧
      gnuFrom (some '"') word done (cs.flatMap (fun c => if c == '"' || c == '\\' then ['\\',c] else [c]) ++ rest) =
        gnuFrom (some '"') (cs.foldl Word.push word) done rest := by
  induction cs generalizing word with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    by_cases q : c = '"'
    · subst q
      simpa [llvmFrom,gnuFrom,escapes,Word.push] using ih (some ('"' :: word.getD []))
    by_cases b : c = '\\'
    · subst b
      simpa [llvmFrom,gnuFrom,escapes,Word.push] using ih (some ('\\' :: word.getD []))
    have plain : (c == '"' || c == '\\') = false := by simp [q,b]
    simp only [List.flatMap_cons,plain,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,List.foldl_cons]
    rw [llvmFrom,gnuFrom]
    · simpa [q] using ih (word.push c)
    all_goals simp [b]

private theorem push_all (cs : List Char) (w : List Char) :
    cs.foldl Word.push (some w) = some (cs.reverse++w) := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih => simp [Word.push,ih]

theorem splitLlvm_quote (args : List String) :
    splitLlvm (String.ofList (args.flatMap fun a => quoteUnix a ++ ['\n'])) = args := by
  suffices ∀ done, llvmFrom false none none done (args.flatMap fun a => quoteUnix a ++ ['\n']) = done.reverse ++ args by
    simpa [splitLlvm] using this []
  induction args with
  | nil => intro done; simp [llvmFrom,Word.finish]
  | cons a args ih =>
    intro done
    have mark : unixSpace '\n' = true := by decide
    simp only [List.flatMap_cons,quoteUnix,List.cons_append,List.append_assoc]
    rw [llvmFrom]
    · simp only [beq_self_eq_true,Bool.true_or,ite_true,Option.getD_none]
      rw [(unix_body _ _ _ _).1,push_all]
      simp only [List.nil_append,List.append_nil]
      rw [llvmFrom]
      · simp only [beq_self_eq_true,ite_true]
        rw [llvmFrom]
        · simpa [mark,Word.finish,quoteUnix] using ih (a::done)
        · simp
      · simp
    · simp

theorem splitGnu_quote (args : List String) :
    splitGnu (String.ofList (args.flatMap fun a => quoteUnix a ++ ['\n'])) = args := by
  suffices ∀ done, gnuFrom none none done (args.flatMap fun a => quoteUnix a ++ ['\n']) = done.reverse ++ args by
    simpa [splitGnu] using this []
  induction args with
  | nil => intro done; simp [gnuFrom,Word.finish]
  | cons a args ih =>
    intro done
    have mark : unixSpace '\n' = true := by decide
    simp only [List.flatMap_cons,quoteUnix,List.cons_append,List.append_assoc]
    rw [gnuFrom]
    · simp only [beq_self_eq_true,Bool.true_or,ite_true,Option.getD_none]
      rw [(unix_body _ _ _ _).2,push_all]
      simp only [List.nil_append,List.append_nil]
      rw [gnuFrom]
      · simp only [beq_self_eq_true,ite_true]
        rw [gnuFrom]
        · simpa [mark,Word.finish,quoteUnix] using ih (a::done)
        · simp
      · simp
    · simp

private theorem slashes_all (n : Nat) (w : List Char) :
    slashes n (some w) = some (List.replicate n '\\' ++ w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [slashes,Word.push,Option.getD_some,ih,List.replicate_succ']
    simp

private theorem read_slashes (n : Nat) (quoted : Bool) (word : Word) (count : Nat) (done : List String) (cs : List Char) :
    windowsFrom quoted word count done (List.replicate n '\\' ++ cs) = windowsFrom quoted word (count+n) done cs := by
  induction n generalizing count with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append]
    rw [windowsFrom,ih]
    congr 1
    omega

/-- The rest of a quoted argument, after `count` backslashes. -/
private theorem windows_body (cs : List Char) (count : Nat) (w : List Char) (done : List String) (rest : List Char)
    (apart : ∀ r, rest ≠ '"'::r) :
    windowsFrom true (some w) 0 done (quoteWindows.body count cs ++ '"'::rest) =
      windowsFrom false (some (cs.reverse ++ (List.replicate count '\\' ++ w))) 0 done rest := by
  fun_induction quoteWindows.body count cs generalizing w with
  | case1 count =>
    rw [read_slashes,windowsFrom.eq_def]
    have half : (0+2*count)/2 = count := by omega
    have even : ((0+2*count)%2 == 1) = false := by simp
    simp only [half,even,slashes_all,Bool.false_eq_true,ite_false,ite_true,List.reverse_nil,List.nil_append]
  | case2 count cs ih =>
    have move : List.replicate count '\\' ++ '\\'::w = '\\'::(List.replicate count '\\' ++ w) := by
      rw [← List.cons_append,← List.replicate_succ,List.replicate_succ',List.append_assoc]
      rfl
    rw [ih]
    simp [List.replicate_succ',move]
  | case3 count cs ih =>
    rw [List.append_assoc,read_slashes,List.cons_append,windowsFrom.eq_def]
    have half : (0+(2*count+1))/2 = count := by omega
    have odd : ((0+(2*count+1))%2 == 1) = true := by simp
    simp only [half,odd,slashes_all,ite_true,Word.push,Option.getD_some]
    rw [ih]
    simp
  | case4 count c cs a b ih =>
    rw [List.append_assoc,read_slashes,List.cons_append]
    rw [windowsFrom]
    · simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,Nat.zero_add,slashes_all,Word.push,Option.getD_some]
      rw [ih]
      simp
    · exact a
    · exact b

theorem splitWindows_quote (args : List String) :
    splitWindows (String.ofList (args.flatMap fun a => quoteWindows a ++ ['\n'])) = args := by
  suffices ∀ done, windowsFrom false none 0 done (args.flatMap fun a => quoteWindows a ++ ['\n']) =
      done.reverse ++ args by simpa [splitWindows] using this []
  induction args with
  | nil => intro done; simp [windowsFrom,slashes,Word.finish]
  | cons a args ih =>
    intro done
    simp only [List.flatMap_cons,quoteWindows,List.cons_append,List.append_assoc,List.nil_append]
    rw [windowsFrom.eq_def]
    simp only [Nat.zero_div,slashes,Nat.zero_mod,Nat.reduceBEq,Bool.false_eq_true,ite_false,Option.getD_none]
    rw [windows_body _ _ _ _ _ (by simp)]
    rw [windowsFrom]
    · have mark : windowsSpace '\n' = true := by decide
      simpa [mark,slashes,Word.finish,quoteWindows] using ih (a::done)
    · simp
    · simp

end CoreLink.Command
