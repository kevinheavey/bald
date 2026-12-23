import CoreLinkDisk

/-! Archive files, regular and thin, with the member names of GNU, BSD
and COFF tools. The symbol index is skipped, since the members themselves
say what they define. -/
namespace CoreLink.Archive

/-- A member as its header describes it. -/
structure Entry where
  name : String
  /-- Position of the header. -/
  offset : Nat
  /-- None in a thin archive, where the name is the path of a file. -/
  data : Option ByteArray
  /-- Set in a thin archive whose file is itself an archive: the position
  of the member's header in that file. -/
  inner : Option Nat := none
  deriving Inhabited

def isRegular (b : ByteArray) : Bool := b.extract 0 8 == "!<arch>\n".toUTF8
def isThin (b : ByteArray) : Bool := b.extract 0 8 == "!<thin>\n".toUTF8
def recognizes (b : ByteArray) : Bool := isRegular b || isThin b

/-- Digits followed only by spaces. -/
def decimal (s : String) : Result Nat :=
  let digits := s.trimAsciiEnd.toString
  match digits.toNat? with
  | some n => if digits.toList.all Char.isDigit then .ok n else .error "invalid archive number"
  | none => .error "invalid archive number"

/-- Members of the archive itself: symbol indices and the long names. -/
def special (raw : String) : Bool :=
  ["/","//","/SYM64/"].contains raw || (raw.startsWith "/<" && raw.endsWith ">/")

/-- The symbol index of BSD tools, which comes first. -/
def bsdIndex (name : String) : Bool :=
  ["__.SYMDEF","__.SYMDEF SORTED","__.SYMDEF_64","__.SYMDEF_64 SORTED"].contains name

/-- The first NUL or newline from `p`. -/
def nameEnd (table : ByteArray) (p : Nat) : Option Nat :=
  if p < table.size then
    if table.get! p == 0 || table.get! p == 10 then some p else nameEnd table (p+1)
  else none
termination_by table.size-p

/-- Names in the `//` member end with "/\n" in GNU archives and NUL in
COFF ones. -/
def longName (table : ByteArray) (at_ : Nat) : Result String := do
  let some stop := nameEnd table at_ | throw "invalid long archive name"
  let name := spell (table.extract at_ stop)
  return if table.get! stop == 10 then (name.dropSuffix "/").toString else name

/-- A name in the header itself, or a position in the table. -/
def shortName (names : Option ByteArray) (raw : String) : Result String :=
  match raw.dropPrefix? "/" with
  | some digits => do
    let some table := names | throw "missing long archive names"
    -- GNU ar can leave the slash of an earlier, shorter name in the last column.
    longName table (← decimal (digits.toString.dropSuffix "/").toString)
  | none => .ok (raw.dropSuffix "/").toString

/-- GNU ar writes `/NAME:POSITION` in a thin archive for a member of
another archive. -/
def innerName (raw : String) : Result (String × Option Nat) :=
  match raw.splitOn ":" with
  | [name,at_] => if name.startsWith "/" then return (name,some (← decimal at_)) else return (raw,none)
  | _ => return (raw,none)

structure Step where
  /-- None for a member of the archive itself. -/
  entry : Option Entry
  names : Option ByteArray
  next : Nat

/-- Read the header at `p`, given the table of long names so far. -/
def step (thin : Bool) (b : ByteArray) (names : Option ByteArray) (p : Nat) : Result Step := do
  let raw := (spell (← slice b p 16)).trimAsciiEnd.toString
  require ((← field b (p+58) 2) == 0x0a60) "invalid archive header"
  let size ← decimal (spell (← slice b (p+48) 10))
  let start := p+60
  let after := start+size+size%2
  if special raw then
    let data ← slice b start size
    return ⟨none,if raw == "//" then some data else names,after⟩
  -- BSD stores a long name in front of the contents.
  if let some digits := raw.dropPrefix? "#1/" then
    require (!thin) "BSD names in a thin archive"
    let n ← decimal digits.toString
    require (n ≤ size) "invalid long archive name"
    let whole ← slice b start n
    let name := text whole 0 n
    let data ← slice b (start+n) (size-n)
    return ⟨if p == 8 && bsdIndex name then none else some ⟨name,p,some data,none⟩,names,after⟩
  if thin then
    let (raw,inner) ← innerName raw
    return ⟨some ⟨← shortName names raw,p,none,inner⟩,names,start⟩
  let name ← shortName names raw
  let data ← slice b start size
  return ⟨if p == 8 && bsdIndex name then none else some ⟨name,p,some data,none⟩,names,after⟩

def steps (thin : Bool) (b : ByteArray) (names : Option ByteArray) (p : Nat) (out : List Entry) : Result (List Entry) :=
  if p < b.size then
    match step thin b names p with
    | .error e => .error e
    | .ok s => if p < s.next then steps thin b s.names s.next (s.entry.toList ++ out) else .error "invalid archive header"
  else .ok out
termination_by b.size-p

/-- The members in file order. -/
def read (b : ByteArray) : Result (List Entry) := do
  require (recognizes b) "not an archive"
  return (← steps (isThin b) b none 8 []).reverse

/-- Entries from last to first. Each one's contents lie between its own
header and the header that follows, or `stop` for the last. -/
def Before (b : ByteArray) : Nat → List Entry → Prop
  | _, [] => True
  | stop, e::es => e.offset < stop ∧
    (∀ d, e.data = some d → ∃ p n, e.offset+60 ≤ p ∧ p+n ≤ min stop b.size ∧ d = b.extract p (p+n)) ∧
    Before b e.offset es

private theorem Before.mono {b : ByteArray} {es : List Entry} {m n : Nat} (le : m ≤ n) (h : Before b m es) :
    Before b n es := by
  cases es with
  | nil => trivial
  | cons e es =>
    refine ⟨by have := h.1; omega,fun d hd => ?_,h.2.2⟩
    obtain ⟨p,k,a,c,eq⟩ := h.2.1 d hd
    exact ⟨p,k,a,by omega,eq⟩

private theorem step_entry {thin : Bool} {b : ByteArray} {names : Option ByteArray} {p : Nat} {s : Step}
    (ok : step thin b names p = .ok s) {e : Entry} (mem : s.entry = some e) :
    e.offset = p ∧ ∀ d, e.data = some d →
      ∃ q n, p+60 ≤ q ∧ q+n ≤ min s.next b.size ∧ d = b.extract q (q+n) := by
  unfold step at ok
  simp only [bind_ok] at ok
  obtain ⟨_,_,_,_,_,_,_,_,size,_,ok⟩ := ok
  split at ok
  · simp only [bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    cases mem
  split at ok
  · simp only [bind_ok,pure,Except.pure,Except.ok.injEq,require_ok] at ok
    obtain ⟨_,_,n,_,_,le,_,_,d,hd,rfl⟩ := ok
    obtain ⟨fits,eq⟩ := slice_ok hd
    simp only [decide_eq_true_eq] at le
    split at mem
    · exact nomatch mem
    injection mem with mem
    subst mem
    refine ⟨rfl,fun x hx => ?_⟩
    injection hx with hx
    subst hx
    exact ⟨_,_,by omega,by simp only; omega,eq⟩
  · split at ok
    · simp only [bind_ok,pure,Except.pure,Except.ok.injEq] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok
      injection mem with mem
      subst mem
      exact ⟨rfl,fun x hx => by cases hx⟩
    · simp only [bind_ok,pure,Except.pure,Except.ok.injEq] at ok
      obtain ⟨_,_,d,hd,rfl⟩ := ok
      obtain ⟨fits,eq⟩ := slice_ok hd
      split at mem
      · exact nomatch mem
      injection mem with mem
      subst mem
      refine ⟨rfl,fun x hx => ?_⟩
      injection hx with hx
      subst hx
      exact ⟨_,_,Nat.le_refl _,by simp only; omega,eq⟩

private theorem steps_before {thin : Bool} {b : ByteArray} (names : Option ByteArray) (p : Nat) (out : List Entry)
    {es : List Entry} (ok : steps thin b names p out = .ok es) (before : Before b p out) :
    ∃ stop, Before b stop es := by
  unfold steps at ok
  split at ok
  · split at ok
    · cases ok
    · rename_i s hs
      split at ok
      · rename_i lt
        refine steps_before _ _ _ ok ?_
        cases he : s.entry with
        | none => exact before.mono (Nat.le_of_lt lt)
        | some e =>
          obtain ⟨eq,data⟩ := step_entry hs he
          exact ⟨by omega,by rw [eq]; exact data,by rw [eq]; exact before⟩
      · cases ok
  · cases ok
    exact ⟨p,before⟩
termination_by b.size-p

/-- Members keep their bytes and never share any. -/
theorem read_exact {b : ByteArray} {es : List Entry} (ok : read b = .ok es) :
    ∃ stop, Before b stop es.reverse := by
  simp only [read,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨_,_,xs,ok,rfl⟩ := ok
  rw [List.reverse_reverse]
  exact steps_before _ _ _ ok trivial

/-- A member's name as text, for messages and paths. -/
def readable (name : String) : String := (String.fromUTF8? (plain name)).getD name

/-- A member of the archive `file` in the folder `dir`. Those of a thin archive
are read from the files that it names, relative to the archive. -/
def fetch [Disk m] (file dir : String) (e : Entry) : m Member := do
  let name := readable e.name
  match e.data with
  | some data => return ⟨e.name,s!"{file}({name})",e.offset,data⟩
  | none =>
    let path := if name.startsWith "/" then name else s!"{dir}/{name}"
    let file ← Disk.read path
    let some p := e.inner | return ⟨e.name,path,e.offset,file⟩
    let some x := (← Disk.lift (label path (read file))).find? (·.offset == p)
      | Disk.fail s!"{path}: no archive member at {p}"
    let some data := x.data | Disk.fail s!"{path}: a thin archive inside another"
    return ⟨x.name,s!"{path}({readable x.name})",e.offset,data⟩

/-- The members with their contents. -/
def load [Disk m] (file : String) (b : ByteArray) : m (Array Member) := do
  let dir := ((System.FilePath.mk file).parent.getD ".").toString
  (← Disk.lift (label file (read b))).toArray.mapM (fetch file dir)

end CoreLink.Archive
