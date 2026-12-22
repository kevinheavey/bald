import SystemLinkOptions

/-! Text files standing in for a library, such as the system's libc.so.
They list inputs with INPUT, GROUP and AS_NEEDED. A file which also
controls placement is not a library and is rejected. -/
namespace SystemLink.Script

/-- Names end at white space, commas and parentheses. -/
def tokens (text : String) : Result (List String) := Id.run do
  let mut out : List String := []
  let mut word := ""
  let mut cs := text.toList
  let mut comment := false
  let mut quoted := false
  while !cs.isEmpty do
    let c := cs.head!
    let next := cs.tail.head?
    cs := cs.tail
    if comment then
      if c == '*' && next == some '/' then
        comment := false
        cs := cs.tail
    else if quoted then
      if c == '"' then
        quoted := false
        out := word :: out
        word := ""
      else word := word.push c
    else if c == '/' && next == some '*' then
      comment := true
      cs := cs.tail
    else if c.isWhitespace || "(),;\"".toList.contains c then
      if !word.isEmpty then
        out := word :: out
        word := ""
      if c == '(' || c == ')' then out := String.singleton c :: out
      if c == '"' then quoted := true
    else word := word.push c
  if comment || quoted then return .error "unterminated linker script"
  if !word.isEmpty then out := word :: out
  return .ok out.reverse

private def item (mode : Mode) (word : String) : Item :=
  match word.dropPrefix? "-l" with
  | some name => .library name.toString mode
  | none => .file word mode

/-- The names up to the closing parenthesis. AS_NEEDED applies to
its own list and cannot nest. -/
private def names (mode : Mode) (nested : Bool) : List String → Result (List Item × List String)
  | [] => .error "unterminated linker script list"
  | ")"::rest => .ok ([],rest)
  | "AS_NEEDED"::"("::rest => do
    require (!nested) "nested AS_NEEDED"
    let inner := rest.takeWhile (· != ")")
    require (inner.length < rest.length && !inner.contains "(") "unterminated AS_NEEDED"
    let (tail,left) ← names mode nested (rest.drop (inner.length+1))
    return (inner.map (item {mode with asNeeded := true}) ++ tail,left)
  | "("::_ => .error "unexpected parenthesis in linker script"
  | word::rest => do
    let (tail,left) ← names mode nested rest
    return (item mode word :: tail,left)
termination_by words => words.length
decreasing_by
  all_goals simp_all only [List.length_cons, List.length_drop]
  all_goals omega

structure Library where
  items : List Item := []
  dirs : List String := []

partial def commands (mode : Mode) (acc : Library) : List String → Result Library
  | [] => .ok acc
  | "OUTPUT_FORMAT"::"("::format::rest => do
    let formats := format :: rest.takeWhile (· != ")")
    require (formats.all (· == "elf64-x86-64")) s!"unsupported output format {format}"
    commands mode acc (rest.drop formats.length)
  | "SEARCH_DIR"::"("::dir::")"::rest => commands mode {acc with dirs := acc.dirs ++ [dir]} rest
  | "INPUT"::"("::rest => do
    let (xs,rest) ← names mode false rest
    commands mode {acc with items := acc.items ++ xs} rest
  | "GROUP"::"("::rest => do
    let (xs,rest) ← names mode false rest
    commands mode {acc with items := acc.items ++ [.group xs]} rest
  | word::_ => .error s!"unsupported command {word} in a library script"

def parse (mode : Mode) (text : String) : Result Library := do
  commands mode {} (← tokens text)

end SystemLink.Script
