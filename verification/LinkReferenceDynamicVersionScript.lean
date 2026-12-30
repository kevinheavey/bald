import LinkReferenceDynamicVersionPattern

/-! GNU ELF version maps. Keep pattern matching separate from ELF
spelling. The same assignment is used during dependency selection,
regular resolution and dynamic symbol publication. -/
namespace LinkReference.Dynamic
open Relr.Elf
open Relr.Dynamic (Version)

structure VersionNode where
  name : Name
  parents : List Name
  weak : Bool
  deriving DecidableEq

structure VersionRule where
  version : Name
  hidden : Bool
  pattern : VersionPattern
  deriving DecidableEq

namespace VersionRule

def exact (r : VersionRule) := match r.pattern with
  | .literal _ | .cppLiteral _ => true
  | .glob _ | .cppGlob _ => false

def star (r : VersionRule) := r.pattern == .glob [.star] || r.pattern == .cppGlob [.star]

theorem star_eq {r : VersionRule} (native : r.pattern.cpp = false) : r.star = (r.pattern == .glob [.star]) := by
  unfold star
  cases eq : r.pattern <;> simp_all [VersionPattern.cpp]

def matchesName (r : VersionRule) (name : Name) := r.pattern.test name

end VersionRule

structure VersionScript where
  active : Bool := false
  lld : Bool := false
  nodes : List VersionNode := []
  rules : List VersionRule := []

namespace VersionScript

def tokenize (text : String) : Except String (List String) := do
  let mut result := []
  let mut token := ""
  let mut line := false
  let mut block := false
  let mut slash := false
  let mut star := false
  let mut quoted := false
  let mut escaped := false
  for c in text.toList do
    if line then
      line := c != '\n'
    else if block then
      block := !(star && c == '/')
      star := c == '*'
    else if slash then
      need (c == '*') "expected a version script comment"
      slash := false
      block := true
      star := false
    else if escaped then
      token := token.push c
      escaped := false
    else if c == '\\' then
      token := token.push c
      escaped := true
    else if c == '"' then
      need (quoted || token.isEmpty) "unexpected quote in version pattern"
      token := token.push c
      quoted := !quoted
      if !quoted then
        result := token :: result
        token := ""
    else if quoted then
      token := token.push c
    else if c.isWhitespace || "{}:;#/".toList.contains c then
      if !token.isEmpty then
        result := token :: result
        token := ""
      if c == '#' then line := true
      else if c == '/' then slash := true
      else if !c.isWhitespace then result := String.singleton c :: result
    else
      need (c.isAlphanum || "_.$-*?[]!^".toList.contains c) "unsupported version script character"
      token := token.push c
  need (!quoted && !escaped) "unterminated quoted version pattern or escape"
  need (!block && !slash) "unterminated version script comment"
  if !token.isEmpty then result := token :: result
  return result.reverse

def identifier (s : String) :=
  !s.isEmpty && s.toList.all fun c => c.isAlphanum || "_.$-".toList.contains c

/-- LLD reads quotes as names without wildcards only within `extern`. A second quote in front marks them there. -/
def quotes (inside : Bool) : List String → List String
  | [] => []
  | "extern" :: lang :: "{" :: rest => "extern" :: lang :: "{" :: quotes true rest
  | "}" :: rest => "}" :: quotes false rest
  | w :: rest => (if inside && w.startsWith "\"" then "\"" ++ w else w) :: quotes inside rest

def pattern (lld : Bool) (v : Name) (hidden : Bool) (s : String) : Except String VersionRule := do
  if lld && s.startsWith "\"\"" then return ⟨v,hidden,.literal (ascii ((s.drop 2).dropEnd 1).toString)⟩
  need (!["{","}",":",";"].contains s) "invalid version pattern"
  let quoted := s.startsWith "\""
  let text := if quoted then ((s.drop 1).dropEnd 1).toString else s
  return ⟨v,hidden,← VersionPattern.parse lld quoted (ascii text)⟩

/-- An explicit C linkage block uses the same raw symbol spellings.
Remove its own delimiters before counting version nodes. -/
def linkage : List String → Except String (List String)
  | [] => pure []
  | "extern" :: lang :: "{" :: rest => do
    need (lang == "\"C\"") "unsupported version script language"
    let items := rest.takeWhile (· != "}")
    need (!items.contains "{" && !items.contains ":") "invalid version script linkage block"
    need (items.length < rest.length) "unterminated version script linkage block"
    let tail := rest.drop (items.length+1)
    let after := if tail.head? == some ";" then tail.tail else tail
    let sep := if items.isEmpty || items.getLast? == some ";" then [] else [";"]
    return items ++ sep ++ (← linkage after)
  | x :: xs => do return x :: (← linkage xs)
termination_by xs => xs.length
decreasing_by all_goals simp_all <;> (split <;> simp [List.length_drop] <;> omega)

def body (lld : Bool) (v : Name) (hidden : Bool) : List String → Except String (List VersionRule)
  | [] => pure []
  | "global" :: ":" :: rest => body lld v false rest
  | "local" :: ":" :: rest => body lld v true rest
  | pat :: ";" :: rest => do return (← pattern lld v hidden pat) :: (← body lld v hidden rest)
  | [pat] => do return [← pattern lld v hidden pat]
  | _ => throw "expected a semicolon after version pattern"

/-- The patterns of a node as they are written, one for each rule of `body`. -/
def written : List String → List String
  | "global" :: ":" :: rest | "local" :: ":" :: rest => written rest
  | pat :: ";" :: rest => pat :: written rest
  | [pat] => [pat]
  | _ => []

/-- What makes two patterns the same for GNU ld: the name they stand for, or the text of a wildcard. -/
def spelling (r : VersionRule) (text : String) : VersionPattern × String := (r.pattern,if r.exact then "" else text)

/-- GNU ld refuses a pattern that is global in one node and local in another. -/
def apart (nodes : List (List VersionRule × List String)) : Bool :=
  let all := nodes.mapIdx fun i (rules,texts) => (rules.zip texts).map fun (r,t) => (i,r.hidden,spelling r t)
  let (privateNames,publicNames) := all.flatten.partition (·.2.1)
  privateNames.all fun (i,_,p) => publicNames.all fun (j,_,q) => i == j || p != q

/-- GNU ld takes a list of names, or `global:` and `local:` with a list each, at most once and in this order. -/
def ordered (items : List String) : Bool :=
  let scopes := (items.zip items.tail).filterMap fun (s,t) => if t == ":" then some s else none
  scopes.isEmpty || items[1]? == some ":" && [["global"],["local"],["global","local"]].contains scopes

def ofTokens (words : List String) (lld : Bool) : Except String VersionScript := do
  let mut tokens ← linkage (if lld then quotes false words else words)
  let count := tokens.count "}"
  need (count > 0 && count < 0x7fff) "invalid version script node count"
  let mut nodes := []
  let mut rules := []
  let mut spelled := []
  for _ in [:count] do
    let (v,rest) ← match tokens with
      | "{" :: rest => do
        need (count == 1) "mixed anonymous and named version nodes"
        pure ([],rest)
      | name :: "{" :: rest => do
        need (identifier name && versionNameOk (ascii name)) "invalid version node name"
        pure (ascii name,rest)
      | _ => throw "expected a version script node"
    let items := rest.takeWhile (· != "}")
    let "}" :: tail := rest.drop items.length | throw "unterminated version node"
    let deps := tail.takeWhile (· != ";")
    let ";" :: after := tail.drop deps.length | throw "expected semicolon after version node"
    tokens := after
    need (lld || ordered items) "a version node has names, or global: and then local:"
    let entries ← body lld v false items
    if v.isEmpty then
      need deps.isEmpty "anonymous version node with parents"
    else
      let seen := nodes.map VersionNode.name
      need (!seen.contains v) "duplicate version node"
      need (!lld || deps.length ≤ 1) "LLD accepts at most one version parent"
      let parents := deps.map ascii
      need (parents.all seen.contains && decide parents.Nodup) "unknown or duplicate version parent"
      -- BFD prepends each parent. LLD accepts the dependency but
      -- emits just one Verdaux, containing the node's own name.
      nodes := ⟨v,if lld then [] else parents.reverse,!lld && entries.isEmpty⟩ :: nodes
    -- Prefer globals on a tie in the same node.
    let (privateNames,publicNames) := entries.partition VersionRule.hidden
    rules := (publicNames ++ privateNames) :: rules
    spelled := (entries,written items) :: spelled
  need tokens.isEmpty "unexpected tokens after version script"
  need (lld || apart spelled) "a pattern is global in one version node and local in another"
  return ⟨true,lld,nodes.reverse,rules.reverse.flatten⟩

def parse (text : String) (lld : Bool := false) : Except String VersionScript := do ofTokens (← tokenize text) lld

/-- The patterns in the blocks for C++, and the script with names of their own for them. Two colons belong to the name around them. -/
private def foreign : List String → Except String (List String × List (VersionPattern × VersionPattern))
  | [] => pure ([],[])
  | "extern" :: "\"C++\"" :: "{" :: rest => do
    let items := rest.takeWhile (· != "}")
    need (items.length < rest.length) "unterminated version script linkage block"
    let (tail,known) ← foreign (rest.drop items.length)
    let (names,known) ← (words "" items).foldrM (init := ([],known)) fun word (names,known) => do
      if word == ";" then return (word::names,known)
      let quoted := word.startsWith "\""
      let p ← VersionPattern.parse false quoted (ascii (if quoted then ((word.drop 1).dropEnd 1).toString else word))
      -- No name in a file has this first byte. What GNU ld takes for the same pattern has the same name.
      let own := match p with
        | .literal n | .cppLiteral n => s!"\u0001{n}"
        | .glob _ | .cppGlob _ => s!"\u0001{word}"
      return (s!"\"{own}\"" :: names,(.literal (ascii own),p.foreign) :: known)
    return ("extern" :: "\"C\"" :: "{" :: names ++ tail,known)
  | x :: xs => do
    let (tail,known) ← foreign xs
    return (x::tail,known)
termination_by xs => xs.length
decreasing_by all_goals simp_all [List.length_drop] <;> omega
where words (word : String) : List String → List String
  | ":" :: ":" :: rest => words (word ++ "::") rest
  | ";" :: rest => (if word.isEmpty then [";"] else [word,";"]) ++ words "" rest
  | x :: rest => words (word ++ x) rest
  | [] => if word.isEmpty then [] else [word]

/-- Read a script that can have patterns for C++ names. -/
def read (text : String) (lld : Bool) : Except String VersionScript := do
  let words ← tokenize text
  if !words.contains "\"C++\"" then return ← ofTokens words lld
  need (!lld) "extern \"C++\" in LLD's mode, which spells C++ names in its own way"
  let (words,known) ← foreign words
  let s ← ofTokens words lld
  return {s with rules := s.rules.map fun r => {r with pattern := (known.lookup r.pattern).getD r.pattern}}

theorem read_eq {text : String} {words : List String} {lld : Bool} (tokens : tokenize text = .ok words) (plain : words.contains "\"C++\"" = false) :
    read text lld = parse text lld := by
  simp only [read,parse,tokens,bind,Except.bind,plain]
  rfl

/-- Whether it has patterns for C++ names. -/
def cpp (s : VersionScript) : Bool := s.rules.any (·.pattern.cpp)

/-- The rules for a name. -/
def about (s : VersionScript) (name : Name) : List VersionRule :=
  let spelled := if s.cpp then VersionPattern.spelled name else name
  s.rules.filter fun r => r.pattern.testWith name spelled

theorem about_eq (s : VersionScript) (name : Name) : s.about name = s.rules.filter (·.matchesName name) := by
  refine List.filter_congr fun r mem => ?_
  unfold VersionRule.matchesName VersionPattern.test
  by_cases foreign : r.pattern.cpp = true
  · rw [show s.cpp = true from List.any_eq_true.mpr ⟨r,mem,foreign⟩]
    simp [foreign]
  · cases eq : r.pattern <;> simp_all [VersionPattern.testWith,VersionPattern.cpp]

/-- The first literal match wins. Within each wildcard class BFD
prefers the last matching global. LLD prefers the last matching node.
A bare star is a fallback after all more specific wildcards. -/
def choose (rules : List VersionRule) (lld : Bool) : Option VersionRule :=
  let globs := fun star =>
    let rs := rules.filter fun r => r.star == star
    let last := rs.getLast?
    if lld then last.bind fun r =>
      rs.find? (·.version == r.version)
    else (rs.filter (!·.hidden)).getLast?.or last
  (rules.find? VersionRule.exact).or ((globs false).or (globs true))

def select (s : VersionScript) (base : Name) (v : Option Version) : Option VersionRule :=
  let rs := s.about base
  match v with
  | none => choose rs s.lld
  | some x =>
    if s.lld && !x.hidden then rs.find? fun r => r.hidden && r.exact
    else
      let own := rs.filter (·.version == x.name)
      if s.lld then choose own true else
        (own.find? VersionRule.exact).or own.head?

def assign (s : VersionScript) (base : Name) (v : Option Version) (fallback : Option Name) :=
  let r := s.select base v
  let tag := ((r.map VersionRule.version).filter (!·.isEmpty)).or fallback
  (r.any VersionRule.hidden,v.or (tag.map fun n => Version.mk n false none))

end VersionScript

end LinkReference.Dynamic
