import LinkReferenceDynamicImports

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
  left : Name
  right : Option Name
  deriving DecidableEq

namespace VersionRule

def exact (r : VersionRule) := r.right.isNone && !r.left.contains 63

def star (r : VersionRule) := r.left.isEmpty && r.right == some []

def fits (pat text : Name) :=
  pat.length == text.length && (pat.zip text).all (fun (a,b) => a == 63 || a == b)

def matchesName (r : VersionRule) (name : Name) :=
  match r.right with
  | none => fits r.left name
  | some tail => r.left.length+tail.length ≤ name.length &&
      fits r.left (name.take r.left.length) && fits tail (name.drop (name.length-tail.length))

end VersionRule

structure VersionScript where
  active : Bool := false
  lld : Bool := false
  nodes : List VersionNode := []
  rules : List VersionRule := []

namespace VersionScript

private def tokenize (text : String) : Except String (List String) := do
  let mut result := []
  let mut token := ""
  let mut line := false
  let mut block := false
  let mut slash := false
  let mut star := false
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
    else if c.isWhitespace || "{}:;#/".toList.contains c then
      if !token.isEmpty then
        result := token :: result
        token := ""
      if c == '#' then line := true
      else if c == '/' then slash := true
      else if !c.isWhitespace then result := String.singleton c :: result
    else
      need (c.isAlphanum || "_.$-*?".toList.contains c) "unsupported version script character"
      token := token.push c
  need (!block && !slash) "unterminated version script comment"
  if !token.isEmpty then result := token :: result
  return result.reverse

private def identifier (s : String) :=
  !s.isEmpty && s.toList.all fun c => c.isAlphanum || "_.$-".toList.contains c

private def pattern (v : Name) (hidden : Bool) (s : String) : Except String VersionRule := do
  need (!s.isEmpty && s.toList.all fun c => c.isAlphanum || "_.$-*?".toList.contains c)
    "invalid version pattern"
  match s.splitOn "*" with
  | [l] => return ⟨v,hidden,ascii l,none⟩
  | [l,r] => return ⟨v,hidden,ascii l,some (ascii r)⟩
  | _ => throw "expected at most one * in a version pattern"

private def body (v : Name) (hidden : Bool) : List String → Except String (List VersionRule)
  | [] => pure []
  | "global" :: ":" :: rest => body v false rest
  | "local" :: ":" :: rest => body v true rest
  | pat :: ";" :: rest => do return (← pattern v hidden pat) :: (← body v hidden rest)
  | [pat] => do return [← pattern v hidden pat]
  | _ => throw "expected a semicolon after version pattern"

def parse (text : String) (lld : Bool := false) : Except String VersionScript := do
  let mut tokens ← tokenize text
  let count := tokens.count "}"
  need (count > 0 && count < 0x7fff) "invalid version script node count"
  let mut nodes := []
  let mut rules := []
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
    let entries ← body v false items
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
  need tokens.isEmpty "unexpected tokens after version script"
  return ⟨true,lld,nodes.reverse,rules.reverse.flatten⟩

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
  let rs := s.rules.filter (·.matchesName base)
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
