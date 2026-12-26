import LinkReferenceAssertion
import LinkReferenceLibraryScript

/-! Library-script lexer for the ELF validators. Only a top-level ASSERT introduces
expression syntax. Names in INPUT, GROUP, etc. keep their library spelling. -/
namespace LinkReference.Assertion
open LibraryScript
open Relr.Dynamic

/-- Only the condition goes to the expression parser. A comma cannot occur in a supported
condition. Leave the comma, message and remaining commands to the library reader.
Bound the quadratic precedence scan and exclude in-expression comments. -/
def test (bs : List UInt8) : Option Bool := do
  guard (bs.length ≤ 512)
  let src ← spell bs
  guard (!src.contains '#' && !src.contains "/*")
  condition (← Script.tokens src)

def literal (holds : Bool) : Token := if holds then word "1" else word "0"

/-- The number passed to the ordinary command reader has precisely the truth value
of the entire parsed condition. In particular, a failed evaluation cannot become zero. -/
theorem folded {bs t} (ok : (test bs).map literal = some t) :
    ∃ src ts tree n, spell bs = some src ∧ Script.tokens src = some ts ∧
      Script.expression ts = some tree ∧ tree.render = ts ∧ Value tree n ∧
      nonzero t = some (decide (n ≠ 0)) := by
  obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [test,Script.bind_ok] at h
  obtain ⟨_,_,src,s,_,_,ts,p,c⟩ := h
  obtain ⟨tree,n,a,r,v,bn⟩ := checked c
  refine ⟨src,ts,tree,n,s,p,a,r,v,?_⟩
  simp only [← bn]
  cases b <;> decide

/-- The result seen by the resolver, including the diagnostic and the exact suffix
of commands yet to be read. A false assertion stays a failing command. -/
theorem decoded {bs t m msg} (rest : List Token) (ok : (test bs).map literal = some t)
    (message : spell m = some msg) :
    ∃ src ts tree n, spell bs = some src ∧ Script.tokens src = some ts ∧
      Script.expression ts = some tree ∧ tree.render = ts ∧ Value tree n ∧
      command (word "ASSERT" :: .mark 40 :: t :: .mark 44 :: .quoted m :: .mark 41 :: rest) =
        some (.assert (decide (n ≠ 0)) msg,rest) := by
  obtain ⟨src,ts,tree,n,s,p,a,r,v,b⟩ := folded ok
  refine ⟨src,ts,tree,n,s,p,a,r,v,?_⟩
  have i : (word "ASSERT" == word "INPUT") = false := by decide
  have g : (word "ASSERT" == word "GROUP") = false := by decide
  simp [command,i,g,b,message]

/-- Follow the library lexer up to an assertion. The condition itself can contain
punctuation that is illegal in a filename, even without surrounding whitespace. -/
def scan : Nat → Nat → List UInt8 → Option (List Token)
  | _,_,[] => some []
  | 0,_,_ :: _ => none
  | k+1,d,b :: bs =>
    if space b then scan k d bs
    else if marks b then (scan k (depth d b) bs).map (.mark b :: ·)
    else if b == 35 then if d == 0 then scan k d (bs.dropWhile (· != 10)) else none
    else if b == 47 && bs.head? == some 42 then (comment bs.tail).bind (scan k d)
    else if b == 34 then (quote bs).bind fun (w,r) => (scan k d r).map (.quoted w :: ·)
    else do
      let w := (b :: bs).takeWhile named
      let r := (b :: bs).dropWhile named
      guard (!w.isEmpty && !(r.head? == some 44 && !digit b))
      if d == 0 && Token.plain w == word "ASSERT" then
        if let 40 :: body := r.dropWhile space then
          let (expr,rest) := body.span (· != 44)
          let t ← (test expr).map literal
          return .plain w :: .mark 40 :: t :: (← scan k 1 rest)
      return .plain w :: (← scan k d r)

/-- Preserve every script that already parses, including commented and 19-digit
decimal literals. Try expression syntax only when the ordinary grammar fails. -/
def words (text : String) : Option (List Token) := do
  let bs := text.toUTF8.data.toList
  if let some ts := LibraryScript.tokens text.utf8ByteSize 0 bs then
    if (commands ts.length ts).isSome then return ts
  scan text.utf8ByteSize 0 bs

theorem conservative {text : String} {ts cs}
    (old : LibraryScript.tokens text.utf8ByteSize 0 text.toUTF8.data.toList = some ts)
    (parsed : commands ts.length ts = some cs) : words text = some ts := by
  simp only [words,old,parsed]; rfl

end LinkReference.Assertion
