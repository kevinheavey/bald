import DynScriptPlan
import LinkObjects

/-! ENTRY and EXTERN act before the first archive search. Keep their
effects separate from placement, which only sees the selected inputs. -/
namespace LinkReference.ScriptRoots
open LinkObjects LinkResolve Relr.Dynamic Relr.Elf

structure Roots where
  entries : List SymbolName := []
  externals : List SymbolName := []

abbrev Reader := String → ResultOf SymbolName

def readName (symbol : Reader) (word : String) : ResultOf SymbolName := do
  need (word != "." && word.toList.all Script.ident && (Script.literal false word).isNone)
    "invalid script root"
  symbol word

def externalNames (symbol : Reader) (ts : Script.Words) : ResultOf (List SymbolName) := do
  need (!ts.isEmpty && ts.head? != some "," && ts.getLast? != some "," &&
    !(ts.zip ts.tail).any (fun (a,b) => a == "," && b == ",")) "invalid EXTERN list"
  (ts.filter (· != ",")).mapM (readName symbol)

/-- Skip nested expressions and complete output bodies, including
selectors and quoted diagnostics. Directives may precede SECTIONS,
appear between outputs, or follow the closing brace. -/
def scan (symbol : Reader) : Nat → Script.Words → ResultOf (Roots × Script.Words)
  | _,[] => pure ({},[])
  | 0,_ => throw "invalid script roots"
  | k+1,"SECTIONS"::"{"::ts => do
    let (roots,rest) ← scan symbol k ts
    return (roots,"SECTIONS"::"{"::rest)
  | k+1,"{"::ts => do
    let some p := Script.splitOn ts "}" | throw "unterminated script block"
    let (roots,rest) ← scan symbol k p.right
    return (roots,"{"::(p.left ++ "}"::rest))
  | k+1,"("::ts => do
    let some p := Script.argument ts | throw "unterminated script argument"
    let (roots,rest) ← scan symbol k p.right
    return (roots,"("::(p.left ++ ")"::rest))
  | k+1,t::ts => do
    if (t == "ENTRY" || t == "EXTERN") && ts.head? == some "(" then
      let some p := Script.argument ts.tail | throw "unterminated script root"
      let next := if p.right.head? == some ";" then p.right.tail else p.right
      let (roots,rest) ← scan symbol k next
      if t == "ENTRY" then
        let [n] := p.left | throw "expected one ENTRY name"
        let entry ← readName symbol n
        return ({roots with entries := entry :: roots.entries},rest)
      let names ← externalNames symbol p.left
      return ({roots with externals := names ++ roots.externals},rest)
    let (roots,rest) ← scan symbol k ts
    return (roots,t::rest)

def parse (symbol : Reader) (src : Option String) : ResultOf (Roots × Option String) := do
  let some s := src | return ({},none)
  if !s.contains "ENTRY" && !s.contains "EXTERN" then return ({},src)
  let some tokens := Script.layoutTokens s | throw "invalid script"
  let (roots,words) ← scan symbol (tokens.length+1) tokens
  return (roots,some (String.intercalate " " words))

def entry (base : LinkOptions) (explicit : Bool) (r : Roots) :=
  if explicit then base.start else
    let chosen := if base.archiveMode == .gnu then r.entries.getLast? else r.entries.head?
    chosen.getD base.start

def applyRoots (base : LinkOptions) (explicit : Bool) (r : Roots) :=
  {base with start := entry base explicit r, forced := base.forced ++ r.externals}

theorem override (base : LinkOptions) (r : Roots) :
    (applyRoots base true r).start = base.start := rfl

/-- Script references demand the same providers as strong undefined
command-line names. The chosen entry still precedes all the roots. -/
theorem requests (base : LinkOptions) (explicit : Bool) (r : Roots) :
    (applyRoots base explicit r).command.required =
      ((entry base explicit r :: base.forced) ++ r.externals).map
        (fun n => Ref.mk (key n.bytes) false) := rfl

/-- Resolving an EXTERN name keeps the chosen section under GC. -/
theorem retained (base : LinkOptions) (explicit : Bool) (r : Roots)
    (i : Input) (start d : Defn) {n : SymbolName} (m : n ∈ r.externals)
    (found : lookup i (key n.bytes) = some d) :
    d.sectionId ∈ (applyRoots base explicit r).roots i start := by
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨n,?_,?_⟩))
  · exact List.mem_append_right _ m
  · simp [found]

end LinkReference.ScriptRoots
