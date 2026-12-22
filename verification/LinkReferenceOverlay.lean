import LinkReferenceScriptProvide

/-! Expand an OVERLAY into ordinary script commands. The first output
chooses the run address. Each following member reuses it, and either
continues the named load bank or starts at the end of the preceding
member's load range. Preserve the group separately for the ROM checks. -/
namespace LinkReference.Overlay
open LinkObjects Relr.Dynamic Relr.Elf
open Relr.Dynamic.Script (Words)

structure Spec where
  names : List String
  noCross : Bool

def followers (xs : List Spec) := xs.flatMap (·.names.tail)

structure Member where
  name : String
  body : Words
  fill : Words

private def inputs : Nat → Words → Option (List Member × Words)
  | _,"}"::ts => some ([],ts)
  | k+1,";"::ts => inputs k ts
  | k+1,name::"{"::ts => do
    let name := Script.unquote name
    guard (name.toList.all (fun c => Script.ident c || c == '-') && name != "." && !name.isEmpty)
    let p ← Script.splitOn ts "}"
    let (_,rest) ← Script.Fill.trailer p.right
    let (ms,tail) ← inputs k rest
    return (⟨name,p.left,p.right.take (p.right.length-rest.length)⟩::ms,tail)
  | _,_ => none

def suffix (name : String) :=
  String.ofList (name.toList.filter fun c => c.isAlphanum || c == '_')

private def token (name : String) :=
  if name.contains '-' then "\"" ++ name ++ "\"" else name

private def query (fn name : String) := [fn,"(",token name,")"]

private def endLoad (name : String) :=
  query "LOADADDR" name ++ ["+"] ++ query "SIZEOF" name

/-- GNU supplies each load boundary only on demand. Reuse the ordinary
PROVIDE selection, so an existing definition still takes precedence. -/
private def markers (name : String) :=
  let s := suffix name
  let provide := fun n e => ["PROVIDE","(",n,"="] ++ e ++ [")",";"]
  provide ("__load_start_" ++ s) (query "LOADADDR" name) ++
    provide ("__load_stop_" ++ s) (endLoad name)

private def group (ts : Words) : Option (Spec × Words × Words) := do
  let h ← Script.splitOn ts "{"
  let noCross := h.left.contains "NOCROSSREFS"
  if noCross then guard ((h.left.zip h.left.tail).contains (":","NOCROSSREFS"))
  let front := h.left.erase "NOCROSSREFS"
  let (addr,load,none,_) ← Script.outputPrefix front | none
  -- Keep the validated SUBALIGN expression on every member. Only
  -- the first member uses the explicit address and AT expression.
  let sub ← match front.drop (addr.length+1) with
    | "AT"::"("::rest => (Script.argument rest).map (·.right)
    | rest => some rest
  let (ms,ts) ← inputs h.right.length h.right
  let head::_::_ := ms | none
  let (bank,ts) := Region.suffixBank ts
  let (store,ts) := Script.loadSuffix ts
  guard (!(store.isSome && load.isSome))
  let (_,tail) ← Script.Fill.trailer ts
  let fill := ts.take (ts.length-tail.length)
  let tail := if tail.head? == some "," then tail.tail else tail
  let region := (bank.map fun n => [">",n]).getD []
  let rom := (store.map fun n => ["AT",">",n]).getD []
  let one := fun (previous : Option Member) (m : Member) =>
    let part := match previous with
      | none => front
      | some p => query "ADDR" head.name ++ [":"] ++
        (if store.isSome then [] else ["AT","("] ++ endLoad p.name ++ [")"]) ++ sub
    [token m.name] ++ part ++ ["{"] ++ m.body ++ ["}"] ++ region ++ rom ++
      (if m.fill.isEmpty then fill else m.fill)
  let names := ms.map Member.name
  let cmds := ms.indexed.flatMap fun (i,m) => one (if i == 0 then none else ms[i-1]?) m
  let peak := names.tail.foldl (fun maxSize name =>
    ["MAX","("] ++ maxSize ++ [","] ++ query "SIZEOF" name ++ [")"]) (query "SIZEOF" head.name)
  let advance := [".","="] ++ query "ADDR" head.name ++ ["+"] ++ peak ++ [";"]
  return (⟨names,noCross⟩,cmds ++ advance ++ names.flatMap markers,tail)

private def expand : Nat → Words → Option (List Spec × Words)
  | _,[] => some ([],[])
  | k+1,"OVERLAY"::ts => do
    let (spec,generated,tail) ← group ts
    let (specs,rest) ← expand k tail
    return (spec::specs,generated ++ rest)
  | k+1,t::ts => do
    let (specs,rest) ← expand k ts
    return (specs,t::rest)
  | _,_ => none

def extract (script : Option String) : ResultOf (Option String × List Spec) := do
  let some src := script | return (none,[])
  if !src.contains "OVERLAY" then return (script,[])
  let some ts := Script.layoutTokens src | throw "invalid overlay script"
  if !ts.contains "OVERLAY" then return (script,[])
  let some (xs,expanded) := expand ts.length ts | throw "invalid OVERLAY"
  let names := (xs.flatMap Spec.names).map suffix
  need (!names.contains "" && names.eraseDups.length == names.length) "ambiguous overlay member names"
  return (some (String.intercalate " " expanded),xs)

end LinkReference.Overlay
