import LinkReferenceDynamicRegularIndex

/-! Weak references can remain undefined until load time. Weak regular
definitions lose to a strong definition in any input. Ties between weak
definitions are settled by the order of the regular files. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

def mergeVisibility (a b : Nat) := if a == 0 then b else if b == 0 then a else min a b

def strong (s : Objects.Symbol) := s.binding == 1 || s.binding == 10

def selectDefinition (rows : List Objects.Symbol) :=
  (rows.find? strong).or rows.head?

/-- Retain raw ELF spellings through selection. Distinct explicit
versions go to the version reader as separate candidates. -/
def regularDefinitions (defs : List Objects.Symbol) : Except String (List Objects.Symbol) := do
  let index := Index.lookup defs
  index.names.mapM fun name => do
    let rows := index.rows name
    need ((rows.filter strong).length ≤ 1) "multiple default definitions"
    let some s := selectDefinition rows | throw "missing regular definition"
    need (rows.all fun d => d.kind == 0 || s.kind == 0 || d.kind == s.kind)
      "incompatible weak definition"
    return {s with other := rows.foldl (fun a d => mergeVisibility a d.other) 0}

/-- Mandatory and optional declarations may select the same default
version. A mandatory declaration makes the one output row strong. -/
def weakOnly (imports mandatory : List Import) :=
  imports.filter fun i => !mandatory.contains i

end LinkReference.Dynamic.Batch
