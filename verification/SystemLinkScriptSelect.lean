import SystemLinkInput
import SystemLinkScriptRead

/-! Which statement of a script takes each input section. A section goes
to the first description that matches its file and name. -/
namespace SystemLink.Scripted
open Std Relr.Dynamic
open Relr.Dynamic.Script (Pattern Selector Origins)

/-- An archive member is known by the archive and its own name. -/
def origin (path : String) : Script.Origin :=
  match path.splitOn "(" with
  | [archive,member] => if member.endsWith ")" then ⟨archive,some (member.dropEnd 1).toString⟩ else ⟨path,none⟩
  | _ => ⟨path,none⟩

/-- The position of an input description: statement, then item. -/
abbrev Slot := Nat × Nat

structure Table where
  source : Source
  /-- Input files, and last the linker as the owner of its sections. -/
  files : Origins
  /-- The descriptions that list each section name. -/
  rows : HashMap String (List (Slot × Selector)) := {}

private def described (s : Source) : List (Slot × Selector) :=
  s.statements.zipIdx.flatMap fun
    | (.output o,i) => o.items.zipIdx.filterMap fun
      | (.select sel,j) => some ((i,j),sel)
      | _ => none
    | _ => []

def Table.make (s : Source) (files : List String) (names : List String) : Table := Id.run do
  let all := described s
  let mut rows := {}
  for name in names do
    if !rows.contains name then
      rows := rows.insert name (all.filter fun (_,sel) => sel.patterns.any (Pattern.test name))
  return ⟨s,(files.map fun p => some (origin p)).toArray.push (some ⟨"",none⟩),rows⟩

def Table.linker (t : Table) : Nat := t.files.size-1

/-- Every description of this section, in script order. -/
def Table.slots (t : Table) (file : Nat) (name : String) : List Slot :=
  (t.rows.getD name []).filterMap fun (slot,sel) =>
    match sel.scope with
    | some (.files f _) => if f.test t.files file name sel.patterns then some slot else none
    | _ => some slot

def Table.output (t : Table) (slot : Slot) : Output :=
  match t.source.statements[slot.1]? with
  | some (.output o) => o
  | _ => default

/-- The output section by name. An unmatched section keeps its own name. -/
def Table.destination (t : Table) (file : Nat) (name : String) : String :=
  match t.slots file name with
  | s::_ => (t.output s).name
  | [] => if name == "COMMON" then ".bss" else name

def Table.discards (t : Table) (file : Nat) (name : String) : Bool :=
  (t.slots file name).head?.any fun s => (t.output s).discards

/-- KEEP makes a section a root of section collection. -/
def Table.keeps (t : Table) (file : Nat) (name : String) : Bool :=
  (t.slots file name).head?.any fun s =>
    match (t.output s).items[s.2]? with
    | some (.select sel) => sel.keep
    | _ => false

end SystemLink.Scripted
