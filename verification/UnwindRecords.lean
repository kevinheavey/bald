import SystemLinkMeaning

/-! The unwind records of a program that describe its code. -/
namespace SystemLink.Stages
open Std Relr Meaning

/-- A record that describes kept code, with its header. `atom` is the number of the section that has both. -/
structure Described where
  atom : Nat
  record : Frames.Record
  header : Frames.Record
  /-- The section with the code, and the offset there. -/
  code : Section
  offset : Int
  size : Nat
  /-- How the record stores the address of the code. -/
  encoding : Nat

/-- No two records are for the same code. -/
def separate (ds : List Described) : Bool :=
  let before := fun (a b : Described) => a.code.1 < b.code.1 || a.code.1 == b.code.1 && (a.code.2 < b.code.2 || a.code.2 == b.code.2 && a.offset ≤ b.offset)
  let ds := ds.mergeSort before
  (ds.zip (ds.drop 1)).all fun (a,b) => a.code != b.code || a.offset+a.size ≤ b.offset

/-- The records for kept code in section `i`. `headers` has the headers before them, by their offset. -/
def describedIn (p : Selection) (kept : Section → Bool) (i : Nat) : HashMap Nat Frames.Record → List Frames.Record → Result (List Described)
  | _, [] => return []
  | headers, r :: rest => do
    let a := p.atoms[i]!
    let some start := r.cie | describedIn p kept i (headers.insert r.start r) rest
    let others ← describedIn p kept i headers rest
    let some header := headers[start]? | .error "a record without its header"
    let subject ← r.subject
    let .inside f n off := p.link.place (p.link.key a.file subject.symbol) | return others
    if !kept (f,n) then return others
    let encoding ← Frames.encoding a.data.data start
    let size ← Frames.extent a.data.data encoding (r.start+8)
    require (Case.whole p.link.source.files[f]!.sections[n]!) "a record for code in a merged section"
    return if size == 0 then others else ⟨i,r,header,(f,n),off+subject.addend,size,encoding⟩ :: others

/-- The records for kept code, in the order of the link. An error means that the unwind data can't be read, or that a linker could merge the code. -/
def described (p : Selection) (kept : Section → Bool) : Result (List Described) := do
  let all ← (List.range p.atoms.size).mapM fun i => do
    let a := p.atoms[i]!
    if !Frames.named a.data then return []
    describedIn p kept i {} (← Frames.records a.data).toList
  return all.flatten

end SystemLink.Stages
