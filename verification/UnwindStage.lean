import ContentsStage

/-! What the stage that writes unwind records owes: the contents of `.eh_frame` and of its search table, for every kind of x86-64 output.
`Described` lists the records of the inputs that matter once it is known which sections stay. `Listed` says where each one is and that both ways to
find it work. It is computed, and [the test](unwind_stage.py) runs it on files of Bald.

The Lean linker refuses absolute addresses of the program in the records of an output that moves, as LLD does. So the claim is not about those that Bald and GNU ld rewrite. -/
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

/-- The records for kept code, in the order of the link. An error means that the unwind data can't be read. -/
def described (p : Selection) (kept : Section → Bool) : Result (List Described) := do
  let all ← (List.range p.atoms.size).mapM fun i => do
    let a := p.atoms[i]!
    if !Frames.named a.data then return []
    let records := (← Frames.records a.data).toList
    let rows ← records.mapM fun r => do
      let some start := r.cie | return none
      let some header := records.find? (·.start == start) | .error "a record without its header"
      let subject ← r.subject
      let .inside f n off := p.link.place (p.link.key a.file subject.symbol) | return none
      if !kept (f,n) then return none
      let encoding ← Frames.encoding a.data.data start
      let size ← Frames.extent a.data.data encoding (r.start+8)
      return if size == 0 then none else some ⟨i,r,header,(f,n),off+subject.addend,size,encoding⟩
    return rows.filterMap id
  return all.flatten

/-- The address of each record in the order of `described`. -/
abbrev Listing := List Nat

namespace Listing
variable (c : Case)

def codeOf (d : Described) : Option Nat := (c.places.base[d.code]?).map fun base => ((base : Int)+d.offset).toNat

/-- The record at `a` says the same as that of the inputs, and so does the header that it leads to. -/
def written (d : Described) (a : Nat) : Bool := (do
  let data := (c.data d.atom).data
  let first ← (Frames.instructions data d.header.start d.encoding d.record.start).toOption
  guard (c.recorded d.atom d.record first a)
  guard (c.recorded d.atom d.header (Case.headerRules data d.header.start) (a+4-(← c.number (a+4) 4)))
  let q ← c.near (a+8) 8
  guard ((Frames.address c.bytes d.encoding q (a+8)).toOption == codeOf c d)).isSome

/-- The rows of a table find these records. Other rows can only be for code of the linker, such as the PLT. -/
def found (rows : Array Unwind.Row) (ds : List (Described × Nat)) : Bool :=
  Unwind.sorted rows && ds.all fun (d,a) => (codeOf c d).any fun code =>
    rows.size != 0 && Unwind.lookup rows code == (code,a) && Compare.alone rows code d.size

/-- `--eh-frame-hdr` asks for the search table. -/
def indexed (ds : List (Described × Nat)) : Bool := !c.options.frameHeader || match c.view.unwind c.bytes with
  | some (_,rows) => found c rows ds
  | none => ds.isEmpty

/-- The startup file of a static program registers all records from its own place on. Those of files before it do not count. -/
def registered (ds : List (Described × Nat)) : Bool := !c.options.static || c.present.all fun (i,start) => !Frames.named (c.data i) ||
  (c.listing start).any fun rows => found c rows (ds.filter fun (d,_) => c.program.atoms[i]!.file ≤ c.program.atoms[d.atom]!.file)

def conditions (l : Listing) (ds : List Described) : List (String × Bool) := [
  ("places",l.length == ds.length),("records",(ds.zip l).all fun (d,a) => written c d a),
  ("search table",indexed c (ds.zip l)),("registered records",registered c (ds.zip l))]

def Lists (l : Listing) (ds : List Described) : Prop := ∀ x ∈ l.conditions c ds, x.2 = true

end Listing

/-- What stream 127 proves. `measure` gives the sizes of `.eh_frame` and of the search table before anything has an address, and `write` fills
its `zone`, which has these sizes. `Before` and `Rest` are as in `ContentsClaim`: what the layout and the slots supply, and what the
other writers do. A personality routine that is reached through a word of the GOT needs that word from the slots. -/
structure UnwindClaim (measure : Selection → (Section → Bool) → Option (Nat × Nat)) (zone : Selection → Places → Nat → Prop)
    (Before : Selection → (Section → Bool) → Nat × Nat → Places → Spots → Prop) (Rest : Selection → Places → ByteArray → Prop)
    (write : Selection → (Section → Bool) → Places → Spots → ByteArray → Option ByteArray) (listing : Selection → (Section → Bool) → Places → Listing) : Prop where
  measured : ∀ p kept ds, described p kept = .ok ds → (measure p kept).isSome ∨ LinkReference.Equivalence.Excused p
  touches : ∀ p kept sizes w s old new, measure p kept = some sizes → Before p kept sizes w s → write p kept w s old = some new →
    Same (fun i => ¬zone p w i) old new
  lists : ∀ p kept sizes w s old new (f : File) ds, measure p kept = some sizes → Before p kept sizes w s → write p kept w s old = some new →
    Same (zone p w) new f.bytes → Rest p w f.bytes → File.open f.bytes w.startup = .ok f → described p kept = .ok ds →
      (listing p kept w).Lists ⟨p,w,f⟩ ds
  delivers : ∀ p kept sizes w s old new (f : File), measure p kept = some sizes → Before p kept sizes w s → write p kept w s old = some new →
    Same (zone p w) new f.bytes → Rest p w f.bytes → File.open f.bytes w.startup = .ok f →
      LinkReference.Equivalence.Delivers .unwinding ⟨p,w,f⟩
  complete : ∀ p kept sizes w s old, measure p kept = some sizes → Before p kept sizes w s →
    (write p kept w s old).isSome ∨ LinkReference.Equivalence.Excused p

end SystemLink.Stages
