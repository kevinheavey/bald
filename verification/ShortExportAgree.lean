import ShortDynamic
import SystemLinkMeaning

/-! Whether both descriptions export the same definitions: a test for one link. It is about the inputs, the command and where the checker found things. Of a row of the file, it only asks that it exists. -/
namespace Short
open SystemLink (Key Place)
open SystemLink.Meaning
open CoreLink (letters)

/-- COMMON storage has a file of its own, after those of the inputs. Each section there belongs to the symbol with its number. -/
def storageOf (l : SystemLink.Linkage) (n : Nat) : Nat × Nat → Option Name := fun q =>
  if q.1 = n ∧ q.2 ≠ 0 ∧ q.2 < l.source.files[q.1]!.symbols.size then some (letters l.source.files[q.1]!.symbols[q.2]!.name) else none

namespace Loaded

/-- The definition that a key stands for: its name without a version, binding, kind and size. The linker's own names have none. -/
def defined (c : Case) (k : Key) : String × Nat × Nat × Nat := match c.link.definition k with
  | some (_,y) => ((SystemLink.splitVersion y.name).1,y.binding,y.kind,y.size)
  | none => (c.label k,1,0,0)

/-- The version under which a definition is exported, and whether only references that name it find it. -/
def exportTag (c : Case) (k : Key) : Option (String × Bool) :=
  (SystemLink.ownVersion c.plan k).filter fun (t : String × Bool) => !(t.1.isEmpty && c.view.tags.lookup 0x6ffffff0 == none)

/-- The version of an exported name, as the short description has it: a hash and a name, or none. -/
def shortTag (t : Option (String × Bool)) : Option Version × Bool := match t with
  | none => (none,false)
  | some (v,hidden) => (if letters v = [] then none else some (sysvHash (letters v),letters v),hidden)

end Loaded

namespace Agree

/-- Each section is on the right side of a limit of the image: before it or behind it. `Case.edges` asks for the same. -/
def limited (c : Case) (before after : SystemLink.Contribution → Bool) (a : Nat) : Bool := c.present.all fun (i,base) =>
  let d := c.data i
  d.size == 0 || !Case.whole d || (!before d || base+d.size ≤ a) && (!after d || a ≤ base)

/-- What stands before `_edata`, and what behind it. -/
def filled (d : SystemLink.Contribution) : Bool := d.writes && !d.zero && !d.tls && d.flags &&& 0x10000000 == 0
def cleared (d : SystemLink.Contribution) : Bool := d.writes && d.zero && !d.tls && SystemLink.outputName d.name == ".bss"

/-- The address is right for this limit of the image, as `Case.edges` has it. The detailed description only looks at limits to which something in the link refers,
although the file can show others all of them. -/
def edge (c : Case) (name : String) (a : Nat) : Bool :=
  if ["_etext","etext","__etext"].contains name then limited c (·.code) (fun _ => false) a
  else if ["_edata","edata","__bss_start"].contains name then limited c filled cleared a
  else ["_end","end"].contains name && limited c (fun d => !(d.zero && d.tls)) (fun _ => false) a

/-- What the test looks up. It can come from tables instead of the definitions. -/
structure Exporting where
  objects : Inputs
  wins : Nat → Nat → Bool
  offers : Name → Option (Option Version × Bool)
  wanted : Name → Bool
  required : Name → Bool
  visibility : Name → Nat
  /-- A library mentions the definition of the name. -/
  mentioned : Name → Bool
  supplied : Name → Option (Object × NameRow)
  /-- A program can leave out sections (`--gc-sections`), also those with names that only `-E` or a list asks for. -/
  collects : Bool
  /-- The Lean linker exports it. -/
  listed : Key → Bool
  /-- The definitions that win, by the first part of their names. -/
  winners : Name → List (Nat × Nat)
  defined : Name → Bool
  behind : Bool
  /-- The key for which the checker found this row. -/
  key : Nat → Option Key
  /-- The copies that the file asks for. -/
  copies : List Fixup
  rows : Object → List NameRow

/-- `Wins` as a test. -/
def wins (x : Inputs) (o i : Nat) : Bool :=
  let s := x[o]!.symbols[i]!
  o < x.size && i < x[o]!.symbols.size && strength x o s != 0 && (List.range x.size).all fun p => (List.range x[p]!.symbols.size).all fun j =>
    let t := x[p]!.symbols[j]!
    t.name != s.name || strength x p t ≤ strength x o s && (strength x p t != strength x o s || o < p || o == p && i ≤ j)

def exporting (x : Inputs) (r : Request) (c : Case) : Exporting where
  objects := objects x
  wins := wins (objects x)
  offers := offers x r
  wanted := wantedOutside x r
  required := requiredOutside x r
  visibility := visibility x
  mentioned := fun n => (ownDefinition x n).any fun d => mentioned x d.2
  supplied := supplied x
  collects := r.collect && !r.shared
  listed := fun k => (SystemLink.exported c.options c.link).contains k
  winners := fun n => (List.range (objects x).size).flatMap fun o => ((List.range (objects x)[o]!.symbols.size).filter fun i =>
    wins (objects x) o i && (splitName (objects x)[o]!.symbols[i]!.name).1 == n).map (o,·)
  defined := fun n => (ownDefinition x n).isSome
  behind := behind x
  key := fun j => (SystemLink.exportable c.options c.link).find? fun k => c.places.row[k]? == some j
  copies := (entries c.bytes).filter (·.kind == 5)
  rows := Object.rows

/-- `Meets` for a definition. -/
def meets (common : Nat × Nat → Option Name) : Place → Target → Bool
  | .inside g n off, .inside g' n' off' => g == g' && n == n' && off == off' && common (g,n) == none
  | .inside g n off, .common name => off == 0 && common (g,n) == some name
  | .absolute v, .number w => v == w
  | _, _ => false

variable (t : Exporting) (c : Case) (common : Nat × Nat → Option Name)

/-- An indirect function is whole code with an address. If the file gives it a second one, others get that. -/
def resolver (k : Key) : Bool := match c.place k with
  | .inside g n off => (c.home (g,n) off).isSome && !(c.link.source.files[g]!.sections[n]!).tls && !Case.mergeable c.link.source.files[g]!.sections[n]! &&
      (c.places.spot[((g,n),off)]?.isNone || (c.places.row[k]?).all fun j => (nameRow c.bytes j).kind != 10)
  | _ => false

/-- The key stands for definition `i` of object `o`, and both descriptions give others the same name, version and visibility. -/
def stands (o i : Nat) (k : Key) : Bool :=
  let s := t.objects[o]!.symbols[i]!
  let thread := match s.target o with | .inside g n _ => c.link.source.files[g]!.sections[n]!.tls | _ => false
  (c.link.definition k).any (fun (_,y) => y.binding == s.bind && y.kind == s.kind && if s.common then
      -- COMMON storage has the size that the objects ask for, and that is enough for the variable of a library.
      s.bind != 2 && !s.absolute && s.kind == 1 && y.size != 0 && (commonSize t.objects s.name).1 == y.size && (t.supplied s.name).all (fun d => !(d.1.lld || d.2.bind == 1) || d.2.kind != 1 || d.2.size ≤ y.size)
    else y.size == s.size) &&
    s.name == letters (c.label k) && s.same.isNone && meets common (c.place k) (s.target o) && thread == (s.kind == 6) && (splitName s.name).1 == letters (Loaded.defined c k).1 &&
    k == c.link.key o i && o < c.link.source.files.size && i < c.link.source.files[o]!.symbols.size && (s.kind != 10 || resolver c k) &&
    t.offers s.name == some (Loaded.shortTag (Loaded.exportTag c k)) && t.visibility s.name == c.plan.visibility k % 4

/-- The section of a definition is in the file. -/
def present (x : Inputs) (q : Nat × Nat) : Bool := (c.places.base[q]?).isSome || (x.at_ q).merges || (x.at_ q).frames

def unloaded (o i : Nat) : Bool := match t.objects[o]!.symbols[i]!.target o with
  | .inside _ n _ => !(t.objects.at_ (o,n)).loaded
  | _ => false

/-- If the short description wants others to find this definition, the Lean linker exports it. -/
def exports (o i : Nat) : Bool :=
  let s := t.objects[o]!.symbols[i]!
  let k := c.link.key o i
  s.same.isNone && (s.bind == 0 || s.place == 0) || !(t.offers s.name).isSome || !t.required s.name || !t.wins o i ||
    unloaded t o i ||
    t.collects && !t.mentioned s.name && !present c t.objects (o,s.place) || t.listed k && (c.places.row[k]?).all (· < c.places.count) && stands t c common o i k

def exported : Bool := (List.range t.objects.size).all fun o => (List.range t.objects[o]!.symbols.size).all fun i => exports t c common o i

/-- Others may find this row, as `Exports.honest` has it: a definition that both descriptions export, one in a section that takes no memory, another name of a copied variable,
a name of the linker with its address, or a version. -/
def offered (j : Nat) : Bool :=
  let r := nameRow c.bytes j
  r.place == 0 ||
    (t.winners r.name).any (fun (o,i) => (t.wanted t.objects[o]!.symbols[i]!.name || t.behind) && (t.key j).any (stands t c common o i) || unloaded t o i) ||
    !c.shared && t.copies.any (fun e => r.value == e.site && let q := nameRow c.bytes e.symbol
      (t.supplied (q.version.elim q.name fun v => versioned q.name v.2)).any fun d => (t.rows d.1).any fun q =>
        q.defines && q.value == d.2.value && r.name == q.name && (r.version == q.version || r.version == none) && r.kind == q.kind && r.size == q.size) ||
    (purpose t.objects r.name).isSome && !t.defined r.name && edge c (CoreLink.ofLetters r.name) r.value ||
    r.place == 0xfff1 && (versions c.bytes).any (·.version.2 == r.name)

def honest : Bool := (List.range c.places.count).all (offered t c common)

end Agree
end Short
