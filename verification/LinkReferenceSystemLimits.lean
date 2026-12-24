import LinkReferenceSystem

/-! Links about which the claim for the system stages says nothing, because GNU ld and Bald follow a rule that the
reference does not have yet, or Bald differs from both on purpose. The claim and its tests use the same functions. -/
namespace LinkReference.System
open Std SystemLink SystemLink.Meaning

/-- The names that a file defines, and how: weakly (0), as tentative storage (1) or strongly (2). -/
private def definitions (f : ObjectFile) : List (String × Nat) := f.symbols.toList.flatMap fun s =>
  if s.binding == 0 || s.location == .undefined then [] else
    (definedNames s.name).map (·,if s.location == .common then 1 else if s.binding == 2 then 0 else 2)

private partial def members : Input → List ObjectFile
  | .archive fs _ => fs.toList
  | .group xs => xs.flatMap members
  | _ => []

/-- A file of a program needs a name that no selected file defines, but a member of an archive does. GNU ld does not go back to
an archive that it has searched, and only links if just unused sections need the name. Bald goes back, as LLD does, which links
circular libraries without --start-group. -/
def passed (inputs : List Input) (p : Selection) : Bool :=
  let open_ := HashSet.ofList <| (p.link.source.globals.toList.filter fun g => g.strong && g.owner == .undefined).map (·.name)
  p.options.kind != .shared && !open_.isEmpty && (inputs.flatMap members).any fun f => (definitions f).any fun d => open_.contains d.1

/-- The selected files have a weak, a tentative and a strong definition of one name. GNU ld and Bald skip a strong one that
they pass while the weak one is in force. The reference can load it then. -/
def overtaken (p : Selection) : Bool :=
  let all := p.link.source.files.toList.flatMap definitions
  let named := fun (n : Nat) => HashSet.ofList ((all.filter (·.2 == n)).map (·.1))
  let (weak,strong) := (named 0,named 2)
  all.any fun d => d.2 == 1 && weak.contains d.1 && strong.contains d.1

/-- An object has a global definition in a `.debug_*.dwo` section that linkers leave out. GNU ld and the reference ignore it.
Bald lets it compete with others, because it does not look for symbols in the sections of split debug information, which
every object of -gsplit-dwarf=single has. -/
def excluded (p : Selection) : Bool := p.link.source.files.any fun f => f.symbols.any fun s => s.binding != 0 && match s.location with
  | .inside n =>
    let s := f.sections[n]!
    s.flags &&& 0x80000000 != 0 && (s.name.startsWith ".debug_" || s.name.startsWith ".zdebug_") && s.name.endsWith ".dwo"
  | _ => false

/-- An object has a loaded `.sframe` section, a table for stack traces. GNU ld and Bald join these tables into one. The reference
puts them one after another. -/
def framed (p : Selection) : Bool := p.link.source.files.any fun f => f.sections.any fun s => s.alloc && s.name == ".sframe" && s.size != 0

/-- `-u` names a symbol that a library after --as-needed defines. For Bald and the reference, this is a reference that needs the
library. GNU ld drops it. Bald drops it too if no object is before it, and if it keeps it, it can miss archive members that
the library needs. -/
def requested (inputs : List Input) (p : Selection) : Bool :=
  let rec optional : List Input → List SharedFile
    | [] => []
    | .shared lib asNeeded::rest => (if asNeeded then [lib] else []) ++ optional rest
    | .group xs::rest => optional xs ++ optional rest
    | _::rest => optional rest
  !p.options.undefined.isEmpty && (optional inputs).any fun l => l.symbols.any fun s => s.defined && p.options.undefined.contains s.name

/-- Why the claim leaves a link out. -/
def beyond (inputs : List Input) (p : Selection) : Option String :=
  ([("Bald goes back to an archive",passed inputs p),
    ("weak, tentative and strong definitions of one name",overtaken p),("a definition in a section of split debug information",excluded p),
    ("tables for stack traces",framed p),("-u for a name of an --as-needed library",requested inputs p)].find? (·.2)).map (·.1)

end LinkReference.System
