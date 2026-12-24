import LinkReferenceSystem

/-! Links about which the claim for the system stages says nothing, because GNU ld and Bald follow a rule that the
reference does not have yet, or Bald differs from both on purpose. The claim and its tests use the same functions. -/
namespace LinkReference.System
open Std SystemLink SystemLink.Meaning

private partial def libraries : Input → List SharedFile
  | .shared l _ => [l]
  | .group xs => xs.flatMap libraries
  | _ => []

/-- An object has a tentative definition of data, and a library of the command a strong one. GNU ld and Bald use the library's
variable, with its initial value. LLD and the reference use the object's, which is zero. -/
def outranked (inputs : List Input) (p : Selection) : Bool := p.link.source.globals.any fun g => match g.owner with
  | .regular f _ => p.link.source.files[f]!.path == "<common>" && (inputs.flatMap libraries).any fun l => l.symbols.any fun s =>
      s.defined && !s.hidden && s.name == g.name && s.binding != 2 && s.kind != 2 && s.kind != 10
  | _ => false

/-- The names that a file defines, and how: weakly (0), as tentative storage (1) or strongly (2). -/
private def definitions (f : ObjectFile) : List (String × Nat) := f.symbols.toList.flatMap fun s =>
  if s.binding == 0 || s.location == .undefined then [] else
    (definedNames s.name).map (·,if s.location == .common then 1 else if s.binding == 2 then 0 else 2)

private partial def members : Input → List ObjectFile
  | .archive fs _ => fs.toList
  | .group xs => xs.flatMap members
  | _ => []

/-- A selected file needs a name that no selected file defines, but a member of an archive does. GNU ld does not go back to
an archive that it has searched. Bald does, which links circular libraries without --start-group. -/
def passed (inputs : List Input) (p : Selection) : Bool :=
  let open_ := HashSet.ofList <| (p.link.source.globals.toList.filter fun g => g.strong && g.owner == .undefined).map (·.name)
  !open_.isEmpty && (inputs.flatMap members).any fun f => (definitions f).any fun d => open_.contains d.1

/-- The selected files have a weak, a tentative and a strong definition of one name. GNU ld and Bald skip a strong one that
they pass while the weak one is in force. The reference can load it then. -/
def overtaken (p : Selection) : Bool :=
  let all := p.link.source.files.toList.flatMap definitions
  let named := fun (n : Nat) => HashSet.ofList ((all.filter (·.2 == n)).map (·.1))
  let (weak,strong) := (named 0,named 2)
  all.any fun d => d.2 == 1 && weak.contains d.1 && strong.contains d.1

/-- An object defines a name that GNU ld's default script assigns, and so does Bald. LLD and the reference keep the definition. -/
def reassigned (p : Selection) : Bool := p.link.source.files.any fun f => (definitions f).any fun d =>
  ["_edata","__bss_start","_end"].contains d.1

/-- A group in a group, which Bald joins to the outer one. -/
def nested (xs : List ScriptSource.Argument) : Bool := xs.any fun
  | .group ys => ys.any fun | .group _ => true | _ => false
  | _ => false

/-- The libraries after `--as-needed`, by the name that the loader looks for. -/
private partial def optional : Input → List String
  | .shared l true => [l.soname]
  | .group xs => xs.flatMap optional
  | _ => []

/-- A library after `--as-needed` gave a definition that a later object replaced, and nothing else uses the library. GNU ld and
the reference still name it. Bald only names the libraries that the finished link uses. -/
def replaced (inputs : List Input) (p : Selection) : Bool :=
  let optional := inputs.flatMap optional
  let used := HashSet.ofList <| p.link.source.globals.toList.filterMap fun g => match g.owner with | .shared l _ => some l | _ => none
  (List.range p.link.source.libraries.size).any fun l => !used.contains l && optional.contains p.link.source.libraries[l]!.soname

/-- Only a later pass over a group needs a library after `--as-needed`. GNU ld and Bald list the libraries in the order of
the command. The reference lists them in the order of loading. -/
def reordered (inputs : List Input) (p : Selection) : Bool :=
  let command := (inputs.flatMap libraries).map (·.soname)
  let places := p.link.source.libraries.toList.filterMap fun l => command.idxOf? l.soname
  (places.zip (places.drop 1)).any fun (i,j) => j < i

/-- Why the claim leaves a link out. -/
def beyond (src : ScriptSource.State) (inputs : List Input) (p : Selection) : Option String :=
  ([("a library outranks a tentative definition",outranked inputs p),("Bald goes back to an archive",passed inputs p),
    ("weak, tentative and strong definitions of one name",overtaken p),("a definition of a name of the default script",reassigned p),
    ("a library that a later object replaces",replaced inputs p),
    ("a library that only a later pass needs",reordered inputs p),("nested groups",nested src.files)].find? (·.2)).map (·.1)

end LinkReference.System
