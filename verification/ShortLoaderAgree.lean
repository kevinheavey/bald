import ShortLoaderConditions

/-! Whether the Lean linker and the short rules have the same inputs for a file with a loader: a test for one link.
[ShortLoaderAgreeProofs](ShortLoaderAgreeProofs.lean) proves what follows if it holds. -/
namespace Short.Agree
open SystemLink (ObjectFile InputSymbol SharedFile SharedSymbol referenceName definedNames)
open SystemLink.Meaning
open CoreLink (letters ofLetters)

/-- Both have the same row for a symbol that refers to a name, and a definition answers to the same names. An object can use versions, as in `f@V` and `f@@V`. -/
def mention (s : Symbol) (y : InputSymbol) : Bool :=
  y.binding == s.bind && (y.location == .undefined) == (s.place == 0) && (y.location == .common) == s.common &&
    (y.location != .undefined || letters (referenceName y.name) == s.name) &&
    (y.location != .common || letters ((definedNames y.name).headD y.name) == s.name) &&
    (y.location == .undefined || (definedNames y.name).all fun m => letters m == s.name || (splitName (letters m)).2.isSome && (splitName (letters m)).1 == s.name)

def mentions (o : Object) (f : ObjectFile) : Bool :=
  f.symbols.size == o.symbols.size && (o.symbols[0]?).all (·.bind == 0) && (List.range o.symbols.size).all fun i => i == 0 || mention o.symbols[i]! f.symbols[i]!

/-- Only the library itself uses this row, or it stands for a version. -/
def hidden (r : NameRow) : Bool := r.bind == 0 || r.place != 0 && (r.visibility == 1 || r.visibility == 2) || r.place != 0 && r.number == 0 ||
  r.place == 0xfff1 && r.kind == 1 && r.size == 0 && r.version.map (·.2) == some r.name

def row (r : NameRow) (y : SharedSymbol) : Bool :=
  letters y.name == r.name && y.binding == r.bind && y.kind == r.kind && y.visibility == r.visibility && y.defined == (r.place != 0) && y.absolute == (r.place == 0xfff1) && y.value == r.value && y.size == r.size &&
    y.hidden == r.hidden && y.version.map letters == r.version.map (·.2)

/-- Both have the same symbols of a library, in the same order. -/
def library (rows : List NameRow) (l : SharedFile) : Bool :=
  let seen := rows.filter (!hidden ·)
  seen.length == l.symbols.size && (seen.zip l.symbols.toList).all (fun (r,y) => row r y) &&
    rows.all fun r => [0,1,2,10].contains r.bind && (r.place != 0 || !r.hidden) && r.visibility < 4

/-- The libraries without repetition, the first of each name. -/
def once : List Object → List Object
  | [] => []
  | o :: os => o :: (once os).filter (·.needed != o.needed)

/-- The inputs, the names of the command and the kind of output are the same for both, each with what it is about. `files` are the objects that the Lean linker chose. -/
def parts (x : Inputs) (r : Request) (c : Case) (files : Array ObjectFile) (rows : Object → List NameRow := Object.rows) : List (String × Bool) :=
  -- Reads each name once.
  let wanted := Std.HashSet.ofList (SystemLink.request c.options).wanted
  let own := plainObjects x
  let all := Short.libraries x
  let libraries := once all
  [("objects",files.size == own.size && (List.range own.size).all (fun f => mentions own[f]! files[f]!)),
   ("weak COMMON storage",own.all fun o => o.symbols.all fun s => !s.common || s.bind != 2),
   ("names of -u",r.asked.all fun n => letters (ofLetters n) == n && wanted.contains (ofLetters n)),
   ("the entry point as a request",(List.range c.places.count).all fun i => (nameRow c.bytes i).place != 0 || (c.view.symbol c.bytes i).all fun s =>
      (ofLetters s.name :: s.version.toList.map fun v => ofLetters s.name ++ "@" ++ ofLetters v.2).all fun n => !wanted.contains n || r.asked.contains (letters n)),
   ("number of libraries",libraries.length == c.link.source.libraries.size),
   ("libraries",(libraries.zip c.link.source.libraries.toList).all (fun (o,l) => library (rows o) l) && all.all fun o => libraries.any fun u => o.needed == u.needed && o.bytes == u.bytes),
   ("-shared",c.shared == r.shared),("-z defs",c.options.defs == r.settings.contains "defs")]

def link (x : Inputs) (r : Request) (c : Case) (files : Array ObjectFile) : Bool := (parts x r c files).all (·.2)

end Short.Agree
