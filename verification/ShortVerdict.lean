import ShortConditions
import ShortSelect
import SystemLinkMeaningFind
import SystemLink

/-! A checker for whole commands, which reads the command by the short rules. The Lean linker only gets the objects that they find, and plans the link.
[ShortVerdictProofs](ShortVerdictProofs.lean) proves that a file is a correct program if this finds nothing wrong. -/
namespace Short.Verdict
open SystemLink (ObjectFile Input Options)
open SystemLink.Meaning
open CoreLink (Result require)

deriving instance DecidableEq for Section
deriving instance DecidableEq for Symbol
deriving instance DecidableEq for Object

/-- The Lean linker's view of an object. The short rules leave out symbol versions in objects, symbol tables that start with a symbol, and definitions in
sections with SHF_EXCLUDE. -/
def object (m : Candidate) : Result ObjectFile := do
  let o := m.1
  let f ← ObjectFile.read "input" o.bytes
  require (o == readObject o.bytes o.member) "options change the object, or it is a library"
  require (f.machine == .x86) "another machine"
  require ((o.symbols[0]?).all fun s => s.bind == 0 && s.place == 0) "a symbol table that starts with a symbol"
  require ((List.range f.symbols.size).all fun n => let y := f.symbols[n]!
    y.name.splitOn "@" == [y.name] && (y.binding == 0 || match y.location with | .inside k => f.sections[k]!.flags &&& 0x80000000 == 0 | _ => true)) "a symbol with a version or in a section that isn't linked"
  return f

def archive (p : Pool) : Result Input := do
  let whole := (p.head?.map (·.2)).getD false
  require (p.all (·.2 == whole)) "a mixed archive"
  return .archive (← p.mapM object).toArray whole

/-- An empty pool ends each group. Other inputs are one pool. -/
def inputs (gs : List Group) : Result (List Input) := gs.mapM fun g => match g.reverse with
  | [] :: ps => .group <$> ps.reverse.mapM archive
  | [p] => archive p
  | _ => throw "several archives outside a group"

/-- What the short request means for the Lean linker, and whether the program has flags that ask a loader to bind all functions at once. -/
def options (r : Request) (now : Bool) : Options :=
  {kind := if r.moves then .pie else .exec, fixed := r.moves, now, entry := some (SystemLink.ofLetters r.entry), undefined := r.asked.map SystemLink.ofLetters, gc := r.collect, frameHeader := r.index}

/-- What is wrong with a file for these words of a command, or an error if there is no answer. What is only `unusual` can still be right. -/
def verdict (files : Name → Option ByteArray) (words : List String) (b : ByteArray) : Result (List String) := do
  let some c := Command.of files words | throw "unknown command"
  let r := c.request
  let gs := c.items.map (·.map (·.map fun m => (r.wrap m.1,m.2)))
  let o := options r (words.contains "now")
  require (r.defined.isEmpty && r.lld == some false) "names of the command, or LLD's rules"
  require ((SystemLink.request o).wanted.map SystemLink.letters == r.names && r.entry == ascii (o.entry.getD "_start")) "other names"
  require (gs.all fun g => g.all fun p => p.all fun m => num m.1.bytes 16 2 != 3) "a library"
  let y ← SystemLink.prepare o (← inputs gs)
  -- Archive members have a fixed order here, too, as if the command named them. Nobody has to know then which files are members.
  let p : Selection := ⟨y.plan.options,y.plan.link,y.plan.atoms,.ofList (List.range y.plan.link.source.files.size)⟩
  let w := found (← (SystemLink.Compare.run (SystemLink.Compare.unloaded y b) b {}).mapError ("no places found: " ++ ·)) p
  let f ← File.open b w.startup
  let k : Case := ⟨p.grown [],w,f⟩
  require (!k.loaded) "a program with a loader"
  return (k.conditions.filter (!·.2)).map (·.1) ++ k.unusual.map ("unusual " ++ ·)

end Short.Verdict
