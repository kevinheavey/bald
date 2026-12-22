import SystemLinkAudit
import SystemLinkLower
import SystemLinkAdjust
import SystemLinkLazy

/-! The whole link of already opened inputs. -/
namespace SystemLink

private def relax (l : Linkage) (a : Atom) : Result Atom := do
  let file := l.source.files[a.file]!
  let target := fun i => (⟨file.symbols[i]!.name,match l.place (l.key a.file i) with
    | .inside .. | .layout => true
    | _ => false⟩ : Lower.Target)
  let data ← (Lower.run a.data target).mapError fun e => s!"{file.path}: {e}"
  return {a with data}

/-- Names that the command itself refers to. -/
def roots (o : Options) : List String :=
  (if o.kind == .shared then o.entry.toList else [o.entry.getD "_start"]) ++ o.undefined ++
    o.definitions.filterMap (·.target)

/-- Choose the files and definitions of the link. -/
def select (o : Options) (inputs : List Input) : Result Resolved := do
  if o.lazy then Lazy.run inputs (roots o) o.multiple else Resolved.run inputs (roots o) o.multiple

def prepare (o : Options) (inputs : List Input) : Result Image := do
  let r ← (← select o inputs).adjust o
  if !o.loose.getD (o.kind == .shared) then r.complete o.ignored
  if o.alone then
    if let some lib := r.libraries[0]? then throw s!"{lib.path}: shared library in a static link"
  let r ← r.localize o
  let l := Linkage.make r
  let index := fun (name : String) => r.index[name]?
  let roots := (roots o ++ [o.init,o.fini]).filterMap index
  let atoms ← Live.select l o.gc (roots ++ exported o l)
  let atoms := atoms.map fun a => if backwards a.data then {a with data := reversed a.data} else a
  let atoms ← if o.alone then atoms.mapM (relax l) else pure atoms
  Image.build (← Plan.scan o l atoms)

/-- Only bytes that pass the audit leave the linker. -/
def Image.emit (x : Image) : Result ByteArray := do
  let b ← x.write
  let _ ← x.audit b
  return b

end SystemLink
