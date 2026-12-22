import SystemLinkAudit

/-! The whole link of already opened inputs. -/
namespace SystemLink

def prepare (o : Options) (inputs : List Input) : Result Image := do
  let entry := if o.kind == .shared then o.entry.toList else [o.entry.getD "_start"]
  let r ← Resolved.run inputs (entry ++ o.undefined)
  if !o.loose.getD (o.kind == .shared) then r.complete
  let l := Linkage.make r
  let index := fun (name : String) => r.index[name]?
  let roots := (entry ++ o.undefined ++ [o.init,o.fini]).filterMap index
  let atoms ← Live.select l o.gc (roots ++ exported o l)
  let atoms := atoms.map fun a => if backwards a.data then {a with data := reversed a.data} else a
  Image.build (← Plan.scan o l atoms)

/-- Only bytes that pass the audit leave the linker. -/
def link (o : Options) (inputs : List Input) : Result ByteArray := do
  let x ← prepare o inputs
  let b ← x.write
  let _ ← x.audit b
  return b

end SystemLink
