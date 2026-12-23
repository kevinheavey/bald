import LinkReferenceDynamicGcOrdinary

/-! Collected inputs as the older description of a link. -/
namespace LinkReference.Dynamic
open Relr.Elf

namespace GcOrdinary
open Relr.Elf.Objects LinkObjects
open Relr.Dynamic.Gc (Graph mark)

def prepare (flavor : Selection.Order) (inputs : List (Bool × InputFile))
    (extra : List InputFile) (soname : Name) (version interp : Option Name) (now : Bool)
    (runpath : Option Name) (script : VersionScript) (binding : LocalBinding)
    (output : OutputOptions) (allowHost publish : Bool) :
    Except String (Selection.Inputs × Job) := do
  checkPath runpath
  let objects := (inputs.filter fun (_,b) => number b.bytes 16 2 == 1).map (·.2.bytes)
  let p ← read objects version script interp.isSome publish
  let pick := fun names => Selection.prepare flavor inputs extra version [] script
    (some ((retained p names).flatMap strong))
  let result ← select flavor interp.isSome pick inputs.length
  let fs := result.selected
  let kept := retained p result.required
  let live := kept.map GcData.names
  let boot : Batch.Startup := {allowHost, live := some live.flatten.eraseDups, liveByFile := some live}
  let x ← Batch.assemble soname version interp kept fs.direct fs.runtime boot script binding
  let j ← Pie.finish (Pie.select x.job publish result.required) (flavor == .lld)
  let j := {j with now,runpath,output}
  let j ← FrameIndex.attach plan j (kept.flatMap Batch.ObjectFile.frames) x.bases
  return (fs,j)

end GcOrdinary
end LinkReference.Dynamic
