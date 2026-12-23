import LinkReferenceDynamicGcData

/-! A collected data link as the older description of a link. -/
namespace LinkReference.Dynamic
open Relr.Elf

namespace GcData
open Relr.Dynamic

def prepare (flavor : Selection.Order) (inputs : List (Bool × InputFile))
    (runtime : List InputFile) (soname : Name) (now : Bool := false)
    (runpath : Option Name := none) (output : OutputOptions := {})
    (allowHost : Bool := false) : Except String Job := do
  checkPath runpath
  let objects := (inputs.filter fun (_,b) => number b.bytes 16 2 == 1).map (·.2.bytes)
  let units ← objects.indexed.mapM fun (i,b) => Gc.readUnit b i true
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b
  let marked := Gc.mark (Gc.derive units (policy flavor))
  let kept ← (Batch.selectGroups files).mapM (collect marked)
  let order := (kept.flatMap names).eraseDups
  let keys ← order.mapM fun raw => do
    let (name,v) ← spelling raw
    pure (name,v.map (·.name))
  let x ← Selection.prepare flavor inputs runtime none [] (live := some keys)
  let y ← Batch.assemble soname none none kept x.direct x.runtime {live := some order,allowHost}
  Selection.check x y.job.needed
  return {y.job with now,runpath,output}

end GcData

end LinkReference.Dynamic
