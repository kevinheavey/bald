import LinkReferenceDynamicCompareGot

/-! A second root can have its own independently linked libraries.
Reconstruct both breadth-first scopes and compare reachable edges.
Supplied snapshots may differ in order, load bias and file layout. -/
namespace LinkReference.Dynamic.Compare
open Relr.Dynamic

def alternative (j : Job) (libs : List InputFile) : Job :=
  {j with libraries := InputFile.place libs []}

structure Independent (j : Job) (other : ByteArray) (libs : List InputFile) where
  reference : ByteArray
  fresh : link j = .ok reference
  left : Group j reference
  right : Group (alternative j libs) other
  graph : left.objects.map Dso.node = right.objects.map Dso.node
  paths : SearchPath j left.main.src.bytes left.main.dir ∧
    SearchPath j right.main.src.bytes right.main.dir
  binding : j.binding.Matches left.main ∧ j.binding.Matches right.main
  ready : left.objects.all (bindNow left.objects) ∧ right.objects.all (bindNow right.objects)
  protection : Ibt.Root j other
  providers : Ibt.Same (left.objects.tail.map Provider.image) (right.objects.tail.map Provider.image)

def independent (j : Job) (other : ByteArray) (libs : List InputFile) :
    Except String (Independent j other libs) := do
  let ⟨props⟩ ← Ibt.checkRoot j other
  match h : link j with
  | .error e => throw e
  | .ok b =>
    let left ← Lazy.verify (j.root b) j.libraries policy
    let right ← Lazy.verify (j.root other) (alternative j libs).libraries policy
    if graph : left.objects.map Dso.node = right.objects.map Dso.node then
      if paths : SearchPath j left.main.src.bytes left.main.dir ∧
          SearchPath j right.main.src.bytes right.main.dir then
        if binding : j.binding.Matches left.main ∧ j.binding.Matches right.main then
          if ready : left.objects.all (bindNow left.objects) ∧ right.objects.all (bindNow right.objects) then
            if providers : Ibt.Same (left.objects.tail.map Provider.image)
                (right.objects.tail.map Provider.image) then
              return ⟨b,h,left,right,graph,paths,binding,ready,props,providers⟩
            throw "different dependency GNU properties or split PLT"
          throw "unbound runtime dependency"
        throw "symbolic binding differs"
      throw "dynamic search paths differ"
    throw "dynamic dependency graphs differ"

end LinkReference.Dynamic.Compare
