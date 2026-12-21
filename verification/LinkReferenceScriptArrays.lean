import LinkReferencePacking

/-! A typed callback array must remain a dense vector in one section.
A script chooses its pointer order but cannot mix in ordinary data,
silently change its type or introduce null callback slots. -/
namespace LinkReference.Packing.ScriptArrays
open LinkObjects LinkArrays

def uniform (g : Group) :=
  let k := family g.first.name
  g.parts.all (fun p => family p.name == k) &&
    match k with
    | none => (family g.name).isNone
    | some f => g.name == f.name && g.padding.all (· == 0)

def valid (gs : List Group) :=
  gs.all uniform &&
    [Family.preinit,.init,.fini].all fun k =>
      (gs.filter fun g => family g.first.name == some k).length ≤ 1

end LinkReference.Packing.ScriptArrays
