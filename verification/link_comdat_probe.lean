import LinkComdatMir

namespace LinkComdat.Mir

-- The generator inserts this probe in each translated namespace.
private def probe (code : Nat) (reverse : Bool) : Nat := Id.run do
  let mut seen : List Key := []
  let mut bits := 0
  for file in (if reverse then [1,0] else [0,1]) do
    for slot in [:2] do
      let i := 2*file + slot
      let tag := (code / 6^i) % 6
      let k : Key := ⟨if tag == 3 then 15 else 0, if tag == 1 then 29 else 17, if tag == 2 then 2 else 1⟩
      match action (tag != 4) (seen.any (fun p => hit p k)) with
      | .skip => continue
      | .insert => seen := k::seen
      | .lose =>
        let members := if tag == 5 then [4] else if slot == 0 then [1,2] else [3]
        for member in members do
          let some bit := mark member 4 | return 256
          if bit then bits := bits ||| 2^(4*file + member)
  return bits

def probes : IO Unit := do
  for reverse in [false,true] do
    for code in [:6^4] do
      IO.println (probe code reverse)

end LinkComdat.Mir
