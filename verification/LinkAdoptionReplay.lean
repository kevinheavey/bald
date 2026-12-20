import LinkAdoption
open LinkAdoption


/-- A partial object, one already whole, then a new reader. Revisit all
accumulated names on each successful step. -/
private def env : Env :=
  ⟨0,false,true,true,false,false,true,true,[],fun _ => 16,
    fun keys => some (if keys.contains 9 then [0,1,2] else [0,1])⟩

private def round (m : Move) : Round := ⟨m,fun _ => false,fun _ => false⟩

private def examples : IO Unit := do
  let seed := initial ⟨[0,1],[1]⟩
  let a := round (.addresses [7])
  let b := round (.promote 9)
  let requests := [a,b,round (.addresses [11])]
  let some result := run env seed requests | throw (IO.userError "three movements refused")
  unless result.rounds == 3 && result.held == [0,1,2] && result.whole == [2,0,1] &&
      result.names == [7,9,11] && result.promotions == [9] do
    throw (IO.userError "movement state mismatch")
  let stop := fun c rs => (run c seed rs).isNone
  let count := fun n => {env with users := fun _ => some (List.range n)}
  let bytes := fun n => {env with size := fun k => if k == 0 then n else 0}
  unless !stop (count 64) [a] && stop (count 65) [a] &&
      !stop (bytes 1048576) [a] && stop (bytes 1048577) [a] &&
      stop env (requests ++ [a]) && stop env [a,b,b] &&
      stop {env with ordinary := false} [b] && stop {env with required := [7]} [a] &&
      stop {env with users := fun _ => none} [a] &&
      stop env [{a with oldError := fun _ => true}] &&
      !stop env [{a with parseError := fun _ => true}] &&
      stop env [a,{b with parseError := fun _ => true}] do
    throw (IO.userError "movement stop condition mismatch")

def main : IO Unit := do
  examples
  let stream ← IO.getStdin
  let mut n := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let [some r,some image,some count,some bytes] := (line.trimAscii.toString.splitOn " ").map String.toNat?
      | throw (IO.userError "malformed movement budget record")
    unless r ≤ 1 && Mir.objects image (r == 1) == count && Mir.bytes image (r == 1) == bytes do
      throw (IO.userError s!"production movement limits differ at {image}")
    n := n + 1
  unless n == 12316 do throw (IO.userError "incomplete budget replay")
  IO.println s!"Matched {n} production movement budget decisions"
