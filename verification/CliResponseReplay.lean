import CliResponse

open CliResponse

private def field (bs : Bytes) := String.intercalate "," (bs.map toString)

private def sample (word : Bytes) : IO Unit := do
  let ws := [[], word, [45, 114], word]
  IO.println (String.intercalate "\t"
    [field word, field (ws.flatMap (emit false)), field (ws.flatMap (emit true))])

private def table (gnu : Bool) : Bytes :=
  (List.range 256).map fun n =>
    match byteKind gnu n with
    | .plain => 0
    | .space => 1
    | .syntax => 2

def main : IO Unit := do
  IO.println (field (table false))
  IO.println (field (table true))
  -- ASCII syntax and separators, a UTF-8 sequence and a native path byte.
  let alphabet : Bytes := [9, 10, 11, 12, 13, 32, 34, 36, 39, 65, 92, 96, 195, 169, 255]
  sample []
  for i in [1:256] do sample [i.toUInt8]
  for a in alphabet do
    for b in alphabet do
      sample [a, b]
      for c in alphabet do sample [a, b, c]
  for n in [0:65] do
    let run := slashes n
    sample (run ++ [quote, quote] ++ run)
    sample ([65] ++ run ++ [lf, quote] ++ run ++ [quote])
