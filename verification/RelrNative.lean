import RelrRustEncodeMir
import RelrRustEmitMir
import RelrRustSettleMir

open Relr

private def nums (args : List String) := args.mapM fun x => x.toNat?

private def writer : Option (List Nat) := do
  let table ← RustEmit.Mir.checked 1 32 8 2 33
  let log ← RustEmit.Mir.write table 33 [0x0102030405060708,17]
  return Store.read (Store.queue (fun _ => 189) log) 0 33

private def report : Option (List Nat) → String
  | none => "-"
  | some xs => toString xs

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | "encode" :: args =>
      let some (w :: xs) := nums args | throw (IO.userError line)
      let (sites, words) := RustEncode.Mir.encode (fun ys => ys.mergeSort fun a b => decide (a ≤ b)) w xs
      IO.println s!"{sites} {report words}"
    | ["settle", available, fit] =>
      let some bytes := available.toNat? | throw (IO.userError line)
      let (size, pass) := RustSettle.Mir.settle 0 (some (bytes, [12])) 8 (fit == "1")
      match pass with
      | .retry => IO.println s!"{size} retry"
      | .ready result => IO.println s!"{size} {report result}"
    | ["write"] => IO.println (report writer)
    | _ => throw (IO.userError line)
