import MachoLinkImageRead
import MachoLinkRuntime

/-! Check the runtime tables of a Mach-O image and print them.

    MachoLinkRuntimeMain IMAGE [--signed]

The image checker's reader says what dyld fills in. --signed rejects an image without a
signature, as the kernel does for arm64. `--sha256 FILE` prints a hash. -/
open CoreLink MachoLink MachoLink.Runtime

private def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun c => let s := String.ofList (Nat.toDigits 16 c.toNat); if s.length < 2 then "0" ++ s else s)

private def shown (x : Option Nat) : String := (x.map toString).getD "-"

private def report (c : Contents) (b : ByteArray) : List String :=
  c.unwind.map (fun r => s!"unwind {r.found.start} {r.stop} {r.found.encoding} {shown r.found.personality} {shown r.found.lsda} {(r.found.program.map hex).getD "-"}") ++
  c.starts.map (fun a => s!"start {a}") ++
  c.threads.descriptors.map (fun d => s!"thread {d.address} {d.offset}") ++
  [s!"template {c.threads.start} {c.threads.stop}"] ++
  match c.signature with
  | none => ["unsigned"]
  | some d => s!"signature {d.flags} {d.limit} {d.page} {d.identifier}" ::
    (d.signature b).hashes.toList.map fun h => s!"hash {hex h}"

def main : List String → IO UInt32
  | ["--sha256",path] => do
    IO.println (hex (Sha.sha256 (← IO.FS.readBinFile path)))
    return 0
  | image :: rest => do
    let b ← IO.FS.readBinFile image
    let result : Result (List String) := do
      require (rest.isEmpty || rest == ["--signed"]) "unknown option"
      let v ← Image.read b
      let ⟨c,_⟩ ← check b (v.pointers.toList.filter (·.stage == .start))
      require (rest.isEmpty || c.signature.isSome) "unsigned image"
      return report c b
    match result with
    | .ok lines =>
      IO.println ("\n".intercalate lines)
      return 0
    | .error e =>
      IO.eprintln s!"{image}: {e}"
      return 1
  | _ => do
    IO.eprintln "usage: MachoLinkRuntimeMain IMAGE [--signed]"
    return 2
