import MachoLinkRuntime

/-! Check the runtime tables of a Mach-O image and print them.

    MachoLinkRuntimeMain IMAGE POINTERS [--signed]

POINTERS lists what dyld fills in, one `rebase ADDRESS TARGET` or
`bind ADDRESS ADDEND NAME` per line. It stands in for the image checker,
which is to read them from the image. --signed rejects an image without a
signature, as the kernel does for arm64. `--sha256 FILE` prints a hash. -/
open CoreLink MachoLink MachoLink.Runtime

private def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun c => let s := String.ofList (Nat.toDigits 16 c.toNat); if s.length < 2 then "0" ++ s else s)

private def pointer (line : String) : Result Pointer :=
  match (line.splitOn " ").filter (· ≠ "") with
  | ["rebase",a,v] => match a.toNat?, v.toNat? with
    | some a, some v => .ok ⟨a,.rebase v,none,0,false⟩
    | _, _ => .error s!"invalid pointer: {line}"
  | ["bind",a,n,name] => match a.toNat?, n.toInt? with
    | some a, some n => .ok ⟨a,.bind .flat name n false,none,0,false⟩
    | _, _ => .error s!"invalid pointer: {line}"
  | _ => .error s!"invalid pointer: {line}"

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
  | image :: pointers :: rest => do
    let b ← IO.FS.readBinFile image
    let lines := ((← IO.FS.readFile pointers).splitOn "\n").filter (· ≠ "")
    let result : Result (List String) := do
      require (rest.isEmpty || rest == ["--signed"]) "unknown option"
      let ⟨c,_⟩ ← check b (← lines.mapM pointer)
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
    IO.eprintln "usage: MachoLinkRuntimeMain IMAGE POINTERS [--signed]"
    return 2
