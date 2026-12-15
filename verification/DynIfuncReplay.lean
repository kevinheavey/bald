import DynIfuncElf

open Relr Relr.Dynamic Relr.Dynamic.Ifunc

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let client :: library :: rest := args | throw (IO.userError "expected two IFUNC files")
  let some [base,lib,indirect,ptr,got,jump,igot,a,b,c,d,e,f] := rest.mapM String.toNat?
    | throw (IO.userError "expected IFUNC observations")
  let source := Source.mk (← IO.FS.readBinFile client) base none
  let dep := Source.mk (← IO.FS.readBinFile library) lib none
  -- In these fixtures every resolver is exactly an eight-byte LEA/RET
  -- followed by its chosen implementation. No relocation data is used
  -- to supply the resolver address or derive the return value.
  let returns : Returns := fun _ r => r+8
  let cert ← IO.ofExcept (Ifunc.certify source [dep] returns)
  let syms := scope cert.root cert.libs
  let schedule := (cert.parsed.map (request syms base returns)).map Request.lower
  let sites := [ptr,ptr+8,ptr+16,got,jump,igot]
  ensure (schedule.length == 6) "unexpected number of relocation sites"
  for ops in [schedule,schedule.reverse] do
    let mem := ops.foldl (step [] 0) cert.root.mem
    ensure (sites.map (Elf.peek 8 mem) == [a,b,c,d,e,f]) "IFUNC values differ from glibc"
  let calls := cert.parsed.filterMap fun r =>
    match dispatch syms base r.target with
    | some ⟨.invoke _,_⟩ => some r.site
    | _ => none
  let expected := if indirect == 1 then [ptr,ptr+8,got,jump,igot] else [igot]
  ensure (calls.mergeSort (· ≤ ·) == expected.mergeSort (· ≤ ·)) "wrong resolver call sites"
  for mutation in ["target","symbol","overlap","count","version"] do
    let bad ← IO.FS.readBinFile (client ++ "." ++ mutation)
    match Ifunc.certify {source with bytes := bad} [dep] returns with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError s!"accepted IFUNC corruption {mutation}")
