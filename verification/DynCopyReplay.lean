import DynCopy

open Relr Relr.Dynamic

private def observe (exe provider live : ByteArray) (len : Nat) : IO Unit := do
  let ⟨first,_⟩ ← IO.ofExcept (Copy.verify exe ⟨provider,0,none⟩)
  let bias := Elf.number live 8 8 - first.src.addr
  let ⟨p,_⟩ ← IO.ofExcept (Copy.verify exe ⟨provider,bias,none⟩)
  unless p.src.addr == Elf.number live 8 8 && bias > 0 && p.src.addr != p.dst.addr &&
      p.dst.addr == Elf.number live 0 8 && p.capacity == 24 && p.supplied == len &&
      p.src.versionName == some ("CURRENT".toUTF8.data.toList.map UInt8.toNat) do
    throw (IO.userError "unexpected source, destination, version or size")
  let ops := p.lib.rs.map Request.lower
  unless p.lib.rs.any (fun r => r.site == p.src.addr-bias && match r.expr with
      | .absolute ref 0 => ref == p.src
      | _ => false) do
    throw (IO.userError "fixture lost the embedded reference")
  for schedule in [ops,ops.reverse] do
    unless Elf.peek 8 (p.loaded schedule) p.got == Elf.number live 0 8 &&
        live.size == p.capacity+16 && Store.read (p.result schedule) p.dst.addr p.capacity ==
          Store.read (Elf.bytes live) 16 p.capacity do
      throw (IO.userError s!"COPY differs from the native loader for size {len}")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing COPY fixture directory")
  let read := fun name => IO.FS.readBinFile (System.FilePath.mk dir / name)
  let exe ← read "consumer"
  for n in [1,7,8,9,17,23,24,25,40] do
    observe exe (← read s!"provider-{n}") (← read s!"observed-{n}") n
  let src : Source := ⟨← read "provider-24",0,none⟩
  for label in ["kind","site","addend","symbol","extent","version"] do
    let bad ← read label
    if (Copy.verify bad src).toOption.isSome then
      throw (IO.userError s!"unexpected COPY acceptance for {label}")
