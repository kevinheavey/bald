import LinkReferenceElf

/-! Exercise the real directory writer and reader at each independent
ELF escape threshold. Replicate zero-sized sections to avoid including
the cost of laying out thousands of inputs in the regression test. -/
namespace LinkReference.ExtendedOutput
open LinkObjects Relr.Elf

private def check (n count names : Nat) (extra : List Nat) : IO Unit := do
  let row : AllocSection := ⟨[120],true,3,0,64,0,1,none,.input false,0⟩
  let targets := [1,n,inputAbs] ++ extra
  let symbols : List Symbol := ⟨[],0,0,0,0,0⟩ ::
    targets.indexed.map fun (i,k) => ⟨[97+i],16,k,0,0,0⟩
  let t : OutputTables := ⟨List.replicate n row,symbols,1,64,[]⟩
  unless t.encodable do throw (IO.userError "unexpected table overflow")
  let head := elfHeader 0 0 0 t.shoff t.count
  let some b := Cell.pack (t.shoff + 64*t.count) (head ++ t.cells)
    | throw (IO.userError s!"invalid directory with {n} allocated rows")
  let f ← IO.ofExcept (Objects.readInfoAs 8 2 b)
  let words := f.sections.toList.filter fun s => s.kind == 18
  let more := if n < 0xff00 then 0 else 1
  unless number b 60 2 == count && number b 62 2 == names &&
      f.sections.size == n+4+more && Objects.sectionNames b == f.sections.size-1 &&
      words.length == more && f.symbols.toList.map (·.sect) == 0 :: targets do
    throw (IO.userError s!"incorrect directory with {n} allocated rows")
  -- Check the physical fields too. A writer and reader could otherwise
  -- agree on the same nonstandard escape value.
  let shoff := number b 40 8
  let total := n + 4 + more
  unless number b (shoff+32) 8 == (if count == 0 then total else 0) &&
      number b (shoff+40) 4 == (if names == 0xffff then total-1 else 0) do
    throw (IO.userError "invalid section-zero escape fields")
  let sym := number b (shoff + 64*(n+1) + 24) 8
  for (i,k) in (0 :: targets).indexed do
    let high := k != inputAbs && k ≥ 0xff00
    let raw := if high then 0xffff else if k == inputAbs then 0xfff1 else k
    unless number b (sym + 24*i + 6) 2 == raw do
      throw (IO.userError s!"invalid st_shndx on symbol {i}")
    if let [table] := words then
      unless table.link == n+1 && number b (table.start + 4*i) 4 == (if high then k else 0) do
        throw (IO.userError s!"invalid index word on symbol {i}")

end LinkReference.ExtendedOutput

open LinkReference.ExtendedOutput in
def main : IO Unit := do
  check (0xff00-5) 0xfeff 0xfefe []
  check (0xff00-4) 0 0xfeff []
  check (0xff00-3) 0 0xffff []
  check 0xfeff 0 0xffff []
  check 0xff00 0 0xffff []
  check 65537 0 0xffff [0xff02,0xfff1,0xfff2,0xffff,65536]
  IO.println "Extended ELF output counts, names and symbol indices passed"
