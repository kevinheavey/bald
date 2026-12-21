import IndexedList
import DynDirectory
import DynHash
import DynVersion

open Relr Relr.Dynamic

private def name (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def replay (b : ByteArray) (gnu : Bool) : Except String Unit := do
  let d ← readDir b
  let (count,_) ← HashIndex.decode b d.ss d.ts
  let syms ← readSymbols b d count
  let v ← versions b d.ss d.ts d.strs count
  let t ← VersionTable.pool b d.ss d.ts d.strs count
  let defs := t.aliases.map fun a => (a.index,a.name,a.weak,a.parents)
  Elf.need (defs == [
    (2,name "A",false,[]),
    (3,name "B",false,if gnu then [name "A"] else []),
    (4,name "C",false,if gnu then [name "A",name "B"] else []),
    (5,name "EMPTY",gnu,[])]) "version flags or parent order"
  let [i] := v.hiddenGlobals | throw "missing hidden global"
  Elf.need (syms[i]?.map DynSym.name == some (name "bar")) "wrong hidden global"
  let rows := syms.indexed.filterMap fun (j,s) =>
    if s.name == name "foo" then v.entries[j]?.join else none
  Elf.need (rows.length == 2 && rows.contains ⟨name "A",true,none⟩ &&
    rows.contains ⟨name "B",false,none⟩) "wrong versions for foo"

def main (args : List String) : IO Unit := do
  let lld::gnu::bfd::more := args | throw (IO.userError "expected LLD, GNU and BFD files")
  let others ← match more with
    | [] => pure []
    | [ll,lg] => pure [(ll,false),(lg,true)]
    | _ => throw (IO.userError "expected an LLD and a GNU reference")
  for (path,mode) in [(lld,false),(gnu,true),(bfd,true)] ++ others do
    IO.ofExcept (replay (← IO.FS.readBinFile path) mode)
