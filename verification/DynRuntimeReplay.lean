import IndexedList
import DynKernelGroup
import DynRuntimeTls
import DynLifetimeRuntime
open Relr Relr.Dynamic Relr.Dynamic.Runtime Relr.Dynamic.Mixed

private def bytesOf (name : String) := name.toUTF8.data.toList.map UInt8.toNat

private def one (root : Image) (name : String) (kind : Nat) : Except String Nat := do
  let rs ← records root
  let [r] := rs.filter fun r => r.kind == kind &&
    (root.raw[r.index]?.map DynSym.name) == some (bytesOf name)
    | throw s!"expected exactly one relocation for {name}"
  return root.src.bias+r.offset

private def implementation (o : Image) (n : Nat) : Except String Nat := do
  let [s] := o.raw.filter (fun s => s.name == bytesOf s!"choose{n}")
    | throw "missing resolver"
  let some off := Mapping.mapRange o.dir.ss o.src.bytes.size s.value 28
    | throw "missing implementation"
  let u := Elf.number o.src.bytes
  if !(s.info == 26 && u off 8 == 0xc300000001058d48 &&
      u (off+8) 7 == 0xfffffff9158d48 && u (off+15) 3 == 0x0d8d48 &&
      s.value+22+u (off+18) 4 == 2^32 && u (off+22) 1 == 0xb8 &&
      u (off+23) 4 == n && u (off+27) 1 == 0xc3) then throw "invalid resolver body"
  return o.src.bias+s.value+8

private def checkTrace (exe p1 p2 leaf trace : ByteArray) (mode : Policy) : Except String Unit := do
  if trace.size != 296 then throw "wrong trace size"
  let u := fun i => Elf.number trace (8*i) 8
  let e ← image ⟨exe,0,some [1]⟩
  let a ← image ⟨p1,u 7,none⟩
  let b ← image ⟨p2,u 22,none⟩
  let l ← image ⟨leaf,u 34,none⟩
  if !([a,b,l].all (fun o => o.src.bias > 0 && o.src.bias % 4096 == 0) &&
      u 0 % 8 == 0 && a.dir.needed == [l.dir.soname] && b.dir.needed == [l.dir.soname] &&
      e.dir.needed.length == 2 && e.dir.needed.contains a.dir.soname &&
      e.dir.needed.contains b.dir.soname) then throw "unexpected layout"
  let tp := u 0
  let targets := [← implementation a 1,← implementation b 2]
  let answers := fun (_ : Nat) r => if targets.contains (r+8) then r+8 else 0
  let place := fun name => let i := e.dir.needed.idxOf name; some (i+1,16*(i+1))
  let cfg : Config := ⟨mode,false,answers,tp,place,0⟩
  let g ← check cfg e [l,b,a]
  if g.names != [e.dir.soname] ++ e.dir.needed ++ [l.dir.soname] ||
      g.batches.flatten.length != 15 then throw "incomplete diamond"
  let tls := Tls.initialMemory (fun _ => 0) (← g.blocks)
  let initial := g.mem []
  let items ← lifetimePlan g [] true
  let some hooks := items.getLast? | throw "empty schedule"
  if hooks.node != node e then throw "main scheduled before dependencies"
  let [ctor] := hooks.hooks.init | throw "expected one constructor"
  let [dtor] := hooks.hooks.fini | throw "expected one destructor"
  let s1 ← one e "choose1" 7
  let s2 ← one e "choose2" 7
  let calls := if e.dir.needed.head? == some a.dir.soname then [s2,s1] else [s1,s2]
  let events := (calls ++ calls.reverse).map fun s => Call.mk s answers
  if !Kernel.accept g.os then throw "mixed mappings overlap or overflow"
  let vm := Kernel.project g.os (Kernel.plan g.os).reverse (fun _ => none)
  let final := loaded vm g.batches.flatten (if cfg.policy == .noCache then [] else events)
  let mut leafBias := 0
  let mut pointers := []
  let mut expected := [tp,ctor,dtor,1]
  for (i,d) in [a,b].indexed do
    let n := i+1
    let site ← one e s!"choose{n}" 7
    let cp ← one e s!"item{n}" 5
    let t ← one e s!"tls{n}" 18
    let addr := Tls.ie tp (Elf.peek 8 final t)
    pointers := pointers ++ [Elf.peek 8 tls (addr+8)]
    let after := g.mem (events.take (if calls.head? == some site then 1 else 2))
    let target ← implementation d n
    let some cell := g.batches.flatten.find? (fun c => c.site == site)
      | throw "missing jump slot"
    let actual ← match cell.action with
      | .jump _ (some p) => pure (p.value answers site)
      | .data _ => pure (Elf.peek 8 initial site)
      | _ => throw "missing jump target"
    if target != actual then throw "resolver target disagrees with selected plan"
    let shared := Elf.peek 8 final (cp+8)
    leafBias := Elf.peek 8 final (shared+8)
    let withinDso := Elf.peek 8 final (cp+16)
    expected := expected ++ [site,Elf.peek 8 initial site,target,d.src.bias,
      Elf.peek 8 after site,cp,Elf.peek 8 final cp,shared,Elf.peek 8 final shared,
      withinDso,Elf.peek 8 final withinDso,addr,Elf.peek 8 tls addr,n,Elf.peek 8 final site]
  let observed := (List.range 37).map u
  expected := expected ++ [leafBias] ++ pointers
  if observed != expected then throw s!"expected {expected}, observed {observed}"

/-- Mutate files only after native execution. The wrong jump marker,
bad symbol index, wrong dynamic type and aliasing slots must all fail. -/
private def controls (exe a b l trace : ByteArray) : Except String Unit := do
  let e ← image ⟨exe,0,some [1]⟩
  let some t ← pltTable e.src e.dir | throw "expected PLT"
  let j := t.offset
  if t.size != 48 || Elf.number exe (j+16) 8 == 0 then throw "missing marked slots"
  let d ← image ⟨a,0,none⟩
  let some packed ← Elf.table a d.dir.ss d.dir.ts 36 35 37 8 | throw "expected packed relative"
  let bad := [exe.set! (j+16) (exe.get! (j+16) ^^^ 1),exe.set! (j+12) 255,
    exe.set! (j+8) 5,exe.set! (j+24) (exe.get! j)]
  for x in bad do
    if (checkTrace x a b l trace .lazy).toOption.isSome then throw "accepted broken PLT"
  let malformed := a.set! packed.offset (a.get! packed.offset ||| 1)
  if (checkTrace exe malformed b l trace .lazy).toOption.isSome then throw "accepted invalid RELR"
  if (checkTrace exe a b b trace .lazy).toOption.isSome then throw "accepted duplicate DSO"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected test directory")
  let load := fun (file : String) => IO.FS.readBinFile s!"{dir}/{file}"
  let a ← load "p1.so"
  let b ← load "p2.so"
  let l ← load "leaf.so"
  for n in [1,2] do
    let exe ← load s!"consumer{n}"
    for (name,mode) in [("lazy",Policy.lazy),("now",.now),("uncached",.noCache)] do
      let trace ← load s!"consumer{n}.{name}"
      IO.ofExcept (checkTrace exe a b l trace mode)
      for other in [Policy.lazy,.now,.noCache] do
        if mode != other && (checkTrace exe a b l trace other).toOption.isSome then
          throw (IO.userError "undetected cache policy mismatch")
      if mode == .lazy then
        IO.ofExcept (controls exe a b l trace)
        for i in List.range 37 do
          let bad := trace.set! (8*i) (trace.get! (8*i) ^^^ 1)
          if (checkTrace exe a b l bad mode).toOption.isSome then
            throw (IO.userError s!"undetected trace mutation {i}")
  IO.println "Checked six versioned mixed diamonds, 74 trace mutations, 12 input controls and 12 cache policy controls"
