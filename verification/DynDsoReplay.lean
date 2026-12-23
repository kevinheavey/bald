import IndexedList
import DynDsoPolicy
open Relr Relr.Dynamic Dso Select Flow.Input

private def readLib (b : ByteArray) (archive : Bool) : Except String Lib := do
  let img ← Mixed.image ⟨b,0,none⟩
  let ss ← sections b false
  let nobits := fun i => (img.raw[i]?).any fun r => (ss[r.shndx]?).any (·.kind == 8)
  let weak := fun i => (img.raw[i]?).any fun r => r.info/16 == 2
  let common := fun i => (img.raw[i]?).any fun r => r.shndx == 0xfff2
  return ⟨library img 0 true,archive,false,weak,nobits,common⟩

private def yn (x : Bool) := if x then 1 else 0
private def x := string "x"
private def header := string "__ehdr_start"
private def lost := string "lost"

private def probe (ds : List Lib) (lines : Array String) : IO Nat := do
  let defs := [Def.missing,.weak,.deferred,.section 2,.common,.linker,.absolute,.discarded,
               .dynamic none,.dynamic (some 0)]
  let mut count := 0
  for k in defs do
    for b in [:256] do
      let bit := b.testBit
      let libs := ds.map fun d => {d with archive := bit 2}
      let file := if bit 6 then [] else [0,0,if bit 4 then 6 else 1]
      let ord : Dso.Order := ⟨file,if bit 7 then [] else [if bit 5 then 5 else 1]⟩
      let archive := archiveDemand ord libs x (bit 1) k
      let regular := (request (bit 0) (bit 3) libs x k).2
      let sched := scheduled libs [x,x] (bit 0) (fun _ => bit 3) (fun _ => k)
      let ok := fun n => satisfies (if bit 7 then ds else []) n (bit 6 && n == header)
        (if n == lost then .missing else k)
      let missing := (report ok false [x,lost,x,header]).2
      let text := String.join (missing.map fun n => if n == x then "1" else if n == lost then "2" else "3")
      let found := answered ord [x,x] (bit 0) (fun _ => bit 3) (fun _ => k)
      let expected := s!"{yn archive} {yn regular} {sched.length} {found.map Prod.fst} {text}"
      unless lines[count]? == some expected do
        throw (IO.userError s!"policy {count} {repr k} {b}: {lines[count]?} vs {expected}")
      count := count+1
  for name in ["x","weak","bss","zero","tls","function","ifunc","missing"] do
    let n := string name
    for b in [:32] do
      let libs := ds.map fun d => {d with checked := b.testBit 2}
      let k := if b.testBit 3 then Def.dynamic (some 0) else .common
      let common := yn (commonDemand libs n (b%4 == 0) k)
      let pin := (prior (if b.testBit 4 then [n] else []) n k).isSome
      let expected := s!"{common} {common} {yn pin}"
      unless lines[count]? == some expected do
        throw (IO.userError s!"COMMON {count} {name} {b}: {lines[count]?} vs {expected}")
      count := count+1
  for name in ["x","weak"] do
    let n := string name
    for b in [:512] do
      let bit := b.testBit
      let [d] := ds | throw (IO.userError "one provider expected")
      let d := {d with archive := bit 4}
      let some sym := Select.definition d.lib n | throw (IO.userError "missing export")
      let f : Flags := ⟨bit 0,bit 1,bit 2,bit 3,false⟩
      let response := [none,some 0,some 1].map (fun p => toString (yn (answers f p (bit 5) d sym)))
      unless lines[count]? == some (String.join response) do
        throw (IO.userError s!"answers {name} {b} {lines[count]?} {response}")
      count := count+1
      let before := if bit 8 then none else some 2
      let events := [Event.demand false,.demand true,.strong,.weak,.script,.common]
      let init : State := ⟨{f with diagnostic := bit 7},bit 4,bit 5⟩
      for e in events do
        let (s,rest) := advance before (bit 6) (bit 6 && displaces d sym) init [(2,e)]
        let flags := [s.flags.regular,s.flags.archive,s.flags.dso,s.flags.common,s.flags.diagnostic,
                      s.available,s.strong]
        let word := flags.foldl (fun v t => 2*v+yn t) 0
        let expected := s!"{1-rest.length} {word}"
        unless lines[count]? == some expected do
          throw (IO.userError s!"events {count} {name} {b}: {lines[count]?} vs {expected}")
        count := count+1
  for mask in [:256] do
    let bit := mask.testBit
    let names := (([x,header,lost].indexed.filter (fun e => bit e.1)).map Prod.snd)
    let definition := fun n => if n == x then Def.dynamic (some 0) else
      if n == header then .linker else .missing
    let (early,late,accepted,_) := checkNames (bit 3) (bit 4 || bit 5) (bit 7) ds
      (if bit 6 then ds else []) definition names
    let expected := s!"{early.length} {yn late} {yn accepted}"
    unless lines[count]? == some expected do
      throw (IO.userError s!"required {mask}: {lines[count]?} vs {expected}")
    count := count+1
  return count

private def links (dir : String) : IO Unit := do
  let provider ← IO.FS.readBinFile (dir++"/x.so")
  let ar ← IO.FS.readBinFile (dir++"/lib.a")
  let [index,member] ← IO.ofExcept (Archive.members ar (ar.size/60+1) 8)
    | throw (IO.userError "bad archive")
  unless (ar.extract 0 8).data == "!<arch>\n".toUTF8.data && index.name == "/" &&
      member.name == "x.so/" && member.bytes.data == provider.data do
    throw (IO.userError "unexpected archive payload")
  let mut count := 0
  let mut kept := 0
  let mut edited := 0
  for lld in [false,true] do
    for archive in (if lld then [false] else [false,true]) do
      let lib ← IO.ofExcept (readLib (if archive then member.bytes else provider) archive)
      for force in [:(if lld then 2 else 3)] do
        for i in [:5] do
          let obj ← IO.FS.readBinFile s!"{dir}/client{i}.o"
          let syms ← IO.ofExcept (Archive.symbols obj true)
          let k := syms.lookup x
          for after in [false,true] do
            let path := s!"{dir}/out-{yn lld}-{yn archive}-{force}-{i}-{yn after}.so"
            let b ← IO.FS.readBinFile path
            let dyn ← IO.ofExcept (readDir b)
            let state := initial lib x k lld (force != 0) after
            let chosen := firstAnswer state.flags none (fun _ => false) x [lib]
            let need := chosen.toList.map (fun d => d.lib.soname)
            unless dyn.needed == need do
              throw (IO.userError s!"bad NEEDED {path}: {dyn.needed} vs {need}")
            let other := if need.isEmpty then [lib.lib.soname] else []
            if dyn.needed == other then throw (IO.userError "accepted inverted dependency")
            if !need.isEmpty then
              let ss ← IO.ofExcept (sections b false)
              let tab ← IO.ofExcept (find ss ".dynamic" 6)
              let names ← IO.ofExcept (find ss ".dynstr" 3)
              let some j := (List.range (tab.size/16)).find? (fun j =>
                Elf.number b (tab.off+j*16) 8 == 1) | throw (IO.userError "no DT_NEEDED entry")
              let p := names.off + Elf.number b (tab.off+j*16+8) 8
              let changed ← IO.ofExcept (readDir (b.set! p (b[p]! ^^^ 1)))
              if changed.needed == need then throw (IO.userError "accepted SONAME edit")
              edited := edited+1
            kept := kept+need.length
            count := count+1
  unless count == 80 && kept == 44 && edited == kept do
    throw (IO.userError s!"unexpected CLI coverage {count} {kept} {edited}")
  IO.println s!"DSO precedence: {count} links, {kept} dependencies, {edited} changed names rejected"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing directory")
  let lib ← IO.ofExcept (readLib (← IO.FS.readBinFile (dir++"/source.so")) false)
  let rows := ((← IO.FS.readFile (dir++"/results")).trimAscii.toString.splitOn "\n").toArray
  let count ← probe [lib] rows
  unless count == rows.size && count == 10240 do throw (IO.userError "policy count")
  IO.println s!"DSO policy: {count} Rust demand, diagnostic and COMMON cases"
  links dir
