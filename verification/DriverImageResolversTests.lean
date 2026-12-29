import DriverImageResolvers
import SystemLinkCompareStatic

/-! Run with lean --run DriverImageResolversTests.lean /absolute/path/to/ld.bfd [gdb]
where ld.bfd points to bald-elf built with bald-elf-header-symbols/layout-dump.
Each invocation gets a fresh directory. Check both writer images against
the original selection, changing only the provider's ELF type in the
second link. -/
open LinkReference.Equivalence DriverPositiveExample DriverImageResolvers
open SystemLink.Meaning

namespace DriverImageResolversTests

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def indirect := LinkShared.second.set! (0x1c0 + 24 + 4) 0x1a

example : kinds indirect = some [0,10] := by decide +kernel
example : enabled [[0,0,0],[0,10]] = true := rfl
example : bounds (fun _ => none) (some (some 5)) = none := rfl
example : bounds (fun _ => some (64,24)) (some (some 5)) = some (64,88) := rfl

/-- Reconstruct input bases and the two-level selector from the same
layout dump. A partial pair of resolver tables is not an absent pair. -/
private def layout (dump : String) : Option Places := do
  let mut rows : Std.HashMap Nat (Nat × Nat) := {}
  let mut tables : Std.HashMap String Nat := {}
  let mut files := []
  let mut w : Places := {}
  for line in dump.splitOn "\n" do
    match line.splitOn "\t" with
    | ["section",id,_,_,_,_,size,addr,_,_] =>
      rows := rows.insert (← id.toNat?) (← addr.toNat?,← size.toNat?)
    | ["table",name,id] => tables := tables.insert name (← id.toNat?)
    | ["file",path,"named"] => files := files ++ [path]
    | ["input",i,_,_,_,_,_,room,off,_] =>
      guard (!files.isEmpty)
      let (addr,_) ← rows[← room.toNat?]?
      w := {w with base := w.base.insert (files.length-1,← i.toNat?) (addr + (← off.toNat?))}
    | ["name",name,value] => w := {w with edge := w.edge.insert name (← value.toNat?)}
    | "header"::_ | "image"::_ | [""] => pure ()
    | _ => none
  guard (files == ["a.o","b.o"] && w.base.size == 6)
  let rela := tables["startupRelocations"]?
  let sections ← match tables["resolverCode"]?, tables["resolverWords"]? with
    | some _,some _ => some (some rela)
    | none,none => if rela.isNone then some none else none
    | _,_ => none
  let range ← bounds (fun i => rows[i]?) sections
  return {w with startup := some range}

/-- Optional observation of the actual scan vector, selector input and
assignment result. The breakpoints are for the pinned dev build with
debug=2 on bald-elf, bald-layout-dyn-inputs, bald-layout-dyn-got and
bald-layout-assign-sections. A missed stop or truncated trace fails. -/
private def probe := r#"set follow-fork-mode child
set pagination off
set print elements 2
set print pretty off
break crates/bald-layout-dyn-inputs/src/inputs.rs:100
break crates/bald-layout-dyn-got/src/lib.rs:67
break crates/bald-layout-assign-sections/src/lib.rs:790
run
p has_ifuncs
p per_file_got.len
set $scanrows = per_file_got.buf.inner.ptr.pointer as *const bald_reloc_scan::ScanResult
p (*$scanrows).ifunc_targets.len
p (*$scanrows).canonical_ifuncs
p (*($scanrows + 1)).ifunc_targets.len
p (*($scanrows + 1)).canonical_ifuncs
continue
p iplt.keys.len
continue
p ifunc_sections
p rela_iplt_bounds
continue
"#

private def observed (text : String) (control : Bool) (w : Places) : Bool := Id.run do
  let values := (text.splitOn "\n").filterMap fun line =>
    if line.startsWith "$" then (line.splitOn " = ")[1]? else none
  let [flag,count,left,canon,right,other,keys,selector,interval] := values | return false
  let some (a,b) := w.startup | return false
  let n := if control then "1" else "0"
  let tag := fun (s : String) => if control then s.contains "::Some(" else s.endsWith "::None"
  return flag == toString control && count == "2" && left == n && tag canon &&
    right == "0" && other.endsWith "::None" && keys == n && tag selector &&
    interval == s!"({a}, {b})" && text.contains "exited normally"

private def check (exe : String) (gdb : Option String) (p : Selection) (control : Bool) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeBinFile (dir / "a.o") PC.first
    IO.FS.writeBinFile (dir / "b.o") (if control then indirect else LinkShared.second)
    let mut args := DriverFreshExits.argv.toArray
    if gdb.isSome then
      IO.FS.writeFile (dir / "probe") probe
      args := #["-nx","-batch","-iex","set auto-load off","-x","probe","--args",exe] ++ args
    let run ← IO.Process.output {
      cmd := gdb.getD exe, args, cwd := some dir,
      env := #[("BALD_CACHE",some "0"),("BALD_INTERNAL_TEST_LAYOUT_DUMP",some "layout")]}
    unless run.exitCode == 0 do throw (IO.userError run.stderr)
    let some w := layout (← IO.FS.readFile (dir / "layout")) | throw (IO.userError "bad layout")
    if gdb.isSome && !observed run.stdout control w then
      throw (IO.userError s!"unexpected native trace\n{run.stdout}\n{run.stderr}")
    let b ← IO.FS.readBinFile (dir / "out")
    let .ok startup := SystemLink.Compare.startup b | throw (IO.userError "bad directory")
    unless startup == w.startup do throw (IO.userError "layout disagrees with output")
    let .ok file := File.open b w.startup | throw (IO.userError "open failed")
    let c : Case := ⟨p.grown [],w,file⟩
    let codes := file.view.entries.map (·.code)
    unless codes == (if control then [37] else []) && c.resolvers == !control do
      throw (IO.userError s!"unexpected resolver verdict for {codes}")
    IO.println s!"startup {repr startup}, codes {codes}, resolvers {c.resolvers}"

def run (exe : String) (gdb : Option String) : IO Unit := do
  let .ok state := (DriverGnuDomain.inv.interpret DriverFreshExits.argv : CoreLink.Snapshot _).run PC.files
    | throw (IO.userError "command failed")
  let .ok p := (LinkReference.System.program state.job : CoreLink.Snapshot _).run PC.files
    | throw (IO.userError "selection failed")
  check exe gdb p false
  check exe gdb p true

end DriverImageResolversTests

def main (args : List String) : IO Unit := do
  match args with
  | [exe] => DriverImageResolversTests.run exe none
  | [exe,gdb] => DriverImageResolversTests.run exe (some gdb)
  | _ => throw (IO.userError "expected a path to ld.bfd and optionally gdb")
