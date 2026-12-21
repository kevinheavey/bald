import IndexedList
import DynLazyGroup

/-! Compare the native x86-64 PLT slot bytes with startup and every
call prefix. Check the direct, non-CET stub format used in the fixture. -/
open Relr Relr.Dynamic Relr.Dynamic.Lazy

private def rip (m : Store.File) (next : Nat) : Nat :=
  let n := Elf.peek 4 m (next - 4)
  if n < 2^31 then next+n else next+n-2^32

private def classic (o : Dso) (got i : Nat) (r : Request) : Bool :=
  let m := o.mem
  let entry := Elf.peek 8 m r.site
  let common := rip m (entry+10)
  entry ≥ 6 && Elf.peek 2 m (entry-6) == 0x25ff && rip m entry == r.site &&
    m entry == 0x68 && Elf.peek 4 m (entry+1) == i &&
    m (entry+5) == 0xe9 && Elf.peek 2 m common == 0x35ff &&
    rip m (common+6) == got+8 && Elf.peek 2 m (common+6) == 0x25ff &&
    rip m (common+12) == got+16

private def replay (path : System.FilePath) : IO Unit := do
  let some dir := path.parent | throw (IO.userError "missing directory")
  let label :: bases :: trace := (← IO.FS.lines path).toList
    | throw (IO.userError "missing trace")
  let policy : Policy := { now := label.endsWith "runtime" }
  let root ← IO.FS.readBinFile (dir / "bald_lazy_root.so")
  let dep ← IO.FS.readBinFile (dir / "bald_lazy_lib.so")
  if label == "relro" then
    let alt ← IO.FS.readBinFile (dir / "overlap")
    match Lazy.verify ⟨alt,0,none⟩ [⟨dep,0,none⟩] policy with
    | .error "lazy jump slot overlaps GNU_RELRO" => pure ()
    | _ => throw (IO.userError "expected RELRO to exclude a lazy slot")
    let _ ← IO.ofExcept (Lazy.verify ⟨alt,0,none⟩ [⟨dep,0,none⟩] {policy with now := true})
    let part ← IO.FS.readBinFile (dir / "partial")
    let _ ← IO.ofExcept (Lazy.verify ⟨part,0,none⟩ [⟨dep,0,none⟩] policy)
  if bases == "reject" || bases == "version" then
    match Lazy.verify ⟨root,0,none⟩ [⟨dep,0,none⟩] policy with
    | .error why =>
      let expected := if bases == "version" then "missing provider version" else "unresolved eager symbol"
      unless why == expected do throw (IO.userError s!"{label} expected {expected}, got {why}")
      return ()
    | _ => throw (IO.userError s!"{label}: missed eager lookup error")
  let some [a,b,pointer] := (bases.splitOn " ").mapM String.toNat?
    | throw (IO.userError bases)
  let g ← IO.ofExcept (Lazy.verify ⟨root,a,none⟩ [⟨dep,b,none⟩] policy)
  let symbols := scopeOf g.objects
  let o := g.main
  let some got := o.dir.ts.lookup 3 | throw (IO.userError "missing PLTGOT")
  let jumps := o.rs.filter fun r => match r.expr with | .jump _ => true | _ => false
  unless jumps.length == 2 && jumps.indexed.all (fun (i,r) =>
    r.site == got + 24 + 8*i && classic o got i r) do
    throw (IO.userError "bad PLT stub, relocation ordinal or resolver target")
  let mut st := start policy symbols o
  let [fixed] := o.rs.filter (fun r => match r.expr with | .absolute _ _ => true | _ => false)
    | throw (IO.userError "expected one eager data pointer")
  let expected := if label == "missing" then ["0","1","1","2"]
    else if label == "reverse" then ["0","2","2","1","2"] else ["0","1","1","2","1"]
  unless (trace.map fun row => (row.splitOn " ").head!) == expected do
    throw (IO.userError s!"incomplete call trace {label}")
  for line in trace do
    let index :: words := line.splitOn " " | throw (IO.userError line)
    if index != "0" then
      let some i := index.toNat? | throw (IO.userError index)
      let some r := jumps[i-1]? | throw (IO.userError index)
      let (addr,next) := invoke policy symbols o st r
      if addr.isNone then
        unless words == ["missing"] do throw (IO.userError s!"{label} missing lookup")
        continue
      st := next
    unless Elf.peek 8 st.mem fixed.site == pointer do
      throw (IO.userError s!"{label} changed non-PLT pointer")
    let actual := jumps.map fun r => toString (Elf.peek 8 st.mem r.site)
    unless actual == words do
      throw (IO.userError s!"{label} after call {index}: got {actual}, expected {words}")

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected lazy histories")
  paths.forM fun p => replay p
