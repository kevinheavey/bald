import IndexedList
import LinkPrefilter
import LinkDiscovery

open LinkPrefilter LinkPlan LinkObjects Relr.Elf Relr.Elf.Objects

private structure UnitInfo where
  path : String
  key : String
  bytes : ByteArray
  object : LinkResolve.Object
  recorded : Bool

private structure Frame where
  dir : String
  source : Source
  layout : Layout
  forwarded : Bool
  units : List UnitInfo
  paths : List String

private def frame (dir : System.FilePath) (args : List String) (path : String) : IO Frame := do
  let v ← snapshot dir args
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let inputs ← IO.ofExcept (v.inputs cmd)
  let job ← IO.ofExcept inputs.read
  let file ← IO.FS.readBinFile path
  let (out,jump) ← match audit job [] file with
    | .ok out => pure (out,false)
    | .error _ => do pure (← IO.ofExcept (forward job file),true)
  let i := job.source.input
  let regular := i.regular.drop (job.options.extra .certificate).length
  let mut units := []
  for (p,o,b) in cmd.regular.zip (regular.zip inputs.regular) do
    units := UnitInfo.mk p p b o true :: units
  if let some archive := cmd.archive then
    let name ← IO.ofExcept (LinkDiscovery.catalog v cmd i)
    let active := LinkResolve.select i
    for (o,b) in i.archive.zip inputs.archive do
      units := UnitInfo.mk archive (name o) b o (active.contains o) :: units
  unless units.length == regular.length + i.archive.length do
    throw (IO.userError "missing prefilter source")
  return ⟨dir.toString,job.source,out.layout,jump,units.reverse,cmd.regular ++ cmd.archive.toList⟩

private structure Report where
  entries : List (String × Bool) := []
  tables : List String := []
  users : List String := []
  placed : Nat := 0

private def flag (s : String) : IO Bool := do
  if s == "0" then return false
  if s == "1" then return true
  throw (IO.userError "invalid cache predicate input")

private def query (exe : String) (old now : Frame) (keys : List Nat) : IO Report := do
  let mut spellings := []
  for u in now.units do
    let f ← IO.ofExcept (readInfoAs 8 1 u.bytes)
    spellings := f.symbols.toList.map Symbol.name ++ spellings
  let mut wanted := []
  for k in keys.eraseDups do
    let some raw := spellings.find? (fun bytes => key bytes == k)
      | throw (IO.userError "missing movement spelling")
    wanted := String.intercalate "." (raw.map toString) :: wanted
  let r ← IO.Process.output {
    cmd := exe,
    args := (["--query-shelf"] ++ wanted ++ ["--"] ++ old.paths).toArray,
    cwd := some old.dir, env := #[("RAYON_NUM_THREADS",some "1")] }
  unless r.exitCode == 0 do throw (IO.userError r.stderr)
  let mut report : Report := {}
  for line in r.stdout.trimAscii.toString.splitOn "\n" do
    match line.splitOn " " with
    | ["entry",k,empty,hit,placed] =>
      let bypass ← flag placed
      let yes := Mir.named (← flag empty) (← flag hit) bypass
      report := {report with entries := (k,yes) :: report.entries, placed := report.placed + bypass.toNat}
    | ["table",k] => report := {report with tables := k :: report.tables}
    | ["user",k] => report := {report with users := k :: report.users}
    | _ => throw (IO.userError s!"bad prefilter report {line}")
  return {report with tables := report.tables.reverse, users := report.users.reverse}

private def record (report : Report) (u : UnitInfo) : Evidence :=
  let members := report.entries.filterMap fun (k,b) =>
    if k.startsWith (u.path ++ "(") && k.endsWith ")" then some b else none
  ⟨false,(report.entries.lookup u.path).getD false,members⟩

private structure Stats where
  edits : Nat := 0
  pruned : Nat := 0
  placed : Nat := 0
  archives : Nat := 0
  unchanged : Nat := 0
  controls : Nat := 0

private def replay (exe : String) (old now : Frame) (s : Stats) : IO Stats := do
  let force := if old.forwarded || now.forwarded then [Forward.name] else []
  let e : LinkClosure.Edit := ⟨old.source,old.layout,now.source,now.layout,force⟩
  let keys := queries e []
  let report ← query exe old now keys
  let previous := old.units.filter UnitInfo.recorded
  let active := previous.filter fun u => (record report u).keep
  let mentions := fun u => (LinkClosure.names u.object).any (keys.contains ·)
  unless active.map UnitInfo.key == report.tables &&
      (previous.filter mentions).map UnitInfo.key == report.users do
    throw (IO.userError s!"cache mismatch {old.dir}, {report.tables}, {report.users}")
  let mut rows : List Evidence := []
  let mut ids := []
  let mut unchanged := 0
  for (i,u) in now.units.indexed do
    let cached := previous.any fun p => p.key == u.key && p.bytes.data == u.bytes.data
    let row := {record report u with direct := !cached}
    rows := row :: rows
    if (if cached then report.users.contains u.key else mentions u) then
      ids := i :: ids
      if cached then unchanged := unchanged + 1
  let ordered := rows.reverse
  let row := fun i => (ordered[i]?).getD ⟨false,false,[]⟩
  let os := now.units.map UnitInfo.object
  unless LinkClosure.indexed e os && LinkPrefilter.covered os (LinkClosure.requested e) row &&
      ids.reverse == narrowed os keys row && LinkClosure.check e os ids.reverse do
    throw (IO.userError s!"incomplete cache lookup {now.dir}")
  for i in ids do
    let broken := fun n => if i == n then Evidence.mk false false [] else row n
    if LinkPrefilter.covered os (LinkClosure.requested e) broken then
      throw (IO.userError "undetected prefilter omission")
  return ⟨s.edits+1,s.pruned + previous.length - active.length,s.placed + report.placed,
    s.archives + (old.source.input.archive != []).toNat,s.unchanged + unchanged,s.controls + ids.length⟩

private def pins (exe : String) : IO Unit := do
  let r ← IO.Process.output {cmd := exe, args := #["--query-pins"]}
  let choices := fun n => [none, some (Mir.Pin.mk n 32 false), some (Mir.Pin.mk n 32 true)]
  let mut expected := []
  for old in choices 10 do
    for alias in choices 20 do
      for goes in [false,true] do
        for fresh in [false,true] do
          let (addr,retired) := Mir.publish old alias goes fresh 30
          let (atOld,room) := retired.getD (0,0)
          expected := s!"{addr} {atOld} {room}" :: expected
  unless r.exitCode == 0 && r.stdout.trimAscii.toString.splitOn "\n" == expected.reverse do
    throw (IO.userError "native public address or retirement differs")
  IO.println s!"Matched {expected.length} production pinned-entry decisions."

def main (args : List String) : IO Unit := do
  let [exe] := args | throw (IO.userError "expected probe")
  pins exe
  let input ← IO.getStdin
  let mut previous := none
  let mut stats : Stats := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let route :: path :: _ :: dir :: argv := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "bad manifest")
    if route == "rejected" then continue
    let now ← frame dir argv path
    if let some old := previous then stats ← replay exe old now stats
    previous := some now
  unless stats.pruned > 0 && stats.placed > 0 && stats.archives > 0 && stats.unchanged > 0 do
    throw (IO.userError "prefilter coverage missing")
  IO.println s!"Checked {stats.edits} previous-cache queries ({stats.archives} archives), {stats.pruned} pruned tables, {stats.placed} placed entries, {stats.unchanged} unchanged users, {stats.controls} omission controls."
