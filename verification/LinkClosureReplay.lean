import LinkClosure
import LinkSnapshot

open LinkClosure LinkPlan LinkLayout LinkObjects Relr.Elf Relr.Elf.Objects

namespace LinkClosure
open LinkResolve Relr.Store

/-- Check the actual final whole objects, regardless of how many retries,
promotions or reverse lookups produced them. A skipped site must exist
in the prior source, yield the same physical field, and stay clear of
entries that could have been forwarded. No output bytes enter this test. -/
def coversFields (e : Edit) (whole : List Nat) : Bool :=
  (liveSites e.next).all fun a => decide (owner a ∈ whole ∨
    (a ∈ liveSites e.prior ∧
      place e.after (oracle e.next.input) a = place e.before (oracle e.prior.input) a ∧
      ∀ k ∈ a.key.toList, k ∉ e.force))

def skipFields (e : Edit) (whole : List Nat) (f : Field) :=
  decide (f ∈ omitted e whole)

/-- Coverage at the endpoint suffices even if no round asked for a
particular moved name. This replaces the exhaustive-request premise
when the final whole set and both placements can be recovered. -/
theorem covered_repair {e : Edit} {whole : List Nat} {old now : Image}
    (prior : Prior e old) (current : Valid now) (covers : coversFields e whole) :
    let selected := writes (skipFields e whole) now.fields
    LinkRepair.repairs old now.size now.fields =
      some ⟨now.size,now.fields,queue old.bytes selected⟩ ∧
    ∀ f ∈ now.fields, read (queue old.bytes selected) f.file f.width =
      read now.bytes f.file f.width := by
  intro _selected
  have safe : ∀ f ∈ now.fields, skipFields e whole f → Holds old.bytes f := by
    intro f _ yes
    apply prior.valid.2
    obtain ⟨a,selected,rfl⟩ := List.mem_map.mp (of_decide_eq_true yes)
    obtain ⟨mem,left⟩ := List.mem_filter.mp selected
    have absent : owner a ∉ whole := by simpa using left
    obtain ⟨prev,same,free⟩ := (of_decide_eq_true (List.all_eq_true.mp covers a mem)).resolve_left absent
    rw [same]
    exact prior.includes a prev free
  constructor
  · rw [LinkRepair.repairs_eq,repair,publish,if_pos current.1]
    have same := full_bytes _ current.1.2 safe
    have minimal := full_bytes (keep := reuse old) old.bytes current.1.2
      (fun _ _ h => (of_decide_eq_true h).2)
    change some _ = some (Image.mk _ _ (queue _ (writes _ _)))
    rw [same,minimal]
  · intro f mem
    exact (selective _ _ current.1.2 safe f mem).trans (current.2 f mem).symm

end LinkClosure

private structure Frame where
  source : Source
  out : Output
  physical : Image
  forwarded : Bool
  objects : List LinkResolve.Object
  files : List ByteArray

private def frame (dir : System.FilePath) (args : List String) (path : String) : IO Frame := do
  let invocation ← snapshot dir args
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let inputs ← IO.ofExcept (invocation.inputs cmd)
  let job ← IO.ofExcept inputs.read
  let file ← IO.FS.readBinFile path
  -- Exclude the synthetic command-line definition from the file indices.
  let regular := job.source.input.regular.drop job.setting.toList.length
  let objects := regular ++ job.source.input.archive
  let files := inputs.regular ++ inputs.archive
  match audit job [] file with
  | .ok out => return ⟨job.source,out,out.image,false,objects,files⟩
  | .error err =>
    match forward job file with
    | .ok out =>
      let some w := Forward.inferThunk job out.layout file | throw (IO.userError "missing entry")
      return ⟨job.source,out,Forward.physical job out.layout file w,true,objects,files⟩
    | .error why => throw (IO.userError s!"{path}: {err}, {why}")

private def clients (probe : String) (work : System.FilePath) (files : List ByteArray)
    (keys : List Nat) : IO (List Nat) := do
  let mut paths := []
  let mut spellings := []
  for (i,b) in files.enum do
    let path := work / toString i
    IO.FS.writeBinFile path b
    paths := path.toString :: paths
    let f ← IO.ofExcept (readInfoAs 8 1 b)
    spellings := f.symbols.toList.map Symbol.name ++ spellings
  let mut wanted := []
  for k in keys.eraseDups do
    let some bytes := spellings.find? (fun bs => key bs == k)
      | throw (IO.userError "no spelling for motion request")
    wanted := String.intercalate "." (bytes.map toString) :: wanted
  let report ← IO.Process.output { cmd := probe, args := (wanted ++ ["--"] ++ paths.reverse).toArray,
                                    env := #[("RAYON_NUM_THREADS",some "1")] }
  unless report.exitCode == 0 do throw (IO.userError report.stderr)
  let lines := (report.stdout.splitOn "\n").filter (· != "")
  lines.mapM fun s => IO.ofExcept (match s.toNat? with
    | none => .error "invalid index in movement report"
    | some n => .ok n)

private structure Stats where
  edits : Nat := 0
  moves : Nat := 0
  users : Nat := 0
  skipped : Nat := 0
  stale : Nat := 0

private def replay (probe : String) (work : System.FilePath) (old now : Frame) (s : Stats) : IO Stats := do
  let force := if old.forwarded || now.forwarded then [Forward.name] else []
  let e : Edit := ⟨old.source,old.out.layout,now.source,now.out.layout,force⟩
  let keys := requested e
  let users ← clients probe work now.files keys
  unless check e now.objects users do throw (IO.userError "incomplete movement index")
  let changed := now.files.enum.filterMap fun (i,b) =>
    if (old.files[i]?).map ByteArray.data == some b.data then none else some i
  let size := now.out.image.size
  let rev : Revision := ⟨now.source,e.after,size,e.after,size,true,[]⟩
  let state : State := ⟨old.out,update old.source []⟩
  let some _ := LinkBindingRepair.patchMir state rev
    | throw (IO.userError "mirrored repair refused a direct layout")
  let some _ := LinkRepair.repairs old.physical now.physical.size now.physical.fields
    | throw (IO.userError "physical field repair refused")
  if check e now.objects (users ++ [now.files.length]) then
    throw (IO.userError "spurious user accepted")
  let mut stale := s.stale
  for idx in users do
    let missing := users.erase idx
    if check e now.objects missing then throw (IO.userError "missing user accepted")
    let missed := omitted e (adopt e changed missing)
    if missed.any (fun f => decide (¬Holds old.physical.bytes f) && now.physical.fields.contains f) then
      if coversFields e (adopt e changed missing) then throw (IO.userError "accepted a stale omission")
      stale := stale + 1
  unless coversFields e (adopt e changed users) do throw (IO.userError "missing movement coverage")
  let skipped := omitted e (adopt e changed users)
  unless skipped.all (fun f => decide (Holds old.physical.bytes f) && now.physical.fields.contains f) do
    throw (IO.userError "retained field changed")
  return ⟨s.edits + 1,s.moves + (!keys.isEmpty).toNat,s.users + users.length,
    s.skipped + skipped.length,stale⟩

/-- Read the final whole set from the same round that the growth and
adoption checkers validate. The table fixture has a single such round. -/
private def wholeAfter (dir : System.FilePath) (args : List String) : IO (List Nat) := do
  let cmd ← IO.ofExcept (LinkConfig.parse args)
  let rows ← IO.FS.lines (dir / "reservations")
  let [row] := rows.toList.filter (·.startsWith "BALD_ROUND after ")
    | throw (IO.userError "expected one adoption")
  let fields := (row.splitOn " ").drop 2
  fields.mapM fun word => do
    let [name,_,"1"] := word.splitOn ":" | throw (IO.userError "expected whole input")
    unless name ∈ cmd.regular do throw (IO.userError "missing adopted input")
    return cmd.regular.indexOf name

private def observed : IO Unit := do
  let input ← IO.getStdin
  let mut previous : Option Frame := none
  let mut moves := 0
  let mut controls := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let _ :: path :: _ :: dir :: rest := line.trim.splitOn " "
      | throw (IO.userError "malformed growth history")
    let now ← frame dir rest path
    if now.forwarded then throw (IO.userError "unexpected forwarding in growth history")
    if let some old := previous then
      let e : Edit := ⟨old.source,old.out.layout,now.source,now.out.layout,[]⟩
      let whole ← wholeAfter dir rest
      unless coversFields e whole do throw (IO.userError "uncovered movement")
      for i in whole do
        if coversFields e (whole.erase i) then throw (IO.userError "unnecessary table adoption")
        controls := controls + 1
      moves := moves + 1
    previous := some now
  unless moves > 0 && controls > 0 do throw (IO.userError "missing adopted inputs")
  IO.println s!"Verified whole-object coverage on {moves} table moves and rejected {controls} missing owners."

def main (args : List String) : IO Unit := do
  if args == ["observed"] then return ← observed
  let [probe,work] := args | throw (IO.userError "expected a movement probe and a work directory")
  let input ← IO.getStdin
  let mut previous := none
  let mut stats : Stats := {}
  let mut forwarded := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let route :: path :: _ :: dir :: rest := line.trim.splitOn " "
      | throw (IO.userError "malformed link history")
    if route == "rejected" then continue
    let current ← frame dir rest path
    if current.forwarded then forwarded := forwarded + 1
    if let some old := previous then
      stats ← replay probe work old current stats
    previous := some current
  unless stats.stale > 0 && stats.skipped > 0 do
    throw (IO.userError "no omitted fields or movement-dependent users exercised")
  IO.println s!"Checked {stats.edits} transitions ({forwarded} forwarded images), {stats.moves} movement queries with {stats.users} users, {stats.skipped} retained fields, {stats.stale} stale omission controls."
