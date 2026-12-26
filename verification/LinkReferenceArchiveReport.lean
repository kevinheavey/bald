import LinkReferenceSystem

/-! Archive reports observe the chosen objects of the finished plan. Only the
inventory needs the original inputs, including the members never loaded. -/
namespace LinkReference.ArchiveReport
open Std SystemLink
open Command (Job)

structure Archive where
  path : String
  members : List String

structure Inventory where
  archives : Array Archive := #[]
  position : HashMap String Nat := {}
  lazyMembers : HashSet String := {}

private def inventory (src : ScriptSource.State) : IO Inventory := do
  let mut out : Inventory := {}
  for (path,flags) in ScriptSource.filesOf src.files do
    let b ← IO.FS.readBinFile path
    if !CoreLink.Archive.recognizes b then
      out := {out with position := out.position.insert path out.position.size}
      continue
    if CoreLink.Archive.isThin b then throw (IO.userError s!"archive reports: thin archive {path}")
    let entries ← IO.ofExcept (CoreLink.Archive.read b)
    let mut members := #[]
    for e in entries do
      unless e.data.any SystemLink.isElf do throw (IO.userError s!"archive reports: non-ELF member in {path}")
      let member := s!"{path}({CoreLink.Archive.readable e.name})"
      if out.position.contains member then throw (IO.userError s!"archive reports: ambiguous member {member}")
      members := members.push member
      out := {out with position := out.position.insert member out.position.size}
      if !flags.whole then out := {out with lazyMembers := out.lazyMembers.insert member}
    out := {out with archives := out.archives.push ⟨path,members.toList⟩}
  return out

def extracted (live : HashSet String) (a : Archive) :=
  (a.members.filter live.contains).length

theorem extracted_le (live : HashSet String) (a : Archive) :
    extracted live a ≤ a.members.length := List.length_filter_le _ _

def stats (lld : Bool) (i : Inventory) (r : Resolved) : String := Id.run do
  let live := HashSet.ofList (r.files.toList.map (·.path))
  let mut text := "members\textracted\tarchive\n"
  for a in i.archives do
    if lld || !a.members.isEmpty then
      text := text ++ s!"{a.members.length}\t{extracted live a}\t{a.path}\n"
  return text

structure Event where
  source : String
  member : String
  symbol : String
  nested : Bool

/-- A nested read finishes before the read that caused it. Attach completed
subtrees to their parent from right to left, preserving sibling order. -/
def completed (events : List Event) : String := Id.run do
  let mut children : HashMap String (List String) := {}
  let mut roots := []
  for e in events.reverse do
    let line := s!"{e.source}\t{e.member}\t{e.symbol}\n"
    let tree := String.join (children.getD e.member []) ++ line
    if e.nested then children := children.insert e.source (tree :: children.getD e.source [])
    else roots := tree :: roots
  return "reference\textracted\tsymbol\n" ++ String.join roots

def causes (needs : HashMap String String) (offers : List (CoreLink.Offer Claim)) :=
  (offers.filterMap fun o => (needs[o.name]?).map (·,o.name)).eraseDups

/-- Every reported cause is both an outstanding request of that source
and a name actually offered by the member, and conversely. -/
theorem cause_iff (needs : HashMap String String) (offers : List (CoreLink.Offer Claim)) (source symbol : String) :
    (source,symbol) ∈ causes needs offers ↔
      ∃ o ∈ offers, needs[o.name]? = some source ∧ o.name = symbol := by
  simp [causes, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨o,h,_,found,rfl,n⟩
    exact ⟨o,h,found,n⟩
  · rintro ⟨o,h,found,n⟩
    exact ⟨o,h,source,found,rfl,n⟩

/-- Consume the selector's load order. A lazy member must answer a unique
outstanding strong demand. Do not guess between several possible causes. -/
def explain (j : Job) (lld : Bool) (i : Inventory) (r : Resolved) : Except String String := do
  let entry := if j.explicitEntry then SystemLink.ofLetters j.options.start.bytes else "_start"
  let mut needs : HashMap String String := {}
  if j.kind != .shared || j.explicitEntry then
    needs := needs.insert entry (if lld then "--entry" else "<internal>")
  for n in j.options.forced do needs := needs.insert (SystemLink.ofLetters n.bytes) "<internal>"
  let mut defined : HashSet String := {}
  let mut frontier := 0
  let mut reads : HashMap String Nat := {}
  let mut events := #[]
  for f in r.files do
    let pos := i.position.getD f.path 0
    frontier := max frontier pos
    let summary := f.summary {}
    if i.lazyMembers.contains f.path then
      let [(source,symbol)] := causes needs summary.offers.toList
        | throw s!"--why-extract: expected one outstanding demand for {f.path}"
      -- LLD takes the entry point after reading all inputs.
      if source == "--entry" then frontier := i.position.size
      let nested := lld && (reads[source]?).any (pos ≤ ·)
      events := events.push (⟨source,f.path,symbol,nested⟩ : Event)
      reads := reads.insert f.path frontier
    for o in summary.offers do
      defined := defined.insert o.name
      needs := needs.erase o.name
    for d in summary.demands do
      if d.pulls && !defined.contains d.name then needs := needs.insertIfNew d.name f.path
  return completed events.toList

private def write (path text : String) : IO Unit :=
  if path == "-" then IO.print text else Command.replaceImage path text.toUTF8 false

/-- Compare output names before replacing anything, also for ./file and
directories reached through a symlink. -/
private def destination (name : String) : IO String := do
  let path := System.FilePath.mk name
  let some leaf := path.fileName | return name
  let dir ← IO.FS.realPath (path.parent.getD ".")
  return (dir / leaf).toString

def publish (j : Job) (r : Resolved) : IO Unit := do
  let lld := j.options.flavor == some .lld
  let (src,_) ← j.read
  if j.given.contains "--start-lib" then throw (IO.userError "archive reports do not support --start-lib")
  let paths := [j.reports.whyExtract,j.reports.archiveStats].filterMap id
  let used := j.output :: (j.finish.map.toList ++ j.dependencies.toList ++ src.scripts.toList ++ ScriptSource.pathsOf src.files)
  let mut occupied := HashSet.ofList (← used.mapM destination)
  for p in paths do
    if p == "-" then continue
    let key ← destination p
    if occupied.contains key then throw (IO.userError s!"archive report path already in use: {p}")
    occupied := occupied.insert key
  let i ← inventory src
  if let some path := j.reports.whyExtract then
    if !r.libraries.isEmpty || !j.finish.wrap.isEmpty || !j.loading.globs.isEmpty || !j.loading.definitions.isEmpty then
      throw (IO.userError "--why-extract does not support shared inputs, --wrap, --undefined-glob or --defsym")
    write path (← IO.ofExcept (explain j lld i r))
  if let some path := j.reports.archiveStats then write path (stats lld i r)

end LinkReference.ArchiveReport
