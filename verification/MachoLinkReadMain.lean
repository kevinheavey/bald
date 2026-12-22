import MachoLinkRead

/-! Print what the readers find in Mach-O files, one fact on each line with
tabs between its parts, for comparison with other tools. -/
open MachoLink CoreLink Read

private def line (parts : List String) : IO Unit := IO.println (String.intercalate "\t" parts)

/-- The usual CRC-32, to compare contents without printing them. -/
private def crc (b : ByteArray) : UInt32 := Id.run do
  let table : Array UInt32 := (Array.range 256).map fun i =>
    (List.range 8).foldl (init := i.toUInt32) fun c _ => if c &&& 1 == 1 then (c >>> 1) ^^^ 0xedb88320 else c >>> 1
  let mut c : UInt32 := 0xffffffff
  for x in b do c := table[((c ^^^ x.toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)
  return c ^^^ 0xffffffff

private def target : Target → String
  | .symbol i => s!"symbol {i}"
  | .section_ i => s!"section {i}"

private def location : Location → String
  | .undefined => "undefined"
  | .absolute => "absolute"
  | .common size align => s!"common {size} {align}"
  | .inside i => s!"section {i}"
  | .alias name => s!"alias {name}"

private def fixup (tag : String) (x : Fixup) : IO Unit :=
  line [tag,toString x.offset,toString x.kind.code,toString x.kind.width,toString x.kind.pcrel,target x.target,
    (x.kind.minus.map target).getD "",toString x.addend]

private def platforms (ps : List Platform) : IO Unit := do
  for p in ps do line ["platform",toString p.id,toString p.minimum,toString p.sdk]

private def object (f : ObjectFile) : IO Unit := do
  line ["object",f.path,archName f.arch,toString f.atoms]
  platforms f.platforms
  for o in f.options do line ("option"::o)
  for s in f.sections do
    line ["section",s.segment,s.name,toString s.flags,toString s.align,toString s.address,toString s.size,
      toString (crc s.data),toString s.reserved1,toString s.reserved2]
    for x in s.fixups do fixup "fixup" x
  for y in f.symbols do
    line ["symbol",y.name,location y.location,toString y.value,toString y.external,toString y.hidden,toString y.desc]
  for d in f.dataInCode do line ["data",toString d.address,toString d.length,toString d.kind]
  let atoms ← IO.ofExcept f.divide
  for a in atoms.flatten do
    line (["atom",toString a.section_,toString a.start,toString a.size]++a.symbols.toList.map toString)
    for x in a.fixups do fixup "part" x

private def library (f : Library) : IO Unit := do
  line ["library",f.path,f.installName,toString f.current,toString f.compatibility,toString f.deadStrippable,
    f.umbrella.getD ""]
  platforms f.platforms
  for e in f.exports do line ["export",e.name,toString e.weak,toString e.threadLocal]
  for r in f.reexports do line ["reexport",r]
  for r in f.runpaths do line ["runpath",r]
  for c in f.clients do line ["client",c]

/-- An error about one file does not stop the others. -/
private def show_ (want : Wanted) (path : String) : IO Unit := do
  match (readFile path want (← IO.FS.readBinFile path)).bind fun found =>
    match found with
    | .object f => f.divide.map fun _ => found
    | _ => .ok found with
  | .error e => line ["error",path,e]
  | .ok (.object f) => object f
  | .ok (.libraries fs) => for f in fs do library f
  | .ok (.archive b) => line ["archive",path,toString b.size]

def main (args : List String) : IO UInt32 := do
  let arch := match args with
    | "x86_64" :: _ => some .x64
    | "arm64" :: _ => some .arm64
    | "arm64e" :: _ => some .arm64e
    | _ => none
  match arch,args with
  | some arch,_ :: platform :: paths =>
    let some platform := platform.toNat? | throw (IO.userError "invalid platform")
    for path in paths do show_ ⟨arch,platform⟩ path
    return 0
  | _,_ =>
    IO.eprintln "usage: MachoLinkReadMain ARCH PLATFORM FILE..."
    return 2
