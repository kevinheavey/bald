import MachoLinkImageFile

/-! Check finished Mach-O images. `--dump` also prints what dyld finds in
them, one tab-separated line for each fact, even if the check then fails. -/
namespace MachoLink.Image
open CoreLink

private def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

private def Origin.show : Origin → String
  | .library n => toString n
  | .self => "self"
  | .main => "main"
  | .flat => "flat"
  | .weak => "weak"

private def flag (b : Bool) (s : String) : String := if b then s else "-"

private def lines (v : View) : List (List String) :=
  [["image",reprStr v.arch,toString v.kind,hex v.flags,hex v.base]] ++
  v.platforms.map (fun p => ["platform",toString p.id,hex p.minimum,hex p.sdk]) ++
  v.install.toList.map (fun d => ["install",d.installName,hex d.current,hex d.compatibility]) ++
  v.loader.toList.map (fun s => ["loader",s]) ++
  v.entry.toList.map (fun
    | .main a s => ["main",hex a,hex s]
    | .thread a => ["thread",hex a]) ++
  v.initializers.toList.map (fun a => ["initializer",hex a]) ++
  v.segments.toList.map (fun s => let r := s.region
    ["segment",r.name,hex r.address,hex r.size,hex r.offset,hex r.stored,
      flag r.read "r" ++ flag r.write "w" ++ flag r.execute "x",hex s.maximum,hex s.flags]) ++
  v.sections.toList.map (fun s => ["section",s.segment,s.name,hex s.address,hex s.size,hex s.offset,hex s.align,
    hex s.flags,hex s.reserved1,hex s.reserved2]) ++
  v.dependencies.toList.map (fun d =>
    ["library",reprStr d.loading,d.installName,hex d.current,hex d.compatibility]) ++
  v.runpaths.map (["runpath",·]) ++ v.umbrella.toList.map (["umbrella",·]) ++ v.clients.map (["client",·]) ++
  v.tables.toList.map (fun t => ["table",t.name,hex t.offset,hex t.size]) ++
  v.pointers.toList.map (fun p =>
    let stage := match p.stage with | .start => "start" | .shared => "shared" | .call n => s!"call {n}"
    let auth := match p.auth with
      | none => "-"
      | some a => s!"{a.key} {hex a.diversity} {flag a.address "address"}"
    ["pointer",hex p.address,stage,auth] ++ match p.word with
      | .rebase t => ["rebase",hex t,hex p.high]
      | .bind o n a w => ["bind",Origin.show o,n,toString a,flag w "optional"]) ++
  v.strong.map (["strong",·]) ++
  v.exports.toList.map (fun e => ["export",e.name,flag e.weak "weak"] ++ match e.target with
    | .regular a => ["regular",hex a]
    | .absolute a => ["absolute",hex a]
    | .threadLocal a => ["threadLocal",hex a]
    | .reexport l n t => ["reexport",toString l,n,flag t "thread"]
    | .resolver s f => ["resolver",hex s,hex f]) ++
  v.symbols.toList.map (fun s =>
    ["symbol",s.name,flag s.external "e" ++ flag s.hidden "h",hex s.desc] ++ match s.place with
      | .undefined o w => ["undefined",Origin.show o,flag w "optional"]
      | .absolute a => ["absolute",hex a]
      | .inside i a => ["inside",toString i,hex a]
      | .indirect n => ["indirect",n]) ++
  v.indirect.toList.map (fun
    | .symbol n => ["indirect",toString n]
    | .unnamed => ["indirect","-"])

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  for path in args.filter (· != "--dump") do
    let b ← IO.FS.readBinFile path
    let result := checkFile b
    if args.contains "--dump" then
      let views := match result with
        | .ok vs => vs
        | .error _ => (read b).toOption.toList
      let out ← IO.getStdout
      for v in views do
        for l in lines v do out.putStrLn ("\t".intercalate l)
    if let .error e := label path result then
      IO.eprintln e
      bad := 1
  return bad

end MachoLink.Image

def main := MachoLink.Image.main
