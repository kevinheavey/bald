import LibraryStage

/-! Compare the output of Bald's `show_library` example with the reference's reading of the same libraries. -/
open SystemLink SystemLink.Stages

private def definition (fields : List String) : Option (String × LibrarySymbol) := do
  let [name,version,flags,kind,value,size,align] := fields | none
  let [weak,own,absolute,readonly,grows,replaces] := flags.toList.map (· == '1') | none
  return (name,{version := if version == "-" then none else some (version.drop 1).toString,weak,protected_ := own,absolute,readonly,grows,replaces
                kind := ← kind.toNat?,value := ← value.toNat?,size := ← size.toNat?,align := ← align.toNat?})

def stale := "the hash table misses"

/-- What Bald knows about a library, or why it refuses it. -/
private def parse (lines : List String) : IO (Except String Library) := do
  let mut l : Library := default
  let mut (definitions,requests) := (#[],#[])
  for line in lines do
    match line.splitOn "\t" with
    | ["refused",why] => return .error why
    | ["soname",n] => l := {l with soname := n}
    | ["needed",n] => l := {l with needed := l.needed ++ [n]}
    | ["folder",n] => l := {l with folders := l.folders ++ [n]}
    | ["asks",n,k] => requests := requests.push (n,k == "weak")
    | "defines"::fields =>
      let some d := definition fields | throw <| .userError s!"unexpected line: {line}"
      definitions := definitions.push d
    -- The hash table of the library does not find a name of its own. The loader would not find it either.
    | ["lost",n] => return .error s!"{stale} {n}"
    | [""] => pure ()
    | _ => throw <| .userError s!"unexpected line: {line}"
  return .ok {l with definitions := definitions.toList, requests := requests.toList}

/-- Some of the differences, for a person. -/
private def explain (l : Library) (f : SharedFile) : List String :=
  let own := firsts f
  let known := Std.HashMap.ofList l.definitions
  (l.definitions.filterMap fun (n,d) => match own[n]? with
    | none => if d.marker n then none else some s!"only Bald defines {n}: {(reprStr d).replace "\n " ""}"
    | some s => if d.is f s then none else some s!"{n}: {(reprStr d).replace "\n " ""} is not {(reprStr s).replace "\n " ""}") ++
  own.toList.filterMap fun (n,s) => if known.contains n then none else some s!"Bald does not define {n}: {(reprStr s).replace "\n " ""}"

/-- `covered` says whether the claim has something to say about what Bald read, and `tables` whether Bald has to accept the file. -/
private def compare (dump : String) (covered : ByteArray → SharedFile → Bool) (tables : ByteArray → Bool) : IO UInt32 := do
    let mut bad := 0
    for part in (("\n" ++ (← IO.FS.readFile dump)).splitOn "\nlibrary\t").drop 1 do
      let lines := part.splitOn "\n"
      let path := lines.headD ""
      let name := ((path.splitOn "/").getLast?).getD path
      let b ← IO.FS.readBinFile path
      match ← parse (lines.drop 1), SharedFile.read path name b with
      | .error why, .error _ => IO.println s!"refused {path}: {why}"
      | .error why, .ok _ => if why.startsWith stale then IO.println s!"stale {path}: {why}" else if !tables b then IO.println s!"untidy {path}: {why}" else IO.println s!"bald {path}: {why}"; bad := 1
      | .ok _, .error why => IO.println s!"reference {path}: {why}"
      | .ok l, .ok f =>
        match (l.parts f).filter (!·.2) with
        -- `loose`: both read the same, but the claim does not cover the file.
        | [] => IO.println s!"{if covered b f && tables b then "reads" else "loose"} {path}"
        | failed =>
          if !covered b f then
            IO.println s!"broken {path}"
            continue
          IO.println s!"differs {path}: {", ".intercalate (failed.map (·.1))}"
          for line in (explain l f).take 3 do IO.println s!"    {line}"
          bad := 1
    return bad

def main : List String → IO UInt32
  | [dump] => compare dump intact tidy
  | ["--lld",dump] => compare dump (fun b f => intact b f && wellNamed b) fun b => tidy b && strict b
  | _ => do IO.eprintln "usage: LibraryStageMain [--lld] DUMP"; return 2
