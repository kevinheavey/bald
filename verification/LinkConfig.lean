/-!
The warm command recorded by link_history.py, excluding argv[0].
Accept one ordered list of objects followed by at most one archive.
The script language is a single decimal assignment. Reject every other
spelling, including response files, expressions and additional directives.
-/
namespace LinkConfig

def header (incremental : Bool) : List String :=
  ["--no-fork", "--threads=1", "--stats", "-static", "--eh-frame-hdr"] ++
    (if incremental then ["--incremental"] else []) ++
    ["--build-id=none", "-e", "_start", "-o", "out"]

def fixed := header true

structure Command where
  regular : List String
  archive : Option String
  gc : Bool
  setting : Option Nat
  script : Option String
  incremental : Bool
  deriving DecidableEq

def Command.argv (c : Command) : List String :=
  header c.incremental ++ c.regular ++ c.archive.toList ++ (if c.gc then ["--gc-sections"] else []) ++
    c.setting.toList.map (fun n => s!"--defsym=setting={n}") ++
    c.script.toList.flatMap (fun name => ["-T",name])

-- Only simple basenames relative to the revision's snapshot directory.
private def file (ext name : String) : Bool :=
  let stem := name.dropEnd ext.length |>.toString
  name.endsWith ext && !stem.isEmpty && stem.toList.all (fun c => c.isAlphanum || c == '_')

private def decimal (s : String) : Option Nat := do
  guard (s.length ≤ 20)
  let n ← s.toNat?
  guard (n < 2^64)
  return n

private def candidate (incremental : Bool) (args : List String) : Option Command := do
  let files := args.takeWhile (file ".o")
  guard (!files.isEmpty)
  let rest := args.drop files.length
  let archive := rest.head?.filter (file ".a")
  let rest := rest.drop archive.toList.length
  let gc := rest.head? == some "--gc-sections"
  match (if gc then rest.drop 1 else rest) with
  | [] => return ⟨files,archive,gc,none,none,incremental⟩
  | [arg] =>
    let n ← decimal (arg.drop "--defsym=setting=".length).toString
    return ⟨files,archive,gc,some n,none,incremental⟩
  | ["-T",name] =>
    guard (file ".ld" name)
    return ⟨files,archive,gc,none,some name,incremental⟩
  | _ => none

/-- Require the entire invocation to match. In particular the fixed flags,
order, assignment name and decimal spelling cannot be silently normalized. -/
def parse (args : List String) : Except String Command :=
  let incremental := args[5]? == some "--incremental"
  match candidate incremental (args.drop (header incremental).length) with
  | some c => if c.argv = args then .ok c else .error "noncanonical static link arguments"
  | none => .error "unsupported static link arguments"

theorem parse_exact {args c} (ok : parse args = .ok c) : c.argv = args := by
  simp only [parse] at ok
  split at ok
  · split at ok
    · cases ok
      assumption
    · contradiction
  · contradiction

def scriptBytes (n : Nat) : ByteArray := s!"setting = {n};\n".toUTF8

private def scriptValue (b : ByteArray) : Option Nat := do
  guard (b.size ≤ "setting = ".length + 20 + 2)
  let s ← String.fromUTF8? b
  decimal ((s.drop "setting = ".length).dropEnd 2 |>.toString)

def Command.resolve (c : Command) (bytes : Option ByteArray) : Except String (Option Nat) :=
  match c.script, bytes with
  | none, none => .ok c.setting
  | some _, some b =>
    match scriptValue b with
    | some n =>
      if b.data = (scriptBytes n).data then .ok (some n)
      else .error "invalid setting script"
    | none => .error "invalid setting script"
  | _, _ => .error "missing or unexpected script"

theorem script_exact {c : Command} {path b value}
    (script : c.script = some path) (ok : c.resolve b = .ok value) :
    ∃ n, value = some n ∧ b = some (scriptBytes n) := by
  unfold Command.resolve at ok
  rw [script] at ok
  cases b with
  | none => contradiction
  | some input =>
    cases r : scriptValue input with
    | none => simp [r] at ok
    | some n =>
      by_cases same : input.data = (scriptBytes n).data
      · simp [r, same] at ok
        refine ⟨n, ok.symm, ?_⟩
        exact congrArg (fun data => some (ByteArray.mk data)) same
      · simp [r, same] at ok

-- Run these checks while compiling the module. The script test uses
-- independent source bytes, not the pretty printer above.
#guard (parse (fixed ++ ["b.o","a.o","lib.a","--gc-sections"])).toOption =
    some ⟨["b.o","a.o"],some "lib.a",true,none,none,true⟩
#guard (parse (fixed ++ ["a.o","--defsym=setting=101"])).toOption =
    some ⟨["a.o"],none,false,some 101,none,true⟩

#guard (parse (header false ++ ["a.o"])).toOption = some ⟨["a.o"],none,false,none,none,false⟩
#guard (parse (header false ++ ["--incremental","a.o"])).toOption = none
#guard (parse (fixed ++ ["--incremental","a.o"])).toOption = none

private def settingOf (tail : List String) (bytes : Option ByteArray := none) :=
  ((parse (fixed ++ ["a.o"] ++ tail)).bind (fun c => c.resolve bytes)).toOption

#guard settingOf [] = some none
#guard settingOf ["-T","v.ld"] (some "setting = 107;\n".toUTF8) = some (some 107)
#guard settingOf ["--defsym=setting=18446744073709551615"] = some (some (2^64 - 1))
#guard settingOf ["--defsym=setting=18446744073709551616"] = none
#guard settingOf ["--defsym=setting=010"] = none
#guard settingOf ["--defsym=setting=10","-T","v.ld"] (some "setting = 10;\n".toUTF8) = none
#guard settingOf ["-T","v.ld"] (some "setting = 10;\nx = 1;\n".toUTF8) = none
#guard settingOf ["-T","v.ld"] = none
#guard settingOf [] (some "setting = 10;\n".toUTF8) = none
#guard settingOf ["lib.a","b.o"] = none
#guard settingOf ["--gc-sections","--gc-sections"] = none
#guard settingOf ["@response.o"] = none
#guard settingOf ["../outside.o"] = none

end LinkConfig
