import ArgsMachoWords

/-! Read short ld64 command lines from the parser's first state. -/
open Aeneas Aeneas.Std Result
open bald_args_macho_words bald_args_state bald_args_common bald_args_macho
namespace MachoWordsCases

/-- Patterns are only accepted, and names forgotten. -/
instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  function0 _ := ok ()
  function1 _ _ := ok ()
  function2 _ := ok (.Ok ())
  function3 _ := ok ()

abbrev Left := InputState × CommonState (σ := Unit) × bald_args_parse_macho.dylib_versions.DylibVersions × MachoArgs (σ := Unit)

def copy : core.marker.Copy Str := { cloneInst := { clone := fun s => ok s, clone_from := fun _ s => ok s } }

/-- How many words are read, and what they leave behind. -/
def left {α : Type} (words : Slice Str) (view : Left → α) : Option (Nat × α) :=
  let run : Result (Nat × α) := do
    let input ← InputState.Insts.CoreDefaultDefault.default
    let common ← CommonState.Insts.CoreDefaultDefault.default
    let link ← ElfLinkState.Insts.CoreDefaultDefault.default
    let dynamic ← ElfDynamicState.Insts.CoreDefaultDefault.default
    let macho ← MachoArgs.Insts.CoreDefaultDefault.default
    let versions ← bald_args_parse_macho.dylib_versions.DylibVersions.Insts.CoreDefaultDefault.default
    let (done1,input,common,versions,_,_,macho) ← read { next := Rest.Insts.CoreIterTraitsIteratorIterator.next copy }
      { place := Rest.Insts.Bald_args_macho_wordsPlace.place } ⟨words,0#usize⟩ (σ := Unit) () input common link dynamic { macho with ld64_syntax := true } versions
    ok (done1.val,view (input,common,versions,macho))
  match run.match with
  | .ok p => some p
  | _ => none

def text (v : List Std.U8) : List Nat := v.map (·.val)
def input (x : Input) : Nat × Bool × Bool := (match x.kind with | .Lib _ => 0 | .Framework _ => 1 | .File _ => 2 | _ => 3,x.weak,x.whole_archive)
def inputs (l : Left) := l.1.inputs.val.map input
def platform (l : Left) := (l.2.2.2.platform.version.1.val,l.2.2.2.platform.version.2.1.val,l.2.2.2.platform.version.2.2.val)

def words (l : List Str) (h : l.length ≤ Usize.max := by scalar_tac) : Slice Str := .from l h

/-- An option of clang between two files. -/
def WordsFlag := left (words [toStr "a.o",toStr "-Z",toStr "b.o"]) fun l => (l.2.2.2.no_default_search,inputs l)
/-- A word that only other handlers know. -/
def WordsUnknown := left (words [toStr "-weird",toStr "-Z"]) fun l => l.2.2.2.no_default_search
def pads (l : Left) := (l.2.2.2.headerpad.map (·.val),l.2.2.2.stack_size.map (·.val))
def WordsSize := left (words [toStr "-headerpad",toStr "0x1F"]) pads
def WordsPad := WordsSize
def WordsVersion := left (words [toStr "-platform_version",toStr "macos",toStr "13.1.2",toStr "15.2"]) platform
def WordsOrder := WordsVersion
def WordsPlatform := left (words [toStr "-platform_version",toStr "xrOS",toStr "1.0",toStr "2.0"]) platform
def WordsWeak := left (words [toStr "-weak_library",toStr "a.dylib",toStr "-force_load",toStr "b.a",toStr "-lc",toStr "-weak-lz"]) inputs
def WordsWhole := WordsWeak
def WordsNamed := WordsWeak
def WordsClient := left (words [toStr "-client_name",toStr "c",toStr "-install_name",toStr "i"]) fun l => (l.2.2.2.client_name,l.2.1.args.soname)
def WordsQuiet := left (words [toStr "-dynamic",toStr "-O1"]) fun l => l.2.2.2.dead_strip
def WordsLevel := WordsQuiet
def WordsStart := left (words []) fun l => text l.2.1.args.output
end MachoWordsCases
