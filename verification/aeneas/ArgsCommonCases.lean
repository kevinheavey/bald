import ArgsCommon

/-! Short runs of the shared options, and the file names they give. -/
open Aeneas Aeneas.Std Result bald_args_common side_output
namespace ArgsCommonCases

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def text (l : List Std.U8) : List Nat := l.map (·.val)
def bytes (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

def DuplicateLong := got (do
  let p ← MultipleDefinitions.allow_from_z .Reject true
  let p ← MultipleDefinitions.set_long_option false p
  p.allowed)

/-- The entry after a script's name and then `-e` with this operand. -/
def entry (operand : Str) (lld : Bool) (expected : String) : Option Bool := got (do
  let e ← EntryPoint.set_cli (.Script (alloc.vec.Vec.new Std.U8)) operand lld
  let b ← e.as_bytes
  ok (text b.val == bytes expected))

def EntryEmpty := (entry (toStr "") true "_start",entry (toStr "") false "")

/-- The operand's number of bytes as a report, and whether it is a stream. -/
def report (operand : Str) : Option (Bool × Bool × Option Nat) := got (do
  let r ← GcReport.from_operand operand
  let on ← r.enabled
  let stream ← r.uses_default_stream
  let path ← r.path
  ok (on,stream,path.map List.length))

def ReportStream := report (toStr "-")

def trace (names : List Str) (image : Str) (expected : String) : Option Bool := got (do
  let d ← names.foldlM SideOutput.set_name (.Disabled : SideOutput)
  let path ← SideOutput.into_trace d image.val
  ok (path.map text == some (bytes expected)))

def TraceEmpty := trace [toStr "old",toStr ""] (toStr "a") "a.time-trace.json"
def TraceStream := trace [toStr ""] (toStr "-") "out.time-trace.json"

/-- The debug file, where moving a path adds a byte to it. -/
def debug (names : List Str) : Option (Option Nat) := got (do
  let d ← names.foldlM SideOutput.set_name (.Disabled : SideOutput)
  let path ← SideOutput.into_debug ⟨fun _ path => ok ((),1#u8 :: path)⟩ d (toStr "ab").val ()
  ok (path.map List.length))

def DebugMoves := (debug [toStr "x"],debug [toStr ""])

end ArgsCommonCases
