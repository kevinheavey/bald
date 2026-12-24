import ArgsMacho

/-! Short runs of version options, and the operands of a few ignored ones. -/
open Aeneas Aeneas.Std Result
open bald_args_macho
namespace ArgsMachoCases

abbrev Version := Std.U32 × Std.U32 × Std.U32

def plain (v : Version) : Nat × Nat × Nat := (v.1.val,v.2.1.val,v.2.2.val)

/-- The image's version and its variant after modern options (true) and legacy ones, or nothing if one is refused. -/
def run (sdk : Option Std.U32) : PlatformOptions → List (Bool × Version) → Option ((Nat × Nat × Nat) × Option (Nat × Nat × Nat))
  | s, [] => some (plain s.version,s.variant.map plain)
  | s, (modern,v) :: rest =>
    match (if modern then PlatformOptions.set s v else PlatformOptions.set_legacy s v.1 v.2.1).match with
    | .ok (.Ok _,s) => run sdk s rest
    | _ => none

def versions (sdk : Option Std.U32) := run sdk ⟨(1#u32,11#u32,11#u32),none,sdk,.Default⟩

def mac : Bool × Version := (true,1#u32,20#u32,21#u32)
def catalyst : Bool × Version := (true,6#u32,30#u32,31#u32)
def phone : Bool × Version := (true,2#u32,40#u32,41#u32)

def ZipperedOrder := versions none [catalyst,mac]
def ZipperedLast := versions none [mac,catalyst,(true,6#u32,50#u32,51#u32)]
def ZipperedSdk := versions (some 9#u32) [mac,catalyst]
def OtherPlatform := versions none [mac,phone]
def LegacyAfter := versions none [mac,(false,2#u32,60#u32,0#u32)]
def LegacySdk := versions (some 9#u32) [(false,2#u32,60#u32,0#u32)]

def count (word : Str) (ld64 : Bool) : Option (Option Nat) :=
  match (option_policy.ignored word).match, (obsolete.ignored word ld64).match with
  | .ok (some (n,_)), _ => some (some n.val)
  | .ok none, .ok n => some (n.map (·.val))
  | _, _ => none

def SegmentOrder := count (toStr "-segment_order") true
def SectionOrder := count (toStr "-section_order") false
def GnuShort := [count (toStr "-Y") true,count (toStr "-Y") false]
def SectionObject := count (toStr "-sectobjectsymbols") true

end ArgsMachoCases
