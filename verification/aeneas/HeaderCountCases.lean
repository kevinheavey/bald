import LayoutSegments

/-! The rules for PT_INTERP and PT_PHDR in LLD's modes, and a count where every term differs. -/
open Aeneas Aeneas.Std Result bald_layout_segments
namespace HeaderCountCases

def answer {α} (r : Result α) : Option α := match r.match with
  | .ok x => some x
  | _ => none

def InterpRule : List (Option Bool) :=
  [answer (headers.has_interp_header true .NMagic false),answer (headers.has_interp_header true .Normal true),
    answer (headers.has_interp_header true .OMagic false),answer (headers.has_interp_header false .NMagic true)]

def PhdrRule : List (Option Bool) :=
  [answer (headers.has_phdr_header false true .Normal false),answer (headers.has_phdr_header false true .OMagic false),
    answer (headers.has_phdr_header true true .OMagic false),answer (headers.has_phdr_header false false .Normal false)]

/-- All flags are set apart from the one with this number. -/
def rows (off : Nat) (spare : Std.U64) : headers.ExtraHeaders :=
  let b := fun n => n != off
  ⟨100#u64,200#u64,400#u64,spare,b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9,b 10,b 11,b 12⟩

def total (e : headers.ExtraHeaders) : Option (Option Nat) := (answer e.count).map (·.map (·.val))

def HeaderSum : List (Option (Option Nat)) := (List.range 14).map fun n => total (rows n 1000#u64)
def HeaderSpare : List (Option (Option Nat)) := [total (rows 0 18446744073709551615#u64)]

end HeaderCountCases
