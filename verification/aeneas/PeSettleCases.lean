import PeImageSettings

/-! What Bald makes of the options about the headers. -/
open Aeneas Aeneas.Std Result bald_pe_image_settings
namespace PeSettleCases

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def request (machine : Std.U16) : Request :=
  { personality := .Coff, machine, entry := "", dll_name := [], subsystem := 3#u16, dll := false, command_dll := false,
    exports := false, base := none, auto_base := none, definition := none,
    directives := ⟨none,none,none,none,none⟩, file_characteristics := 0#u16, dll_characteristics := 0#u16 }

def pe : bald_args_pe.PeArgs := {(default : bald_args_pe.PeArgs) with lld_link := true}

/-- The base of a program for x64 that can only use the lower 2 GiB, and of one that can use all. -/
def BaseLow := value do
  let (a,_) ← settle {pe with large_address_aware := some false} (request 0x8664#u16)
  let (b,_) ← settle pe (request 0x8664#u16)
  ok (a.base.val,b.base.val)

/-- A directive's version is also that of the system. -/
def DirectiveVersion := value do
  let r := request 0x8664#u16
  let (a,_) ← settle pe {r with directives := {r.directives with subsystem_version := some (5#u16,1#u16)}}
  ok (a.subsystem_version.1.val,a.os_version.1.val)

/-- A definition file without a commit size leaves the one of the command. -/
def FileStack := value do
  let r := request 0x8664#u16
  let (a,_) ← settle {pe with header := {pe.header with stack_reserve := 1#u64, stack_commit := 2#u64}}
    {r with definition := some ⟨none,.Reserve 3#u64,.Absent,none⟩}
  ok (a.stack_reserve.val,a.stack_commit.val)

end PeSettleCases
