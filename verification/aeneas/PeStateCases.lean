import ArgsPe

/-! Short histories of entry-point options, GNU options for one emulation, and output names. -/
open Aeneas Aeneas.Std Result bald_args_pe
namespace PeStateCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- `none` stands for `/noentry` and a name for `/entry:`. -/
def entry (options : List (Option Str)) (native : Bool) : Option (Bool × Bool) := value do
  let r ← options.foldlM (fun r o => match o with
    | none => entry.Request.omit r
    | some text => entry.Request.coff_name r text) entry.Request.Enabled
  let s ← entry.Request.resolve r native
  let omitted ← entry.Selection.omitted s
  let named ← entry.Selection.validate_name s
  ok (omitted,match named with | .Ok _ => true | .Err _ => false)

def EntryNative := (entry [none,some (toStr "f")] false,entry [none,some (toStr "f")] true)
def EntryMissing := entry [some (toStr ""),none] false

def refused (options : List Str) (i386 : Bool) : Option (Option Nat) := value do
  let o ← options.foldlM (fun o s => do let (_,o) ← EmulationOptions.check_or_record o s s none; ok o) ⟨none,none⟩
  let r ← EmulationOptions.invalid_for o i386
  ok (r.map fun s => (Slice.val s).length)

def EmulationTable := (refused [toStr "--enable-extra-pep-debug"] true,refused [toStr "--enable-extra-pep-debug"] false)
def EmulationSide := (refused [toStr "--large-address-aware"] true,refused [toStr "--large-address-aware"] false)

def OutputName := (value (coff_name (toStr "a.b/x") (toStr "lib"))).map fun v => v.val.map (·.val)

def header (word : Str) : Option (Option (Bool × Bool)) := value do
  let (old,back) ← HeaderArgs.choice ⟨0#u64,0#u64,0#u64,0#u64,(0#u16,0#u16),0#u8,(0#u16,0#u16),(0#u16,0#u16),(0#u16,0#u16),false,0#u32,0#u32,
    false,false,false,false,false,false⟩ word
  let after := back (some true)
  ok (old.map fun _ => (after.allow_bind,after.allow_isolation))

def HeaderChoice := header (toStr "allowbind")

end PeStateCases
