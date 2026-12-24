import ArgsPeDefaults

/-! The image and the import library of a DLL. -/
open Aeneas Aeneas.Std Result bald_args_pe_defaults
namespace PeDefaultCases

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def bytes (s : Str) : List Std.U8 := Slice.val s
def ImageExtension := (value (image_name (bytes (toStr "x.o")) true true)).map fun p => List.map UScalar.val (p : List Std.U8)
def LibraryRefused := (value (default_import_library {(default : bald_args_pe.PeArgs) with no_implib := true} true (bytes (toStr "x.dll")))).map
  fun pe => (pe.out_implib : Option (List Std.U8)).isSome

end PeDefaultCases
