import MachoDriverLd64

/-! Conflicting Mach-O options, and a few runtime paths. -/
open Aeneas Aeneas.Std Result
open bald_macho_driver_ld64 bald_args_macho
namespace Ld64ChecksCases

/-- Names decode to themselves. -/
instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  function0 := fun s => ok (.Borrowed s)

/-- A link without options. -/
def none_ : bald_args_macho.MachoArgs := by
  constructor <;> first
    | exact none
    | exact false
    | exact ()
    | exact alloc.vec.Vec.new _
    | exact 0#u8
    | exact 0#u64
    | exact UndefinedTreatment.Error
    | exact Commons.IgnoreDylibs
    | exact PlatformOptions.mk (1#u32,0#u32,0#u32) none none .Default
    | exact bald_balanced_order_types.BalancedOrder.mk .None (alloc.vec.Vec.new _) false false false none

def reason (r : Result (Option Str)) : Option Nat :=
  match r.match with
  | .ok none => some 0
  | .ok (some s) => some (Slice.val s).length
  | _ => none

def versioned : bald_args_macho.MachoArgs := { none_ with current_version := some 1#u32, undefined := .Suppress }
def lists (hidden : alloc.vec.Vec Unit) : bald_args_macho.MachoArgs :=
  { none_ with exported_symbols := some (.new _), unexported_symbols := some hidden }

def TreatmentFirst := reason (namespace_error { lists (alloc.vec.Vec.from [()] (by simp; scalar_tac)) with undefined := .Suppress })
def FlatNamespace := reason (namespace_error { versioned with flat_namespace := true })
def EmptyList := [reason (namespace_error (lists (.new _))),reason (namespace_error (lists (alloc.vec.Vec.from [()] (by simp; scalar_tac))))]

def paths (names : List String) : Option (List (List Nat) × List (List Nat)) :=
  match (rpaths (if h : names.length ≤ Usize.max then Slice.from names h else Slice.new _)).match with
  | .ok (once,repeated) => some (once.val.map fun p => p.val.map (·.val),repeated.val.map fun p => p.val.map (·.val))
  | _ => none

def FirstPath := paths ["b","a","b","c","a"]

end Ld64ChecksCases
