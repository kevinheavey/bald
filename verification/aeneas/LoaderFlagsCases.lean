import ArgsParseB

/-! Short runs of `-z` words for the bald_args_z_loader. -/
open Aeneas Aeneas.Std Result
open bald_args_parse_b bald_args_values bald_args_state
namespace LoaderFlagsCases

/-- Every number is 2^63. -/
instance : Foreign Unit where
  function0 := fun _ => ok (some 9223372036854775808#u64)
  function1 := fun _ _ => ok (some 9223372036854775808#u64)

set_option linter.unusedTactic false in
def none_ : ZOptions := by
  constructor <;> first
    | exact none
    | exact false
    | exact .None
    | exact .Reject
    | exact ⟨.Inherit,.Inherit⟩
    | (constructor <;> first
        | exact none
        | exact false
        | exact 0#u64
        | exact alloc.vec.Vec.new _
        | exact ⟨false,0#u8⟩
        | (constructor <;> first
            | exact none
            | exact false
            | exact .None
            | exact 0#u8
            | exact 0#u32))

def value {α β : Type} (f : α → β) (r : Result α) : Option β :=
  match r.match with
  | .ok x => some (f x)
  | _ => none

/-- The state after some words, all of which must be accepted. -/
def run (words : List Str) : Result ZOptions := words.foldlM (init := none_) fun z word => do
  let (answer,z) ← bald_args_z_loader.request word z false
  match answer with
  | .Ok true => ok z
  | _ => fail .panic

def OldOrigin := value (fun z => (z.flags.dt_flags_1.val,z.flags.dt_flags.val)) (run [toStr "origin"])
def ReloadAgain := value (fun z => z.flags.gnu_flags_1.val) (run [toStr "unique",toStr "nounique"])
def HeaderOmitted := value (fun z => z.flags.nognustack) (run [toStr "nognustack"])
def NegativeSize := value (fun z => z.flags.stack_size.isSome) (run [toStr "stack-size=9223372036854775808"])
def FilterIgnored := value id (lld_ignores_z (toStr "loadfltr"))
def InputsDecide := value id (do
  let z ← run [toStr "execstack-if-needed"]
  bald_args_z_loader.stack_permission { z with execstack := some false })

end LoaderFlagsCases
