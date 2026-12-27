import Std

/-!
Observations of prepare_link_expanded at the raw_members loop. Run
python3 verification/prepare_loaded.py to extract the code using these types.
H labels opaque operands, A the raw payloads, B the loaded files and P all
other PreparedLink fields. Accessors denote calls on the indicated context,
not hypotheses about what the calls return. None on a Try edge projects
a residual without inspecting its diagnostic.
-/
namespace DriverPrepareLoaded

inductive RawInput (A : Type) where
  | Object (file : A)
  | Lto (unit : A)
  | Member (unit : A)
  | Dso (file : A)
  deriving DecidableEq

inductive OutputKind where
  | Executable | Pie | Shared | Relocatable
  deriving DecidableEq

structure Frame (H : Type) where
  par : H
  input_context : H
  output_transaction : H
  timer : H
  layout_prepopulate : H
  lto : H
  excluded_lto_symbols : H
  archive_options : H
  ld_lld : Bool
  output_kind : OutputKind

abbrev Unclaimed := Option (List Nat)

structure PreparedLink (P : Type) where
  rest : P
  unclaimed_ir : Unclaimed
  deriving DecidableEq

inductive Access (H : Type) where
  | storage (context : H)
  | cache_recorder (context : H)

inductive AfterPartial (H B P : Type) where
  | residual
  | phase (timer : H) (name : String) (next : AfterPartial H B P)
  | prepare_loaded (par : H) (storage cache : Access H) (transaction options timer : H)
      (loaded : List B) (lto excluded layout : H)
      (resume : Option (PreparedLink P) → Option (PreparedLink P))

inductive Dispatch (H A B P : Type) where
  | rawBranch
  | materialize_partial (par : H) (storage : Access H) (raw : List (RawInput A))
      (lld relocatable : Bool) (resume : Option (List B × Unclaimed) → AfterPartial H B P)

end DriverPrepareLoaded
