import DriverPcDispatchRows

/- Generated and checked against both MIR modes by driver_pc_dispatch.py.
Successful ordinary projection only. Emit f j = none denotes a continue
without sink effects. Some x denotes Place at j with the fields x, no
unique host, orphan rank and no deferred link. Auxiliary vectors are
erased. Prior to each assignment the caller supplies only this input.
Assume normal allocation, defaults, standard iterator, Try and borrow
semantics, returning auxiliary calls and valid slices. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open bald_layout_merge_types (OutputSectionId)
open DriverPcHosts
namespace DriverPcDispatch.Mir

structure File where
  count : Nat
  common : Bool
  machine : Std.U16

structure Options where
  mode : Nat
  fragment : Bool
  script : Bool
  incremental : Bool
  unique : Bool
  mbind : Bool

def relocatable (mode : Nat) := [1, 2, 7, 8, 9].contains mode
def lld (mode : Nat) := [6, 7, 8, 9, 10, 11, 12].contains mode
def preservesGroups (mode : Nat) := [1, 7, 8].contains mode

def parallelBin (sections : Nat) : Bool := decide (sections ≥ 8192)
def classified (sections threads : Nat) : Bool :=
  if sections ≥ 1 <<< 14 then decide (threads > 1) else false

inductive Target where
  | parallel
  | serial (common routing : Bool)
  deriving DecidableEq, Repr

def bin (common fragment : Bool) : Target :=
  if fragment then .serial common true else .serial common false

def bin_core (opts : Options) (files : List File) : Target :=
  let parallel := parallelBin (files.map File.count).sum
  if !relocatable opts.mode && parallel && !opts.unique && !opts.mbind then .parallel
  else if files.getLast?.any File.common then bin true opts.fragment
  else bin false opts.fragment

-- bin_impl::classify bb32..40. The deferred predicate short circuits
-- before any flag load for a final link.
def indices (partialLink : Bool) (linkOrder : Nat → Bool) (count : Nat) :=
  let deferred := fun j => partialLink && linkOrder j
  ((List.range count).drop 0).filter (fun j => !deferred j) ++
    ((List.range count).drop 0).filter deferred

-- Interface at classify bb41 and the Place constructor. Other outcomes
-- include errors and non-Place sink calls, distinct from a silent skip.
inductive Exit where
  | skip
  | place (shndx : Nat) (input : StoreInput.Item) (unique hasSpec deferred : Bool)
  | other

abbrev Classifier := Nat → Nat → Exit

def Exit.input : Exit → Option StoreInput.Item
  | .place _ x _ _ _ => some x
  | _ => none

def Exit.ordinary (j : Nat) : Exit → Prop
  | .skip => True
  | .place n x unique hasSpec deferred =>
      n = j ∧ unique = false ∧ hasSpec = false ∧ deferred = false ∧
        x.flags.val &&& 16777216 = 0
  | .other => False

def projected (classifyRow : Classifier) : Emit :=
  fun file j => (classifyRow file j).input

abbrev Table := Slice Placement

-- Successful Item::Place arm of assign, through bb98. n is the
-- current shndx, and only the translated lookup chooses the id.
def sink (machine : Std.U16) (j : Nat) (item : Option StoreInput.Item)
    (out : OutSecs) (table : Table) (next : OutSecs) (after : Table) : Prop :=
  match item with
  | none => next = out ∧ after = table
  | some x => ∃ n : Std.Usize, ∃ i mid k s o t,
      n.val = j ∧ out.get_default_sec x.called x.flags x.kind = ok (i,mid) ∧
      OutputSectionId.index i = ok k ∧ mid.secs.val[k.val]? = some s ∧
      store s x.stored machine false false = ok (.Ok o,t) ∧
      write_row table n i o = ok after ∧ next = {mid with secs := mid.secs.set k t}

-- next/continue and the success edge of sink both recur at bb37.
def classify (machine : Std.U16) (row : Nat → Option StoreInput.Item) (order : List Nat)
    (out : OutSecs) (table : Table) (last : OutSecs) (final : Table) : Prop :=
  order.foldr (fun j rest s u => ∃ t v, sink machine j (row j) s u t v ∧ rest t v)
    (fun s u => last = s ∧ final = u) out table

-- bb48 try_for_each. For run's fresh arena borrow, the very same
-- slice is captured by assign and pushed after classify succeeds.
def run (files : List File) (emit : Emit) (links : Nat → Nat → Bool)
    (last : OutSecs) (tables : List Table) : Prop :=
  ((List.range files.length).drop 0).foldr (fun file rest out placed =>
    ∃ obj, ∃ n : Std.Usize, ∃ mid table, files[file]? = some obj ∧ n.val = obj.count ∧
      classify obj.machine (emit file) (indices false (links file) obj.count)
        out (blank n) mid table ∧ rest mid (placed ++ [table]))
    (fun out placed => last = out ∧ tables = placed) initial []

-- The case of interest ends with the two fields of BinCore in bb89.
-- Other targets are outside this success relation.
def bin_impl (opts : Options) (files : List File) (masks threads : Nat)
    (emit : Emit) (links : Nat → Nat → Bool) (last : OutSecs) (tables : List Table) : Prop :=
  bin_core opts files = .serial false false ∧
  relocatable opts.mode = false ∧ lld opts.mode = false ∧ preservesGroups opts.mode = false ∧
  opts.script = false ∧ opts.incremental = false ∧ opts.unique = false ∧ opts.mbind = false ∧
  files.length ≤ masks ∧ (files.map File.count).sum ≤ Std.Usize.max ∧
  classified (files.map File.count).sum threads = false ∧ run files emit links last tables

end DriverPcDispatch.Mir
