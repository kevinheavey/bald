import DriverGroupStateSearch
import Aeneas.Control.Data

/-! Execute the projected typed writes. A retry has one live resolver
result, one and_then result and one directory snapshot. Follow their
move operands rather than choosing a replacement from the store PC.
Reject missing producers and stale or misdirected moves. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
open Aeneas.Control.Data

def bindName := "core::result::{core::result::Result<T, E>}::and_then"
def snapshotName := "bald_input_load::{bald_input_load::InputContext<'a>}::script_search_dirs"
def resolver := "bald_input::open_groups::{impl core::ops::function::Fn<(&'_14 bald_par::Par, (&'_7 bald_args_common::Input<'_8>, &'_9 u32), &'_15 bald_input_libsearch::LibrarySearch<'_16>, usize), core::result::Result<bald_input::ExpansionPath<'_10>, anyhow::Error>> for bald_input::open_groups::{closure#2}<'arg, 'link, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13>}::call"

def args (x y : String) : List Arg := [.move x .other, .move y .other]

def block (target : Bool) : List Write :=
  let (r,x,k,s,p,q,a) := if target then
    ("_156","_155","_172","_190","_157","_158","_191")
  else ("_269","_268","_285","_293","_270","_271","_294")
  [⟨r, .call resolver (args p q)⟩,
   ⟨x, .call bindName (args r k)⟩,
   ⟨"(*_135)", .use (.move x .other)⟩,
   ⟨s, .call snapshotName [.move a .other]⟩,
   ⟨"_113", .use (.move s .other)⟩]

variable {D E I A : Type} (c : Calls D E I A)

def execute (i : Nat) : Change D E A → List Write → Option (Change D E A)
  | e, [] => some e
  | e, ⟨r, .call f inputs⟩ ::
       ⟨x, .call k [.move src .other, .move closure .other]⟩ ::
       ⟨group, .use (.move value .other)⟩ ::
       ⟨s, .call read [.move ctx .other]⟩ ::
       ⟨dirs, .use (.move snapshot .other)⟩ :: rest => do
    guard (f = resolver ∧ k = bindName ∧ read = snapshotName)
    guard (src = r ∧ group = "(*_135)" ∧ value = x ∧ dirs = "_113" ∧ snapshot = s)
    let (extra,mode) ←
      if inputs = args "_157" "_158" ∧ closure = "_172" ∧ ctx = "_191" then
        pure ([], some (← changed c i))
      else if inputs = args "_270" "_271" ∧ closure = "_285" ∧ ctx = "_294" then
        pure (earlier i e.2, none)
      else none
    let result := (c.resolve i extra).bind (c.expand i extra mode)
    execute i (some result, c.refresh i e.2 result) rest
  | _, _ => none

theorem runFirst (i : Nat) (dirs : Dirs D) (rest : List Write) :
    execute c i (none,dirs)
        ((if (changed c i).isSome then block true else []) ++ rest) =
      execute c i (first c i dirs) rest := by
  cases h : changed c i with
  | none => simp [first,h]
  | some b =>
    simp only [Option.isSome_some, ↓reduceIte, first, h]
    unfold block
    simp [execute, args, h, retry, guard]

theorem runSearch (i : Nat) (e : Change D E A) :
    execute c i e (block false) = some (retry c i e.2 (earlier i e.2) none) := by
  simp [execute, block, args, retry, guard]

#print axioms runFirst
#print axioms runSearch
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
