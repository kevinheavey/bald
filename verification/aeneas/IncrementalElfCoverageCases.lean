import IncrementalElfCoverageEdited
import RelinkRecordCases

/-! Run the translated decisions, owner lookup and verdict handoff. The paths
are deliberately repeated. A wrong compact index, exchanging old and new,
or taking only one occurrence would change these results. -/
open Aeneas Aeneas.Std Result bald_fast_relink_cache
open RelinkRecordCases (value input)
namespace IncrementalElfCoverage.Cases

def prior : Slice Bool := .from [true,false,true,false,true] (by simp; scalar_tac)
def current : Slice Bool := .from [true,true,false,true,false] (by simp; scalar_tac)
def keys := [10,20,30,20,40]

#guard changes keys prior current ==
  some [none,some (true,20),some (false,30),some (true,20),some (false,40)]
#guard changes keys prior prior == some [none,none,none,none,none]
#guard (changes keys prior (.from [true] (by simp; scalar_tac))).isNone

def patch (path old : String) : bald_fast_relink_plan.ChangedInput :=
  ⟨path,old,.from [1#u8,2#u8] (by simp; scalar_tac),7#u64,none,none,none⟩

def handoff (files : alloc.vec.Vec bald_fast_relink_plan.ChangedInput) : Option (List Key) := do
  let .Changed batch ← value (retry.verdict ⟨none,.new _,none,false,.new _⟩ files) | none
  some (batch.files.val.map returned)

def identity (old path : Str) : Key :=
  recorded { input with cache_path := old, path := path }

#guard handoff (.from [patch "b.o" "a.o",patch "c.o" "c.o",patch "b.o" "a.o"] (by simp; scalar_tac)) ==
  some [identity (toStr "a.o") (toStr "b.o"),identity (toStr "c.o") (toStr "c.o"),identity (toStr "a.o") (toStr "b.o")]
#guard (handoff (.new _)).isNone

/-- A different digest after a full read can be patched. A short read under
the same size observation is rejected as moving. -/
def read (size : Std.U64) : Option Bool :=
  (value (bald_fast_relink_inspect.contents .SameSize input size 7#u64)).bind fun
    | .Changed => some true
    | .Moving => some false
    | _ => none

#guard read 8#u64 == some true
#guard read 7#u64 == some false

def link (active : Bool) : ChangedNames.Link Bool Unit Unit where
  input := fun _ => ⟨fun _ => some (),fun _ _ => False,fun _ _ => False⟩
  loaded := (· = active)
  means := fun _ => none
  kept := fun _ => False

/-- Exchange the only loaded member. Its name really is touched, and both
moved files have a row in the translated comparison. -/
theorem exchange :
    ChangedNames.Touched (link false) (link true) () ∧
    ∃ rows, changes [false,true] (.from [true,false] (by simp; scalar_tac))
      (.from [false,true] (by simp; scalar_tac)) = some rows ∧
      ∀ f, ChangedNames.Moved (link false) (link true) f ∧ ∃ live, some (live,f) ∈ rows := by
  let a : Slice Bool := .from [true,false] (by simp; scalar_tac)
  let b : Slice Bool := .from [false,true] (by simp; scalar_tac)
  have masks : Selection (link false) (link true) [false,true] a b := by
    constructor
    · intro f; cases f <;> simp
    all_goals
      intro i f h
      have bound := (List.getElem?_eq_some_iff.mp h).choose
      simp only [List.length_cons,List.length_nil] at bound
      interval_cases i <;> cases f <;> simp_all [link,a,b]
  obtain ⟨rows,run,_⟩ := changes_exact [false,true] a b rfl rfl
  have moved (f : Bool) : ¬((link false).loaded f ↔ (link true).loaded f) := by
    cases f <;> simp [link]
  exact ⟨⟨false,.inr (moved false),.inl (by simp [ChangedNames.Link.said,link])⟩,
    rows,run,fun f => ⟨.inr (moved f),membership masks run (moved f)⟩⟩

#print axioms exchange
end IncrementalElfCoverage.Cases
