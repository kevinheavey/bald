import Evaluate
import PeDriverLoad
import Straight

/-! The section directives of module-definition files: GNU ld takes them from `/DEF:` files alone, in order. -/
open Aeneas Aeneas.Std Result bald_pe_driver_load
namespace PeDefinitions
set_option linter.unusedSimpArgs false

abbrev Definition := bald_pe_definition_types.ModuleDefinition
abbrev Origin := bald_input_format.DefinitionOrigin

/-- Merge definitions in the order of the command line. -/
def merge (gnu : Bool) (files : List (Definition × Origin)) : Result (Option Definition) :=
  files.foldlM (fun current file => merge_definition current file.1 file.2 gnu) none

/-- Whether the file is only named among the inputs. -/
def positional : Origin → Bool
  | .Positional => true
  | .DefOption => false

/-- What the merged definition adds to the command. GNU ld adds up the files, and lld-link keeps the last. -/
def directives (gnu : Bool) (files : List (Definition × Origin)) : List String :=
  if gnu then files.flatMap fun file => if positional file.2 then [] else file.1.directives.val
  else (files.getLast?.map (·.1.directives.val)).getD []

private theorem step {α β : Type} {m : Result α} {f : α → Result β} {b : β} (h : (do let x ← m; f x) = ok b) :
    ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem joins {T : Type} (a b x y : alloc.vec.Vec T) (h : bald_pe_definition_types.append_entries a b = ok (x,y)) :
    x.val = a.val ++ b.val := by
  unfold bald_pe_definition_types.append_entries at h
  have empty : alloc.vec.Vec.is_empty b = ok (decide (b.val = [])) := by simp [alloc.vec.Vec.is_empty]
  simp only [empty,bind_ok,bind_tc_ok] at h
  by_cases e : b.val = []
  · simp [e] at h
    rw [← h.1,e,List.append_nil]
  · simp only [e,decide_false,Bool.false_eq_true,ite_false,alloc.vec.Vec.append] at h
    split at h
    · simp at h
      rw [← h.1]; simp
    · simp at h

theorem merges (a b c : Definition) (h : bald_pe_definition_types.ModuleDefinition.merge a b = ok c) :
    c.directives.val = a.directives.val ++ b.directives.val := by
  unfold bald_pe_definition_types.ModuleDefinition.merge at h
  obtain ⟨d1,e1,h⟩ := step h
  have k1 : d1.directives = a.directives := by split at e1 <;> simp at e1 <;> rw [← e1]
  obtain ⟨d2,e2,h⟩ := step h
  have k2 : d2.directives = a.directives := by split at e2 <;> simp at e2 <;> rw [← e2] <;> exact k1
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨⟨_,b4⟩,_,h⟩ := step h
  obtain ⟨⟨_,_⟩,_,h⟩ := step h
  obtain ⟨⟨_,_⟩,_,h⟩ := step h
  obtain ⟨⟨_,_⟩,_,h⟩ := step h
  obtain ⟨⟨v,_⟩,e3,h⟩ := step h
  obtain ⟨⟨_,_⟩,_,h⟩ := step h
  have k3 := joins _ _ _ _ e3
  rw [k2] at k3
  cases b4 <;> simp at h <;> rw [← h] <;> exact k3

private theorem origins (origin : Origin) :
    bald_input_format.DefinitionOrigin.Insts.CoreCmpPartialEqDefinitionOrigin.eq origin .Positional = ok (positional origin) := by
  cases origin <;> simp [bald_input_format.DefinitionOrigin.Insts.CoreCmpPartialEqDefinitionOrigin.eq,positional,
    Discriminant.read_discriminant,bald_input_format.DefinitionOrigin.read_discriminant]

/-- Whenever the merge succeeds, which takes only enough room for its lists, the command gets these directives
after its own. -/
theorem directives_exact (gnu : Bool) (files : List (Definition × Origin)) (command after : alloc.vec.Vec String)
    (merged : Option Definition) (h : merge gnu files = ok merged) (run : append_definition_directives command merged = ok after) :
    after.val = command.val ++ directives gnu files := by
  have kept : (merged.map (·.directives.val)).getD [] = directives gnu files := by
    clear run
    induction files using List.reverseRecOn generalizing merged with
    | nil =>
      obtain rfl : none = merged := by simpa [merge,pure] using h
      cases gnu <;> rfl
    | append_singleton files file ih =>
      rw [merge,List.foldlM_append] at h
      obtain ⟨before,ran,h⟩ := step h
      have ih := ih before ran
      obtain ⟨d,origin⟩ := file
      have h : merge_definition before d origin gnu = ok merged := by simpa using h
      unfold merge_definition at h
      cases gnu with
      | false =>
        obtain rfl : some d = merged := by simpa using h
        simp [directives]
      | true =>
        have same := origins origin
        simp only [ite_true] at h
        obtain ⟨next,taken,h⟩ := step h
        have next_is : next.directives.val = if positional origin then [] else d.directives.val := by
          rw [same] at taken
          cases k : positional origin <;> simp [k,alloc.vec.Vec.clear] at taken <;> rw [← taken] <;> simp
        have total : directives true (files ++ [(d,origin)]) = directives true files ++ next.directives.val := by
          rw [next_is]; simp [directives]
        rw [total,← ih]
        cases before with
        | none =>
          obtain rfl : some next = merged := by simpa [core.option.Option.as_mut] using h
          simp
        | some old =>
          simp only [core.option.Option.as_mut] at h
          obtain ⟨⟨o,back⟩,eq,h⟩ := step h
          simp at eq
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨old1,joined,h⟩ := step h
          have k := merges _ _ _ joined
          simp at h
          rw [← h]; simpa using k
  rw [← kept]
  cases merged with
  | none =>
    obtain rfl : command = after := by simpa [append_definition_directives] using run
    simp
  | some d =>
    have same : (alloc.vec.Vec.deref d.directives).val = d.directives.val := by simp [alloc.vec.Vec.deref]
    have clone : ∀ s ∈ (alloc.vec.Vec.deref d.directives).val, alloc.string.String.Insts.CoreCloneClone.clone s = ok s := fun _ _ => rfl
    have run : alloc.vec.Vec.extend_from_slice alloc.string.String.Insts.CoreCloneClone command (alloc.vec.Vec.deref d.directives) = ok after := run
    by_cases room : command.val.length + (alloc.vec.Vec.deref d.directives).val.length ≤ Usize.max
    · obtain ⟨w,ran,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec alloc.string.String.Insts.CoreCloneClone command (alloc.vec.Vec.deref d.directives) clone room)
      rw [run] at ran
      obtain rfl : after = w := by simpa using ran
      rw [is,same]; rfl
    · unfold alloc.vec.Vec.extend_from_slice at run
      rw [dite_eq_right room] at run
      simp at run

private instance : Inhabited Definition := ⟨by
  repeat' first | exact none | exact false | exact alloc.vec.Vec.new _ | constructor!⟩

/-- A definition file with one directive. -/
def example_file (directive : String) : Definition := {(default : Definition) with directives := .from [directive] (by simp; scalar_tac)}

/-- One file among the inputs and two of `/DEF:`. -/
def example_files : List (Definition × Origin) := [(example_file "a",.Positional),(example_file "b",.DefOption),(example_file "c",.DefOption)]

run_def example_merged : merge true example_files

run_def example_after : append_definition_directives (.from ["d"] (by simp; scalar_tac)) example_merged

theorem directives_example : example_after.val = ["d","b","c"] := by
  rw [directives_exact true example_files _ example_after example_merged example_merged_run example_after_run]
  simp [directives,example_files,positional,example_file]

#print axioms directives_exact
#print axioms directives_example
end PeDefinitions
