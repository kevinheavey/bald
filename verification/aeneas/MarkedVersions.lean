import LayoutDynStrings
import PartialLoop

/-! GNU ld marks a version weak if the script gives it no symbols and no `.symver` names it. This changes nothing else about the records. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_layout_types (VerDef)
open PartialLoop (Gives got_mut)
namespace MarkedVersions
-- Each build leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The records say the same, but for the flag. The other flag, which marks the record of the file, stays. -/
def Marked : List VerDef → List VerDef → Prop := List.Forall₂ fun d e =>
  e.ndx = d.ndx ∧ e.hash = d.hash ∧ e.name_off = d.name_off ∧ e.parent_name_offsets = d.parent_name_offsets ∧ e.flags.val % 2 = d.flags.val % 2

theorem Marked.refl : ∀ l : List VerDef, Marked l l
  | [] => .nil
  | _ :: l => .cons ⟨rfl,rfl,rfl,rfl,rfl⟩ (Marked.refl l)

theorem Marked.trans : ∀ {a b c : List VerDef}, Marked a b → Marked b c → Marked a c
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons ⟨a1,a2,a3,a4,a5⟩ one, .cons ⟨b1,b2,b3,b4,b5⟩ two =>
    .cons ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5⟩ (Marked.trans one two)

theorem Marked.set : ∀ {l : List VerDef} {i : Nat} {d : VerDef} {flags : Std.U16}, l[i]? = some d → flags.val % 2 = d.flags.val % 2 →
    Marked l (l.set i { d with flags := flags })
  | [], _, _, _, at_, _ => by cases at_
  | x :: l, 0, d, _, at_, same => by
    obtain rfl : x = d := by simpa using at_
    exact .cons ⟨rfl,rfl,rfl,rfl,same⟩ (Marked.refl l)
  | _ :: _, i+1, _, _, at_, same => .cons ⟨rfl,rfl,rfl,rfl,rfl⟩ (Marked.set (by simpa using at_) same)

theorem with_flag (x : Std.U16) : (x ||| 2#u16).val % 2 = x.val % 2 := by
  rw [UScalar.val_or]
  exact (Nat.or_mod_two_pow (n := 1)).trans (by simp)

theorem without_flag (x : Std.U16) : (x &&& ~~~2#u16).val % 2 = x.val % 2 := by
  rw [UScalar.val_and]
  exact (Nat.and_mod_two_pow (n := 1)).trans (by
    rw [show (~~~2#u16 : Std.U16).val % 2 ^ 1 = 1 by decide,Nat.and_one_is_mod]
    omega)

/-- What `mark_empty_definitions` may change. -/
def Kept (a b : versions.Definitions) : Prop :=
  Marked a.records.val b.records.val ∧ b.exports = a.exports ∧ b.node_versions = a.node_versions ∧ b.explicit_versions = a.explicit_versions

/-- For any names of symbols, in any order. -/
theorem marked {T I : Type} (inst : core.iter.traits.collect.IntoIterator T (Slice Std.U8) I) (definitions : versions.Definitions)
    (script : bald_version_script.VersionScript (σ := σ)) (names : T) :
    Gives (versions.mark_empty_definitions inst definitions script names) fun out => Kept definitions out := by
  have same : Kept definitions definitions := ⟨.refl _,rfl,rfl,rfl⟩
  unfold versions.mark_empty_definitions
  refine Gives.step fun b _ => ?_
  split
  · exact Gives.ret same
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun iter _ => Gives.step fun ⟨definitions1,unused⟩ ran => ?_
  have first : Kept definitions definitions1 := by
    unfold versions.mark_empty_definitions_loop0 at ran
    refine Gives.loops (fun x => Kept definitions x.2.1) (post := fun x => Kept definitions x.1) ?_ same _ ran
    rintro ⟨iter,now,unused,record⟩ kept
    dsimp only at kept ⊢
    unfold versions.mark_empty_definitions_loop0.body
    refine Gives.step fun ⟨o,iter1⟩ _ => ?_
    cases o with
    | none => exact Gives.ret kept
    | some p =>
      refine Gives.step fun o1 _ => ?_
      cases o1 with
      | none => exact Gives.ret kept
      | some name_ =>
        refine Gives.step fun o2 _ => Gives.step fun b _ => Gives.step fun ⟨next,unused1,iter2⟩ ran => Gives.step fun _ _ => Gives.ret ?_
        dsimp only
        refine Gives.imp (p := fun x : versions.Definitions × _ × _ => Kept definitions x.1) ?_ (fun _ h => h) _ ran
        split
        · refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun ⟨b1,_⟩ _ => Gives.step fun ⟨next,unused1⟩ ran => Gives.ret ?_
          dsimp only
          refine Gives.imp (p := fun x : versions.Definitions × _ => Kept definitions x.1) ?_ (fun _ h => h) _ ran
          split
          · refine Gives.step fun ⟨d,put⟩ got => Gives.step fun flags or_ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ?_
            obtain ⟨at_,puts⟩ := got_mut _ got
            obtain rfl : d.flags ||| 2#u16 = flags := by simpa [lift] using or_
            refine ⟨?_,kept.2⟩
            dsimp only at at_ puts ⊢
            rw [puts]
            exact kept.1.trans (.set at_ (with_flag _))
          · exact Gives.ret kept
        · exact Gives.ret kept
  refine Gives.step fun b1 _ => ?_
  split
  · exact Gives.ret first
  refine Gives.step fun iter _ => ?_
  unfold versions.mark_empty_definitions_loop1
  refine Gives.loops (fun x => Kept definitions x.2.1) ?_ first
  rintro ⟨iter,now,unused⟩ kept
  dsimp only at kept ⊢
  unfold versions.mark_empty_definitions_loop1.body
  refine Gives.step fun ⟨o,iter1⟩ _ => ?_
  cases o with
  | none => exact Gives.ret kept
  | some name_ =>
    refine Gives.step fun _ _ => Gives.step fun ⟨o1,_⟩ _ => ?_
    cases o1 with
    | none => exact Gives.ret kept
    | some at_ =>
      -- With overflow checks there is one more step.
      refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => ?_
      first
        | refine Gives.step fun _ _ => Gives.step fun (⟨o3,_⟩ : Option Std.Usize × _) _ => ?_
        | refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun (⟨o3,_⟩ : Option Std.Usize × _) _ => ?_
      cases o3 with
      | none => exact Gives.ret kept
      | some record =>
        refine Gives.step fun mask mask_ => Gives.step fun ⟨d,put⟩ got => Gives.step fun flags and_ => Gives.step fun b _ => ?_
        obtain ⟨at_,puts⟩ := got_mut _ got
        obtain rfl : ~~~2#u16 = mask := by simpa [lift] using mask_
        obtain rfl : d.flags &&& ~~~2#u16 = flags := by simpa [lift] using and_
        dsimp only at at_ puts ⊢
        have next : Marked definitions.records.val (put { d with flags := d.flags &&& ~~~2#u16 }).val := by
          rw [puts]; exact kept.1.trans (.set at_ (without_flag _))
        split
        · exact Gives.ret ⟨next,kept.2⟩
        · exact Gives.ret ⟨next,kept.2⟩

#print axioms marked
end MarkedVersions
