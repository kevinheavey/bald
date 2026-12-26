import InputCacheWriter
import ParseRun

/-! **Telling archive members apart changes only the paths of members.** Two members of one name get different paths before a link writes its cache. The record of any
other input stays as the parser gave it. -/
open Aeneas Aeneas.Std Result
open ParseRun (same)
namespace RecordNames
open bald_input_cache_writer bald_input_cache_writer.bald_input_cache_records
variable {σ : Type} [Foreign σ]

/-- The path is one of an archive's member: it ends with a closing parenthesis. -/
def OfMember (r : Record (σ := σ)) : Prop := core.str.Str.ends_with core.str.pattern.PatternChar r.path ')' = ok true

/-- `r'` is the record `r`, perhaps with another path if it is one of a member. -/
def Renamed (r r' : Record (σ := σ)) : Prop := r' = r ∨ (OfMember r ∧ ∃ path, r' = { r with path })

private theorem set_val {T : Type} (v : Slice T) (i : Nat) (x : T) : (v.setAtNat i x).val = v.val.set i x := by simp [Slice.setAtNat]

theorem loop_renames {F : Type} (find : core.ops.function.FnMut F (Record (σ := σ)) (Option Str)) : ∀ (n : Nat) (s : Slice (Record (σ := σ))) (i : Nat) (back) (f : F) (e),
    s.val.length - i = n → rename_members_loop find ⟨s,i⟩ back f = ok e → ∃ t : core.slice.iter.IterMut (Record (σ := σ)), e = back t ∧ t.slice.val.length = s.val.length ∧
      (∀ j, j < i → t.slice.val[j]? = s.val[j]?) ∧ ∀ (j : Nat) r, i ≤ j → s.val[j]? = some r → ∃ r', t.slice.val[j]? = some r' ∧ Renamed r r' := by
  intro n
  induction n with
  | zero =>
    intro s i back f e left run
    have past : ¬ i < s.val.length := by omega
    rw [rename_members_loop,loop.eq_def] at run
    unfold rename_members_loop.body at run
    simp [core.slice.iter.IteratorIterMut.next,past] at run
    subst run
    exact ⟨_,rfl,rfl,fun _ _ => rfl,fun j r le at_ => by have := (List.getElem?_eq_some_iff.mp at_).1; omega⟩
  | succ n ih =>
    intro s i back f e left run
    have lt : i < s.val.length := by omega
    rw [rename_members_loop,loop.eq_def] at run
    unfold rename_members_loop.body at run
    obtain ⟨y,step,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨⟨o,next,put⟩,took,step⟩ := ParseRun.bind_ok.mp step
    unfold core.slice.iter.IteratorIterMut.next at took
    rw [dite_eq_left (show (⟨s,i⟩ : core.slice.iter.IterMut (Record (σ := σ))).i < s.len by simpa using lt)] at took
    cases same took
    dsimp only at step
    obtain ⟨b,ends,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨⟨g,found,put'⟩,asked,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨p,new,step⟩ := ParseRun.bind_ok.mp step
    cases same step
    dsimp only at run
    obtain ⟨t,rfl,len,low,high⟩ := ih s (i+1) _ _ _ (by omega) run
    have put_ : ∀ im r, put' r im = { im with slice := im.slice.setAtNat i r } := by
      cases b with
      | true => obtain ⟨⟨x,y⟩,_,asked⟩ := ParseRun.bind_ok.mp asked; cases same asked; exact fun _ _ => rfl
      | false => cases same asked; exact fun _ _ => rfl
    have here : s.val[i]? = some s.val[i] := List.getElem?_eq_getElem lt
    refine ⟨_,by rw [put_],by simp [set_val,len],fun j jl => ?_,fun j r le at_ => ?_⟩
    · simp only [set_val,List.getElem?_set]
      rw [ite_eq_right (by omega)]; exact low j (by omega)
    · simp only [set_val,List.getElem?_set]
      by_cases e : i = j
      · subst e
        obtain rfl := Option.some.inj (here.symm.trans at_)
        rw [ite_eq_left rfl,ite_eq_left (by omega)]
        refine ⟨_,rfl,?_⟩
        cases b with
        | true => exact .inr ⟨ends,_,rfl⟩
        | false => cases same asked; cases same new; exact .inl rfl
      · rw [ite_eq_right e]; exact high j r (by omega) at_

/-- **Every record stays, except for the paths of members.** -/
theorem renamed {F : Type} (find : core.ops.function.FnMut F (Record (σ := σ)) (Option Str)) {f : F} {l e : Slice (Record (σ := σ))} (run : rename_members find l f = ok e) :
    e.val.length = l.val.length ∧ ∀ (i : Nat) r, l.val[i]? = some r → ∃ r', e.val[i]? = some r' ∧ Renamed r r' := by
  unfold rename_members at run
  obtain ⟨⟨iter,back⟩,start,run⟩ := ParseRun.bind_ok.mp run
  cases same start
  obtain ⟨b,go,run⟩ := ParseRun.bind_ok.mp run
  cases same run
  obtain ⟨t,rfl,len,_,all⟩ := loop_renames find _ _ _ _ _ _ rfl go
  exact ⟨len,fun i r => all i r (Nat.zero_le _)⟩

#print axioms renamed
end RecordNames
