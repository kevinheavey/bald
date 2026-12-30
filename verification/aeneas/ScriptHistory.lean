import ArgsState
import Straight

/-! What several linker scripts on one command line leave to do. -/
open Aeneas Aeneas.Std Result
namespace bald_args_state
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The last `--default-script` wins. LLD remembers the earlier ones in order, and GNU ld forgets them. -/
theorem default_scripts (lld : Bool) (paths : List String) (last : String) (room : paths.length ≤ Usize.max) :
    ∃ s, (paths ++ [last]).foldlM (fun slot path => DefaultScript.choose slot path lld) none = ok (some s) ∧
      s.path = last ∧ s.superseded.val = if lld then paths else [] := by
  induction paths using List.reverseRecOn generalizing last with
  | nil => exact ⟨⟨last,alloc.vec.Vec.new _⟩,by simp [DefaultScript.choose,core.option.Option.take],rfl,by cases lld <;> rfl⟩
  | append_singleton paths p ih =>
    simp only [List.length_append,List.length_singleton] at room
    obtain ⟨s,run,path,earlier⟩ := ih p (by omega)
    rw [List.foldlM_append,run]
    cases lld with
    | false => exact ⟨⟨last,alloc.vec.Vec.new _⟩,by simp [DefaultScript.choose,core.option.Option.take],rfl,rfl⟩
    | true =>
      simp only [ite_true] at earlier
      obtain ⟨v,push,is⟩ : ∃ v, alloc.vec.Vec.push s.superseded s.path = ok v ∧ v.val = s.superseded.val ++ [s.path] := by
        exact Straight.result (alloc.vec.Vec.push_spec s.superseded s.path (by rw [earlier]; omega))
      exact ⟨⟨last,v⟩,by simp [DefaultScript.choose,core.option.Option.take,push],rfl,by simp [is,earlier,path]⟩

/-- One GNU script: its INSERT commands, and whether it replaces the built-in layout, which no later script restores. -/
def script {T F : Type} (fn : core.ops.function.FnMut F T Bool) (f : F) (s : alloc.vec.Vec T × Bool × Bool) (x : List T × Bool) :
    Result (alloc.vec.Vec T × Bool × Bool) := do
  let all ← if h : (s.1.val ++ x.1).length ≤ Usize.max then ok (alloc.vec.Vec.from (s.1.val ++ x.1) h) else fail .panic
  if s.2.2 || x.2 then do
    let (kept,pending) ← require_anchors fn all s.2.1 f
    ok (kept,pending,true)
  else ok (all,s.2.1,false)

private theorem anchors_kept {T F : Type} (fn : core.ops.function.FnMut F T Bool) (f : F) (named : T → Bool)
    (call : ∀ x, fn.call_mut f x = ok (named x,f)) (all : alloc.vec.Vec T) (pending : Bool) :
    ∃ v, require_anchors fn all pending f = ok (v,pending || all.val.any named) ∧ v.val = all.val.filter named := by
  refine ⟨alloc.vec.Vec.from (all.val.filter named) ((List.length_filter_le _ _).trans all.property),?_,by simp⟩
  have any_ : all.val.any named = !(all.val.filter named).isEmpty := by
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
  rw [any_]
  simp only [require_anchors,alloc.vec.Vec.retain_filter fn _ f named call,bind_ok,bind_tc_ok]
  obtain ⟨v,made,has⟩ : ∃ v, alloc.vec.Vec.from (all.val.filter named) ((List.length_filter_le _ _).trans all.property) = v ∧
    v.val = all.val.filter named := ⟨_,rfl,by simp⟩
  rw [made,← has]
  cases e : v.val <;> cases pending <;> simp [alloc.vec.Vec.is_empty,e]

/-- Once any script replaces the layout, exactly the INSERTs that name a section remain, of whichever script, and they
wait for that section if there are any. Until then all remain and none waits. -/
theorem anchors {T F : Type} (fn : core.ops.function.FnMut F T Bool) (f : F) (named : T → Bool)
    (call : ∀ x, fn.call_mut f x = ok (named x,f)) (scripts : List (List T × Bool))
    (room : (scripts.flatMap (·.1)).length ≤ Usize.max) :
    let replaced := scripts.any (·.2)
    let inserts := scripts.flatMap (·.1)
    ∃ v, scripts.foldlM (script fn f) (alloc.vec.Vec.new T,false,false) = ok (v,replaced && inserts.any named,replaced) ∧
      v.val = if replaced then inserts.filter named else inserts := by
  induction scripts using List.reverseRecOn with
  | nil => exact ⟨alloc.vec.Vec.new T,rfl,rfl⟩
  | append_singleton scripts x ih =>
    simp only [List.flatMap_append,List.flatMap_singleton,List.length_append] at room
    obtain ⟨v,run,is⟩ := ih (by omega)
    have short : v.val.length ≤ (scripts.flatMap (·.1)).length := by
      rw [is]; split
      · exact List.length_filter_le _ _
      · exact Nat.le_refl _
    have fits : (v.val ++ x.1).length ≤ Usize.max := by rw [List.length_append]; omega
    simp only [List.foldlM_append,run,List.foldlM_cons,List.foldlM_nil,bind_ok,bind_tc_ok,script,dite_eq_left fits,
      List.any_append,List.any_cons,List.any_nil,Bool.or_false,List.flatMap_append,List.flatMap_singleton]
    obtain ⟨all,made,has⟩ : ∃ all, alloc.vec.Vec.from (v.val ++ x.1) fits = all ∧ all.val = v.val ++ x.1 := ⟨_,rfl,by simp⟩
    rw [made]
    cases before : scripts.any (·.2) <;> cases now : x.2
    · simp only [before,Bool.false_eq_true,ite_false] at is
      exact ⟨all,by simp,by simp [has,is]⟩
    all_goals
      obtain ⟨w,run',is'⟩ := anchors_kept fn f named call all (scripts.any (·.2) && (scripts.flatMap (·.1)).any named)
      rw [has] at is'
      rw [before,has] at run'
      refine ⟨w,?_,by rw [is',is]; simp [before,List.filter_append]⟩
      simp only [Bool.or_true,Bool.true_or,ite_true,run',bind_ok,bind_tc_ok]
      rw [is]
      simp only [before,ite_true,ite_false,Bool.false_eq_true,List.any_append,List.any_filter]
      simp

/-- A script with two INSERTs, then one that replaces the layout. Only the INSERT that names a section stays. -/
theorem anchors_example : ∃ v, [([1,2],false),([],true)].foldlM (script (T := Nat) ⟨⟨fun _ x => ok (decide (x = 2))⟩,fun f x => ok (decide (x = 2),f)⟩ ())
    (alloc.vec.Vec.new Nat,false,false) = ok (v,true,true) ∧ v.val = [2] :=
  anchors _ () (fun x => decide (x = 2)) (fun _ => rfl) [([1,2],false),([],true)] (by simp; scalar_tac)

#print axioms default_scripts
#print axioms anchors
#print axioms anchors_example
end bald_args_state
