import MachoSymbolPlan
import IteratorStream
import LoopRounds
import MachoLinkBald
import Mathlib.Logic.Function.Basic

/-! What becomes of the table of definitions before the aliases: the command's aliases replace weak definitions, the image has names of its own, and numbers that nothing kept refers to go. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open IteratorStream (Reads)
open MachoLink.Bald (Sense)
namespace MachoGlobals
set_option linter.unusedSimpArgs false

variable {κ G W U I : Type} [DecidableEq κ]

def isNumber : Option Sense → Bool | some (.number _) => true | _ => false

/-- What the steps rely on. `look g` has the meaning of each name in state `g`, and `weak w` the names that are only weak. -/
structure Keeps (inst : globals.Globals G κ) (look : G → κ → Option Sense) : Prop where
  contains : ∀ g n, inst.contains g n = ok (look g n).isSome
  number : ∀ g n, inst.is_number g n = ok (isNumber (look g n))
  header : ∀ g n, ∃ g', inst.put_header g n = ok g' ∧ look g' = Function.update (look g) n (some .header)
  remove : ∀ g n, ∃ g', inst.remove g n = ok g' ∧ look g' = Function.update (look g) n none

structure KeepsWeak (inst : globals.Weak W κ) (weak : W → κ → Bool) : Prop where
  contains : ∀ w n, inst.contains w n = ok (weak w n)
  remove : ∀ w n, ∃ w', inst.remove w n = ok (weak w n,w') ∧ weak w' = Function.update (weak w) n false

variable {inst : globals.Globals G κ} {look : G → κ → Option Sense} {winst : globals.Weak W κ} {weak : W → κ → Bool} {iter : core.iter.traits.iterator.Iterator I κ}

/-- One round of a loop that goes on. -/
theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]; simp only [bind_ok]

theorem over {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_def,h]; simp only [bind_ok]

/-- **Aliases of the command take out weak definitions.** -/
theorem displace_is (copy : core.marker.Copy κ) (keeps : Keeps inst look) (weaks : KeepsWeak winst weak) {ns : List κ} {it : I} (read : Reads iter.next it ns) (g : G) (w : W) :
    ∃ g' w', globals.displace copy inst winst iter g w it = ok (g',w') ∧ (∀ n, look g' n = if n ∈ ns ∧ weak w n then none else look g n) ∧
      ∀ n, weak w' n = (weak w n && decide (n ∉ ns)) := by
  unfold globals.displace globals.displace_loop
  induction read generalizing g w with
  | @nil it j stop => exact ⟨g,w,over (by simp only [globals.displace_loop.body,stop,bind_ok,bind_tc_ok,uncurry]),by simp,by simp⟩
  | @cons it j x xs step _ ih =>
    obtain ⟨w1,out,now⟩ := weaks.remove w x
    cases b : weak w x with
    | false =>
      rw [b] at out
      obtain ⟨g',w',run,gs,ws⟩ := ih g w1
      refine ⟨g',w',(again (by simp only [globals.displace_loop.body,step,out,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false])).trans run,fun n => ?_,fun n => ?_⟩
      · rw [gs,now]; by_cases c : n = x
        · subst c; simp [b]
        · simp [c]
      · rw [ws,now]; by_cases c : n = x
        · subst c; simp [b]
        · simp [c]
    | true =>
      rw [b] at out
      obtain ⟨g1,gone,is⟩ := keeps.remove g x
      obtain ⟨g',w',run,gs,ws⟩ := ih g1 w1
      refine ⟨g',w',(again (by simp only [globals.displace_loop.body,step,out,gone,bind_ok,bind_tc_ok,uncurry,ite_true])).trans run,fun n => ?_,fun n => ?_⟩
      · rw [gs,now,is]; by_cases c : n = x
        · subst c; simp [b]
        · simp [c]
      · rw [ws,now]; by_cases c : n = x
        · subst c; simp
        · simp [c]

/-- **The names of the image.** It is an error if an object defines one of them other than weakly. -/
theorem headers_are (copy : core.marker.Copy κ) (keeps : Keeps inst look) (weaks : KeepsWeak winst weak) {ns : List κ} {it : I} (read : Reads iter.next it ns) (once : ns.Nodup) (g : G) (w : W) :
    ∃ o g', globals.define_headers copy inst winst iter g w it = ok (o,g') ∧
      (o = none ↔ ∀ n ∈ ns, look g n = none ∨ weak w n = true) ∧ (o = none → ∀ n, look g' n = if n ∈ ns then some .header else look g n) := by
  unfold globals.define_headers globals.define_headers_loop
  induction read generalizing g with
  | @nil it j stop => exact ⟨none,g,over (by simp only [globals.define_headers_loop.body,stop,bind_ok,bind_tc_ok,uncurry]),by simp,by simp⟩
  | @cons it j x xs step _ ih =>
    obtain ⟨new,once⟩ := List.nodup_cons.mp once
    by_cases clash : (look g x).isSome = true ∧ weak w x = false
    · refine ⟨some x,g,over (by simp only [globals.define_headers_loop.body,step,keeps.contains,weaks.contains,clash,bind_ok,bind_tc_ok,uncurry,ite_true,Bool.false_eq_true,ite_false]),
        ⟨fun h => (by cases h),fun h => ?_⟩,fun h => (by cases h)⟩
      rcases h x (by simp) with h | h
      · rw [h] at clash; simp at clash
      · rw [h] at clash; simp at clash
    · have fine : look g x = none ∨ weak w x = true := by
        cases a : look g x with
        | none => exact .inl rfl
        | some _ => exact .inr (by simpa [a] using clash)
      obtain ⟨g1,put,is⟩ := keeps.header g x
      obtain ⟨o,g',run,iff_,gs⟩ := ih once g1
      refine ⟨o,g',(again ?_).trans run,?_,fun h n => ?_⟩
      · rcases fine with h | h
        · simp only [globals.define_headers_loop.body,step,keeps.contains,h,put,Option.isSome_none,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false]
        · simp only [globals.define_headers_loop.body,step,keeps.contains,weaks.contains,h,put,bind_ok,bind_tc_ok,uncurry,ite_true,ite_self]
      · rw [iff_,List.forall_mem_cons]
        constructor
        · intro h; refine ⟨fine,fun n hn => ?_⟩
          have := h n hn
          rwa [is,Function.update_of_ne (fun c : n = x => new (c ▸ hn))] at this
        · intro h n hn
          rw [is,Function.update_of_ne (fun c : n = x => new (c ▸ hn))]; exact h.2 n hn
      · rw [gs h,is]; by_cases c : n = x
        · subst c; simp
        · simp [c]

/-- **Numbers that nothing kept refers to go.** -/
theorem drop_is (copy : core.marker.Copy κ) (keeps : Keeps inst look) {fn : core.ops.function.Fn U κ Bool} {u : U} {used : κ → Bool} (test : ∀ n, fn.call u n = ok (used n))
    {ns : List κ} {it : I} (read : Reads iter.next it ns) (g : G) :
    ∃ g', globals.drop_numbers copy inst fn iter g it u = ok g' ∧ ∀ n, look g' n = if n ∈ ns ∧ isNumber (look g n) ∧ used n = false then none else look g n := by
  unfold globals.drop_numbers globals.drop_numbers_loop
  induction read generalizing g with
  | @nil it j stop => exact ⟨g,over (by simp only [globals.drop_numbers_loop.body,stop,bind_ok,bind_tc_ok,uncurry]),by simp⟩
  | @cons it j x xs step _ ih =>
    by_cases goes : isNumber (look g x) = true ∧ used x = false
    · obtain ⟨g1,gone,is⟩ := keeps.remove g x
      obtain ⟨g',run,gs⟩ := ih g1
      refine ⟨g',(again (by simp only [globals.drop_numbers_loop.body,step,keeps.number,test,goes,gone,bind_ok,bind_tc_ok,uncurry,ite_true,Bool.false_eq_true,ite_false])).trans run,fun n => ?_⟩
      rw [gs,is]; by_cases c : n = x
      · subst c; simp only [Function.update_self,goes,and_self,and_true,List.mem_cons,true_or,ite_true]; simp [isNumber]
      · simp [c]
    · obtain ⟨g',run,gs⟩ := ih g
      refine ⟨g',(again ?_).trans run,fun n => ?_⟩
      · cases a : isNumber (look g x) with
        | false => simp only [globals.drop_numbers_loop.body,step,keeps.number,a,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false]
        | true =>
          have : used x = true := by simpa [a] using goes
          simp only [globals.drop_numbers_loop.body,step,keeps.number,test,a,this,bind_ok,bind_tc_ok,uncurry,ite_true]
      · rw [gs]; by_cases c : n = x
        · subst c
          have : ¬ (isNumber (look g n) = true ∧ used n = false) := goes
          simp [this]
        · simp [c]

/-- **The table before the aliases are read.** `aliases` are the command's, and `headers` the names of the image. An object defines none of these, or only weakly. `numbers` has every name whose
definition is a number. Without `-dead_strip`, all names are used. -/
theorem table_is (copy : core.marker.Copy κ) (keeps : Keeps inst look) (weaks : KeepsWeak winst weak) {fn : core.ops.function.Fn U κ Bool} {u : U} {used : κ → Bool} (test : ∀ n, fn.call u n = ok (used n))
    {aliases headers numbers : List κ} {i1 i2 i3 : I} (r1 : Reads iter.next i1 aliases) (r2 : Reads iter.next i2 headers) (r3 : Reads iter.next i3 numbers) (once : headers.Nodup) (g : G) (w : W)
    (all : ∀ n, isNumber (look g n) = true → n ∈ numbers) (free : ∀ n ∈ headers, look g n = none ∨ weak w n = true ∧ n ∉ aliases) :
    ∃ g1 w1 g2 g3, globals.displace copy inst winst iter g w i1 = ok (g1,w1) ∧ globals.define_headers copy inst winst iter g1 w1 i2 = ok (none,g2) ∧
      globals.drop_numbers copy inst fn iter g2 i3 u = ok g3 ∧
      (∀ n, n ∉ aliases → look g3 n = if n ∈ headers then some .header else if isNumber (look g n) ∧ used n = false then none else look g n) ∧
      ∀ n ∈ aliases, n ∉ headers → look g n = none ∨ weak w n = true → look g3 n = none := by
  obtain ⟨g1,w1,run1,is1,weak1⟩ := displace_is copy keeps weaks r1 g w
  obtain ⟨o,g2,run2,iff_,is2⟩ := headers_are copy keeps weaks r2 once g1 w1
  have none_ : o = none := iff_.mpr fun n hn => by
    rw [is1,weak1]
    rcases free n hn with h | ⟨h,k⟩
    · left; split
      · rfl
      · exact h
    · right; simp [h,k]
  subst none_
  obtain ⟨g3,run3,is3⟩ := drop_is copy keeps test r3 g2
  refine ⟨g1,w1,g2,g3,run1,run2,run3,fun n hn => ?_,fun n hn h gone => ?_⟩
  all_goals rw [is3,is2 rfl,is1]
  · by_cases h : n ∈ headers
    · simp [h,isNumber]
    · simp only [h,hn,false_and,ite_false,Bool.false_eq_true]
      by_cases k : isNumber (look g n) = true
      · simp [k,all n k]
      · simp [k]
  · simp only [h,hn,true_and,ite_false]
    rcases gone with e | e
    · simp [e,isNumber]
    · simp [e,isNumber]

#print axioms displace_is
#print axioms headers_are
#print axioms drop_is
#print axioms table_is
end MachoGlobals
