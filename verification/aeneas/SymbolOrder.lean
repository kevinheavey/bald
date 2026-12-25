import LayoutDynInfo
import LoopRounds
import PartialLoop

/-! The order of the dynamic symbols. The hash tables cover the end of it: symbols of libraries whose address is a PLT entry here, copied variables, and
the exported symbols. So a library that looks for the address of such a function finds the PLT entry. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_dyn_info
open bald_layout_types (GlobalSet CopyRelocation)
open bald_input_types (GlobalId)
open PartialLoop (Gives)
namespace SymbolOrder
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {F : Type} (inst : core.ops.function.Fn F GlobalId Bool) (f : F)

/-- What the function answers, if it returns. -/
def Answers (is : GlobalId → Bool) : Prop := ∀ g b, inst.call f g = ok b → b = is g

theorem extended (v : alloc.vec.Vec GlobalId) (s : Slice GlobalId) :
    Gives (alloc.vec.Vec.extend_from_slice GlobalId.Insts.CoreCloneClone v s) fun w => w.val = v.val ++ s.val := by
  intro w ran
  have fits : v.val.length+s.val.length ≤ Std.Usize.max := by
    by_contra no
    simp [alloc.vec.Vec.extend_from_slice,show ¬ (v.val.length+s.val.length ≤ Std.Usize.max) from no] at ran
  obtain ⟨t,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec GlobalId.Insts.CoreCloneClone v s (fun _ _ => rfl) fits)
  rw [ran] at run
  obtain rfl : w = t := by simpa using run
  exact is

private theorem next {α : Type} {s : Slice α} {n : Nat} {x : α} {xs : List α} (rest : s.val.drop n = x :: xs) : n < s.val.length ∧ s.val.take (n+1) = s.val.take n ++ [x] := by
  have first : s.val[n]? = some x := by
    have : (s.val.drop n)[0]? = some x := by rw [rest]; rfl
    rw [List.getElem?_drop] at this; exact this
  exact ⟨(List.getElem?_eq_some_iff.mp first).1,by rw [List.take_add_one,first]; rfl⟩

/-- `append_where` adds the exports with this answer, in their order. -/
theorem filtered {out : GlobalId → Bool} (answers : Answers inst f out) (order : alloc.vec.Vec GlobalId) (exports : Slice GlobalId) (answer : Bool) :
    Gives (dynsym.append_where inst order exports answer f) fun r => r.val = order.val ++ exports.val.filter fun g => out g == answer := by
  unfold dynsym.append_where dynsym.append_where_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  refine Gives.loops (fun q => ∃ n, q.1 = ⟨exports,n⟩ ∧ n ≤ exports.val.length ∧ q.2.val = order.val ++ (exports.val.take n).filter fun g => out g == answer) ?_
    ⟨0,rfl,Nat.zero_le _,by simp⟩
  rintro ⟨it,now⟩ ⟨n,rfl,le,was⟩
  dsimp only at was ⊢
  unfold dynsym.append_where_loop.body
  cases rest : exports.val.drop n with
  | nil =>
    simp only [LoopRounds.noItem exports n rest,bind_ok,uncurry]
    have all_ : n = exports.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    rw [all_,List.take_length] at was
    exact Gives.ret was
  | cons g gs =>
    simp only [(LoopRounds.item exports n g gs rest).1,bind_ok,uncurry]
    obtain ⟨lt,more⟩ := next rest
    refine Gives.step fun b asked => ?_
    have b_ := answers g b asked
    split
    · rename_i yes
      refine Gives.step fun order' pushed => Gives.ret ⟨n+1,rfl,lt,?_⟩
      rw [PartialLoop.pushed _ pushed,was,more]
      simp [List.filter_append,← b_,yes]
    · rename_i no
      refine Gives.ret ⟨n+1,rfl,lt,?_⟩
      rw [was,more]
      simp [List.filter_append,← b_,no]

theorem copied (order : alloc.vec.Vec GlobalId) (copies : Slice CopyRelocation) :
    Gives (dynsym.append_copies order copies) fun r => r.val = order.val ++ copies.val.map (·.global) := by
  unfold dynsym.append_copies dynsym.append_copies_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  refine Gives.loops (fun q => ∃ n, q.1 = ⟨copies,n⟩ ∧ n ≤ copies.val.length ∧ q.2.val = order.val ++ (copies.val.take n).map (·.global)) ?_
    ⟨0,rfl,Nat.zero_le _,by simp⟩
  rintro ⟨it,now⟩ ⟨n,rfl,le,was⟩
  dsimp only at was ⊢
  unfold dynsym.append_copies_loop.body
  cases rest : copies.val.drop n with
  | nil =>
    simp only [LoopRounds.noItem copies n rest,bind_ok,uncurry]
    have all_ : n = copies.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    rw [all_,List.take_length] at was
    exact Gives.ret was
  | cons c cs =>
    simp only [(LoopRounds.item copies n c cs rest).1,bind_ok,uncurry]
    obtain ⟨lt,more⟩ := next rest
    refine Gives.step fun order' pushed => Gives.ret ⟨n+1,rfl,lt,?_⟩
    rw [PartialLoop.pushed _ pushed,was,more]; simp

/-- The imports that this file does not define itself: those without a PLT entry as their address, and those with one. -/
theorem grouped {defined has : GlobalId → Bool} (answers : Answers inst f defined) (set : GlobalSet) (members : ∀ g b, GlobalSet.contains set g = ok b → b = has g)
    (imports : Slice GlobalId) : Gives (dynsym.import_groups inst imports set f) fun r =>
      r.1.val = imports.val.filter (fun g => !defined g && !has g) ∧ r.2.val = imports.val.filter fun g => !defined g && has g := by
  unfold dynsym.import_groups dynsym.import_groups_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  refine Gives.loops (fun q => ∃ n, q.1 = ⟨imports,n⟩ ∧ n ≤ imports.val.length ∧ q.2.1.val = (imports.val.take n).filter (fun g => !defined g && !has g) ∧
      q.2.2.val = (imports.val.take n).filter fun g => !defined g && has g) ?_
    ⟨0,rfl,Nat.zero_le _,by simp,by simp⟩
  rintro ⟨it,u,c⟩ ⟨n,rfl,le,u_,c_⟩
  dsimp only at u_ c_ ⊢
  unfold dynsym.import_groups_loop.body
  cases rest : imports.val.drop n with
  | nil =>
    simp only [LoopRounds.noItem imports n rest,bind_ok,uncurry]
    have all_ : n = imports.val.length := Nat.le_antisymm le (List.drop_eq_nil_iff.mp rest)
    rw [all_,List.take_length] at u_ c_
    exact Gives.ret ⟨u_,c_⟩
  | cons g gs =>
    simp only [(LoopRounds.item imports n g gs rest).1,bind_ok,uncurry]
    obtain ⟨lt,more⟩ := next rest
    refine Gives.step fun b asked => ?_
    have b_ := answers g b asked
    split
    · rename_i yes
      refine Gives.ret ⟨n+1,rfl,lt,?_,?_⟩
      · rw [u_,more]; simp [List.filter_append,← b_,yes]
      · rw [c_,more]; simp [List.filter_append,← b_,yes]
    · rename_i no
      refine Gives.step fun b' asked' => ?_
      have b'_ := members g b' asked'
      split
      · rename_i yes
        refine Gives.step fun c' pushed => Gives.ret ⟨n+1,rfl,lt,?_,?_⟩
        · rw [u_,more]; simp [List.filter_append,← b_,no,← b'_,yes]
        · rw [PartialLoop.pushed _ pushed,c_,more]; simp [List.filter_append,← b_,no,← b'_,yes]
      · rename_i no'
        refine Gives.step fun u' pushed => Gives.ret ⟨n+1,rfl,lt,?_,?_⟩
        · rw [PartialLoop.pushed _ pushed,u_,more]; simp [List.filter_append,← b_,no,← b'_,no']
        · rw [c_,more]; simp [List.filter_append,← b_,no,← b'_,no']

/-- The exports that the hash tables leave out, and the others. -/
def out (unhashed : GlobalId → Bool) (any : Bool) (exports : List GlobalId) : List GlobalId := if any then exports.filter unhashed else []
def kept (unhashed : GlobalId → Bool) (any : Bool) (exports : List GlobalId) : List GlobalId := if any then exports.filter (! unhashed ·) else exports

/-- The groups in the order that `symbol_order` gives them. -/
theorem sequence {unhashed : GlobalId → Bool} (answers : Answers inst f unhashed) (undefined canonical : Slice GlobalId) (copies : Slice CopyRelocation)
    (exports : Slice GlobalId) (any : Bool) : Gives (dynsym.symbol_order inst undefined canonical copies exports any f) fun r =>
      r.val = undefined.val ++ out unhashed any exports.val ++ (canonical.val ++ copies.val.map (·.global) ++ kept unhashed any exports.val) := by
  unfold dynsym.symbol_order
  simp only [lift,bind_ok,bind_tc_ok]
  repeat refine Gives.step fun (_ : Std.Usize) _ => ?_
  refine Gives.step fun o1 a1 => ?_
  have a1 := extended _ _ o1 a1
  refine Gives.step fun o2 a2 => ?_
  have a2 : o2.val = o1.val ++ out unhashed any exports.val := by
    cases any with
    | true =>
      have := filtered inst f answers _ _ _ o2 a2
      rw [this]; simp [out]
    | false =>
      obtain rfl : o1 = o2 := by simpa using a2
      simp [out]
  refine Gives.step fun o3 a3 => ?_
  have a3 := extended _ _ o3 a3
  refine Gives.step fun o4 a4 => ?_
  have a4 := copied _ _ o4 a4
  have front : o4.val = undefined.val ++ out unhashed any exports.val ++ (canonical.val ++ copies.val.map (·.global)) := by
    rw [a4,a3,a2,a1]; simp [alloc.vec.Vec.with_capacity]
  cases any with
  | true =>
    refine Gives.imp (filtered inst f answers _ _ _) fun r is => ?_
    rw [is,front]; simp [kept]
  | false =>
    refine Gives.imp (extended _ _) fun r is => ?_
    rw [is,front]; simp [kept]

/-- The count from which Bald takes the first symbol of the hash tables covers exactly the symbols with an address in this file, and the exports that belong there. -/
theorem covered {unhashed : GlobalId → Bool} {any : Bool} {undefined canonical exports order : List GlobalId} {copies : List CopyRelocation}
    (is : order = undefined ++ out unhashed any exports ++ (canonical ++ copies.map (·.global) ++ kept unhashed any exports)) :
    order.drop (order.length - (copies.length + (exports.length - (out unhashed any exports).length) + canonical.length)) =
      canonical ++ copies.map (·.global) ++ kept unhashed any exports := by
  have count : (kept unhashed any exports).length = exports.length - (out unhashed any exports).length := by
    cases any with
    | false => simp [kept,out]
    | true =>
      have := List.length_eq_length_filter_add (l := exports) unhashed
      simp only [kept,out,ite_true]; omega
  have : order.length - (copies.length + (exports.length - (out unhashed any exports).length) + canonical.length) = (undefined ++ out unhashed any exports).length := by
    rw [is,← count]; simp; omega
  rw [this,is,List.drop_left' rfl]

#print axioms grouped
#print axioms sequence
#print axioms covered
end SymbolOrder
