import Control_bald_script_rejected
import UndefinedDiagnose

/-! Normal ULLBC for bald_script_rejected::install. Interpret its
Vec operations with the pinned Aeneas library. Cut a nonempty traversal
at the first lookup. No such cut is enabled on exhaustion. -/
open Aeneas Aeneas.Std Result Aeneas.Control Control_bald_script_rejected
namespace bald_undefined_diagnose.DriverBinderInstall
open bald_resolve_types (Resolution RejectedSymbol)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

abbrev Item := alloc.vec.Vec Std.U8 × RejectedSymbol
abbrev Names := alloc.vec.Vec Item

/-- Decode the actual moves to _3 and _5, two-phase borrow and call
returning _6. Reject changes to either call or the switched place. -/
private def prefixBlocks : List (Option Block) := [
    some ⟨[.assign "_4" "move _1", .call "_3" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<T, alloc::vec::into_iter::IntoIter<T, A>> for alloc::vec::Vec<T>}::into_iter<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol), alloc::alloc::Global>(move _4)"], .jump 1⟩,
    some ⟨[.assign "_5" "move _3"], .jump 2⟩,
    some ⟨[.assign "_8" "&mut _5", .assign "_7" "&two-phase-mut (*_8)", .call "_6" "alloc::vec::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::into_iter::IntoIter<T, A>}::next<'35, (alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol), alloc::alloc::Global>(move _7)"], .jump 3⟩,
    some ⟨[], .switch (.variant "_6") [("core::option::Option::None", 4), ("core::option::Option::Some", 9)] none⟩]

def read (p : Program) (names : Names) :
    Result (Option Item × alloc.vec.into_iter.IntoIter Item) := do
  if p.toList.take 4 = prefixBlocks then
    let it ← alloc.vec.IntoIteratorVec.into_iter names
    alloc.vec.into_iter.IteratorIntoIter.next it
  else fail .panic

/-- The only branch before return or lookup is on next's discriminant. -/
def view (item : Option Item) : View Nat where
  emit := fun pc _ => [pc]
  stop := fun pc => item.isSome && pc == 10
  onEdge := fun pc edge =>
    if pc = 3 then
      let arm := if item.isSome then "core::option::Option::Some" else "core::option::Option::None"
      if edge = .arm arm then some [] else none
    else some []

def exhausted := [0,1,2,3,4,5,6,7,8]
def populated := [0,1,2,3,9,10]

theorem exhaustedTrace : traces fn_install (view none) 10 = some [exhausted] := by rfl

theorem populatedTrace (x : Item) : traces fn_install (view (some x)) 10 = some [populated] := by rfl

/-- Closure check for the complete normal return language, no stopping
point or iteration bound on the executions admitted by Returns. -/
theorem normal (word : List Nat) : Returns fn_install (view none) word ↔ word = exhausted := by
  rw [traces_exact exhaustedTrace,List.mem_singleton]

theorem first (xs : Names) :
    read fn_install xs = alloc.vec.into_iter.IteratorIntoIter.next xs := by
  have prefixEq : fn_install.toList.take 4 = prefixBlocks := rfl
  simp only [read,prefixEq,ite_true,alloc.vec.IntoIteratorVec.into_iter]
  apply bind_ok

theorem nextNone (xs : Names) (it : alloc.vec.into_iter.IntoIter Item) :
    read fn_install xs = ok (none,it) ↔ xs.val = [] ∧ it = xs := by
  rw [first]; unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i h
    simp only [ok.injEq,h,true_and]
    exact ⟨fun e => (congrArg Prod.snd e).symm, fun e => by cases e; rfl⟩
  · rename_i h
    simp [h]
    intro e; cases e

/-- All instructions after the None edge, including the conditional
drops. Only _0, the option, the iterator temporaries and the input Vec
occur. In particular there is neither a call nor any use of _2. -/
def cleanup : List (Option Block) := [
  some ⟨[.assign "_0" "()", .drop "conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'43, (alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>] _6 -> bb5 (unwind: bb29)"], .jump 5⟩,
  some ⟨[.drop "conditional_drop[alloc::vec::into_iter::IntoIter::{impl core::marker::Destruct for alloc::vec::into_iter::IntoIter<T, A>}::drop_glue<'56, (alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol), alloc::alloc::Global>] _5 -> bb6 (unwind: bb30)"], .jump 6⟩,
  some ⟨[.drop "conditional_drop[alloc::vec::into_iter::IntoIter::{impl core::marker::Destruct for alloc::vec::into_iter::IntoIter<T, A>}::drop_glue<'58, (alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol), alloc::alloc::Global>] _3 -> bb7 (unwind: bb34)"], .jump 7⟩,
  some ⟨[.drop "conditional_drop[alloc::vec::Vec::{impl core::marker::Destruct for alloc::vec::Vec<T>}::drop_glue<'59, (alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol), alloc::alloc::Global>] _1 -> bb8 (unwind: bb35)"], .jump 8⟩,
  some ⟨[], .ret⟩]

theorem noAccess (word : List Nat) (h : Returns fn_install (view none) word) :
    (word.drop 4).map (fun pc => fn_install[pc]?.join) = cleanup := by
  rw [(normal _).mp h]; rfl

variable {σ : Type} [Foreign σ]

/-- Partial writeback for the projected Unit call. Only finish when
the control graph certifies a unique complete return and every block
after the switch consists of the checked local cleanup above. In all
other cases leave the projection undefined, including a lookup. -/
def execute (p : Program) (names : Names) (arg : Resolution (σ := σ)) :
    Result (Option (Resolution (σ := σ))) := do
  let (item,_) ← read p names
  match traces p (view item) 10 with
  | some [word] =>
    if word.take 4 = [0,1,2,3] ∧ (word.drop 4).map (fun pc => p[pc]?.join) = cleanup then
      ok (some arg)
    else ok none
  | _ => ok none

theorem emptyBody (arg : Resolution (σ := σ)) :
    execute fn_install (alloc.vec.Vec.new Item) arg = ok (some arg) := by
  have next := (nextNone (alloc.vec.Vec.new Item) (alloc.vec.Vec.new Item)).mpr ⟨rfl,rfl⟩
  simp only [execute,next,bind_ok]
  rfl

/-- A single name takes the borrow of _2 and calls lookup_idx. -/
theorem lookupReached (x : Item) :
    Returns fn_install (view (some x)) populated ∧
    (populated.drop 4).map (fun pc => fn_install[pc]?.join) = [
      some ⟨[.assign "_9" "move (_6 as variant core::option::Option::Some)._0.0", .assign "_10" "copy (_6 as variant core::option::Option::Some)._0.1", .assign "_12" "&(*_2)", .assign "_16" "&_9", .assign "_15" "&(*_16)", .call "_14" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'42, u8, alloc::alloc::Global>(move _15)"], .jump 10⟩,
      some ⟨[.assign "_13" "&(*_14) with_metadata(read _14.metadata)", .call "_11" "bald_resolve_types::{bald_resolve_types::Resolution<'link>}::lookup_idx<'48, '54, '55>(move _12, move _13)"], .jump 11⟩] :=
  ⟨(traces_exact (populatedTrace x) _).mpr List.mem_cons_self,rfl⟩

theorem nextSome (xs : Names) (x : Item) (tail : List Item) (h : xs.val = x :: tail) :
    ∃ it, read fn_install xs = ok (some x,it) := by
  rw [first]; unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all
  exact ⟨_,rfl⟩

theorem nonemptyBody (xs : Names) (x : Item) (tail : List Item) (h : xs.val = x :: tail)
    (arg : Resolution (σ := σ)) : execute fn_install xs arg = ok none := by
  obtain ⟨it,hit⟩ := nextSome xs x tail h
  simp only [execute,hit,bind_ok]
  rfl

#print axioms normal
#print axioms nextNone
#print axioms noAccess
#print axioms emptyBody
#print axioms lookupReached
#print axioms nextSome
#print axioms nonemptyBody
end bald_undefined_diagnose.DriverBinderInstall
