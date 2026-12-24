import LayoutIfuncAliases
import Straight
import SlotPlaces
/-! The two indexes of the GOT's table: words in a row for the keys that most files use, and a hash map for the others. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types
set_option linter.unusedSimpArgs false
namespace GotTables
open bald_got_key (GotEntry GotTarget)

deriving instance DecidableEq for bald_input_types.SectionRelocationId
deriving instance DecidableEq for GotTarget
deriving instance DecidableEq for GotEntry

private theorem two_eq (a c : bald_input_types.FileId) (b d : bald_input_types.SectionRelocationId) :
    (do
      let e ← bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq a c
      if e then bald_input_types.SectionRelocationId.Insts.CoreCmpPartialEqSectionRelocationId.eq b d else ok false) = ok (decide (a = c ∧ b = d)) := by
  cases b; cases d
  simp only [bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bald_input_types.SectionRelocationId.Insts.CoreCmpPartialEqSectionRelocationId.eq,
    bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,bald_input_types.RelocationId.Insts.CoreCmpPartialEqRelocationId.eq,bind_ok]
  by_cases h : a = c <;> simp [h]
  split <;> simp_all

private theorem target_eq (a b : GotTarget) : bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq,Discriminant.read_discriminant,bald_got_key.GotTarget.read_discriminant,
    bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
    bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
  split <;> simp_all

theorem key_eq (a b : GotEntry) : bald_got_key.GotEntry.Insts.CoreCmpPartialEqGotEntry.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> unfold bald_got_key.GotEntry.Insts.CoreCmpPartialEqGotEntry.eq <;>
    simp [Discriminant.read_discriminant,bald_got_key.GotEntry.read_discriminant] <;> first
      | exact target_eq _ _
      | exact (two_eq _ _ _ _).trans (by simp)

/-- The words of the dense index. -/
def words : local.Addresses → List Std.U64
  | .Global v | .ThreadOffsets v => v.val
  | .Local s => s.values.val

/-- The place in the dense index that belongs to a key, if there is one. -/
def seat : local.Addresses → GotEntry → Option Nat
  | .Global v, .Addr (.Global g) => if g.val < v.val.length then some g.val else none
  | .ThreadOffsets v, .TpOff (.Global g) => if g.val < v.val.length then some g.val else none
  | .Local s, .Addr (.Local file symbol) =>
    let n := (core.num.Usize.wrapping_sub (UScalar.cast .Usize symbol) s.first).val
    if file = s.file ∧ n < s.values.val.length then some n else none
  | _, _ => none

/-- A word that says that the key has no slot. -/
def vacant : Std.U64 := core.num.U64.MAX

/-- What the table knows about a key. -/
def found (t : GotTable) (k : GotEntry) : Option Std.U64 :=
  match t.global_addr.bind fun a => (seat a k).bind ((words a)[·]?) with
  | some w => if w = vacant then none else some w
  | none => (t.offsets.entries.find? fun e => decide (k = e.1)).map (·.2)

theorem wide (a : Std.U32) : (UScalar.cast .Usize a : Std.Usize).val = a.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := a.hBounds; have : a.val < 2^32 := this; scalar_tac)

private theorem looked (t : GotTable) (k : GotEntry) : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket GotEntry)
    bald_got_key.GotEntry.Insts.CoreCmpEq t.offsets k = ok ((t.offsets.entries.find? fun e => decide (k = e.1)).map (·.2)) :=
  std.collections.hash.map.HashMap.get.spec _ _ _ _ id (fun _ _ => rfl) (key_eq k)

private theorem address (w : AddressSlot) : AddressSlot.address w = ok (if w = vacant then none else some w) := by
  simp only [AddressSlot.address,AddressSlot.occupied,AddressSlot.EMPTY,bind_ok,core.bool.Bool.then_some,vacant]
  by_cases h : w = core.num.U64.MAX <;> simp [h]

private theorem at_ (v : alloc.vec.Vec AddressSlot) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice AddressSlot) (alloc.vec.Vec.deref v) i = ok v.val[i.val]? := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]

theorem inside {l : List Std.U64} (n : Nat) : (if n < l.length then some n else none).bind (l[·]?) = l[n]? := by
  by_cases h : n < l.length
  · simp [h]
  · simp [h,List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- The word of the dense index that belongs to a key. -/
def word (a : local.Addresses) (k : GotEntry) : Option Std.U64 := (seat a k).bind ((words a)[·]?)

theorem address_exact (a : local.Addresses) (target : GotTarget) : local.Addresses.get a target = ok (word a (.Addr target)) := by
  rcases a with v|s|v <;> rcases target with g|⟨file,symbol⟩
  · simp only [local.Addresses.get,bald_input_types.GlobalId.index,lift,bind_ok,at_,wide,word,seat,words]
    rw [inside]
  · rfl
  · simp [local.Addresses.get,local.Slots.get,local.Slots.index,core.option.Try.branch,core.option.FromResidual.from_residual,word,seat]
  · simp only [local.Addresses.get,local.Slots.get,local.Slots.index,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,bind_ok,word,seat,words]
    by_cases h : file = s.file
    · simp only [h,decide_true,core.bool.Bool.then,local.Slots.index.closure.Insts.CoreOpsFunctionFnOnceTupleUsize,
        local.Slots.index.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once,bald_input_types.SymbolId.index,lift,bind_ok,ite_true,
        core.option.Try.branch,at_,true_and]
      rw [inside]
      simp
    · simp only [h,decide_false,core.bool.Bool.then,Bool.false_eq_true,ite_false,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,false_and]
      rfl
  · rfl
  · rfl

theorem thread_exact (a : local.Addresses) (g : bald_input_types.GlobalId) : local.Addresses.thread_offset a g = ok (word a (.TpOff (.Global g))) := by
  rcases a with v|s|v
  · rfl
  · rfl
  · simp only [local.Addresses.thread_offset,bald_input_types.GlobalId.index,lift,bind_ok,at_,wide,word,seat,words]
    rw [inside]

/-- The first of the two indexes that has a place for the key decides. -/
theorem get_exact (t : GotTable) (k : GotEntry) : GotTable.get t k = ok (found t k) := by
  have map := looked t k
  have none_ (h : ∀ a, word a k = none) : found t k = (t.offsets.entries.find? fun e => decide (k = e.1)).map (·.2) := by
    unfold found
    cases t.global_addr with
    | none => rfl
    | some a => simp only [Option.bind_some]; rw [show (seat a k).bind ((words a)[·]?) = none from h a]
  have some_ (h : GotTable.get t k = (do
      let o ← (match t.global_addr with | none => ok none | some a => ok (word a k) : Result (Option AddressSlot))
      match o with
      | none => std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket GotEntry) bald_got_key.GotEntry.Insts.CoreCmpEq t.offsets k
      | some w => AddressSlot.address w)) : GotTable.get t k = ok (found t k) := by
    rw [h]
    unfold found
    cases t.global_addr with
    | none => simp only [bind_ok,Option.bind_none,map]
    | some a =>
      simp only [bind_ok,Option.bind_some]
      show _ = ok (match word a k with | some w => _ | none => _)
      cases word a k with
      | none => exact map
      | some w => exact address w
  rcases k with target|_|(g|⟨file,symbol⟩)|_|_|_|_|_|_|_|_|_
  case Addr =>
    refine some_ ?_
    simp only [GotTable.get,core.option.Option.as_ref,bind_ok]
    cases t.global_addr with
    | none => rfl
    | some a =>
      simp only [core.option.Option.and_then,GotTable.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared2BoxAddressesOptionShared3AddressSlot.call_once,address_exact]
      rfl
  case TpOff.Global =>
    refine some_ ?_
    simp only [GotTable.get,core.option.Option.as_ref,bind_ok]
    cases t.global_addr with
    | none => rfl
    | some a =>
      simp only [core.option.Option.and_then,GotTable.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2BoxAddressesOptionShared3AddressSlot.call_once,thread_exact]
      rfl
  all_goals
    rw [none_ fun a => by cases a <;> rfl]
    exact map

#print axioms get_exact
end GotTables
