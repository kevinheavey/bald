import Reproduce
import IteratorStream
import Straight

/-! A captured command line splits into options, each with the words it owns. Every word is in one group, in its
original place, and a delimiter that an option owns starts no literal tail. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_reproduce arguments IteratorStream
namespace ArgumentGroups
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

/-- The words of a group: an option with its values, or what follows a delimiter. -/
inductive Piece
  | option (head : Std.Str) (values : List Std.Str)
  | tail (rest : List Std.Str)

def piece : Group → Piece
  | .Words head values => .option head values.val
  | .LiteralTail rest => .tail rest.val

def Piece.words : Piece → List Std.Str
  | .option head values => head :: values
  | .tail rest => toStr "--" :: rest

/-- The split of a command line, where `count` gives the words an option owns. -/
def divided (delimiter : Bool) (count : Std.Str → Option Std.Str → Std.Usize) : List Std.Str → List Piece
  | [] => []
  | head :: rest =>
    if delimiter ∧ head = toStr "--" then [.tail rest]
    else .option head (rest.take (count head rest.head?).val) :: divided delimiter count (rest.drop (count head rest.head?).val)
termination_by words => words.length
decreasing_by simp

variable {C : Type}

theorem next_exact (inst : core.ops.function.FnOnce C (Std.Str × Option Std.Str) Std.Usize) (c : C) (count : Std.Str → Option Std.Str → Std.Usize)
    (counts : ∀ head next, inst.call_once c (head,next) = ok (count head next)) (delimiter : Bool) (words : Slice Std.Str) :
    ∃ group left, next_group inst words delimiter c = ok (group,left) ∧
      match words.val with
      | [] => group = none ∧ left = words
      | head :: rest => ∃ g, group = some g ∧
          if delimiter ∧ head = toStr "--" then piece g = .tail rest ∧ left.val = []
          else piece g = .option head (rest.take (count head rest.head?).val) ∧ left.val = rest.drop (count head rest.head?).val := by
  cases h : words.val with
  | nil =>
    have first : core.slice.Slice.split_first words = ok none := by
      unfold core.slice.Slice.split_first
      split
      · rfl
      · rename_i k; rw [h] at k; cases k
    refine ⟨none,words,?_,rfl,rfl⟩
    unfold next_group
    simp only [first,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry,bind_ok,bind_tc_ok]
  | cons head rest =>
    obtain ⟨tail,first,et⟩ : ∃ tail : Slice Std.Str, core.slice.Slice.split_first words = ok (some (head,tail)) ∧ tail.val = rest := by
      unfold core.slice.Slice.split_first
      split
      · rename_i k; rw [h] at k; cases k
      · rename_i k; rw [h] at k; cases k; exact ⟨_,rfl,Slice.from_val _ _⟩
    obtain ⟨n,en⟩ : ∃ n, n = count head rest.head? := ⟨_,rfl⟩
    have least : (core.cmp.impls.OrdUsize.min n tail.len).val = min n.val rest.length := by
      rw [← et]
      unfold core.cmp.impls.OrdUsize.min
      have l : tail.len.val = tail.val.length := rfl
      split <;> scalar_tac
    obtain ⟨a,b,cut,ea,eb⟩ : ∃ a b : Slice Std.Str, core.slice.Slice.split_at tail (core.cmp.impls.OrdUsize.min n tail.len) = ok (a,b) ∧
        a.val = rest.take n.val ∧ b.val = rest.drop n.val := by
      unfold core.slice.Slice.split_at
      rw [dite_eq_left (show (core.cmp.impls.OrdUsize.min n tail.len).val ≤ tail.val.length by rw [least,et]; exact Nat.min_le_right _ _)]
      refine ⟨_,_,rfl,?_,?_⟩
      · rw [Slice.from_val,List.splitAt_eq,least,et]; simp
      · rw [Slice.from_val,List.splitAt_eq,least,et]; simp
    have call : inst.call_once c (head,tail.val.head?) = ok n := by rw [et,en]; exact counts _ _
    unfold next_group
    by_cases d : delimiter = true ∧ head = toStr "--"
    · refine ⟨some (.LiteralTail tail),Array.to_slice (Std.Array.empty Std.Str),?_,_,rfl,?_⟩
      · simp only [first,core.option.Try.branch,core.str.traits.PartialEqStr.eq,d.1,d.2,decide_true,lift,ite_true,uncurry,bind_ok,bind_tc_ok]
      · rw [ite_eq_left d]
        exact ⟨congrArg Piece.tail et,by simp [Array.to_slice,Std.Array.empty]⟩
    · refine ⟨some (.Words head a),b,?_,_,rfl,?_⟩
      · cases delimiter with
        | false =>
          simp only [first,core.option.Try.branch,core.slice.Slice.first,core.option.Option.copied,call,cut,lift,
            Bool.false_eq_true,ite_false,uncurry,bind_ok,bind_tc_ok]
        | true =>
          have ne : ¬ head = toStr "--" := fun k => d ⟨rfl,k⟩
          simp only [first,core.option.Try.branch,core.str.traits.PartialEqStr.eq,ne,decide_false,core.slice.Slice.first,
            core.option.Option.copied,call,cut,lift,Bool.false_eq_true,ite_true,ite_false,uncurry,bind_ok,bind_tc_ok]
      · rw [ite_eq_right d,← en]
        exact ⟨congrArg (Piece.option head) ea,eb⟩

/-- Taking groups until none is left gives the whole split. -/
theorem groups_exact (inst : core.ops.function.FnOnce C (Std.Str × Option Std.Str) Std.Usize) (c : C) (count : Std.Str → Option Std.Str → Std.Usize)
    (counts : ∀ head next, inst.call_once c (head,next) = ok (count head next)) (delimiter : Bool) (words : Slice Std.Str) :
    ∃ groups, Reads (fun words => next_group inst words delimiter c) words groups ∧ groups.map piece = divided delimiter count words.val := by
  induction n : words.val.length using Nat.strongRecOn generalizing words with
  | _ n ih =>
    obtain ⟨group,left,step,spec⟩ := next_exact inst c count counts delimiter words
    cases h : words.val with
    | nil =>
      simp only [h] at spec
      exact ⟨[],.nil (spec.1 ▸ step),by simp [divided]⟩
    | cons head rest =>
      simp only [h] at spec
      obtain ⟨g,e,spec⟩ := spec
      subst e
      rw [divided]
      by_cases d : delimiter = true ∧ head = toStr "--"
      · rw [ite_eq_left d] at spec ⊢
        obtain ⟨more,reads,all⟩ := ih 0 (by rw [← n,h]; simp) left (by rw [spec.2]; rfl)
        rw [spec.2,divided] at all
        exact ⟨g :: more,.cons step reads,by rw [List.map_cons,all,spec.1]⟩
      · rw [ite_eq_right d] at spec ⊢
        obtain ⟨more,reads,all⟩ := ih _ (by rw [← n,h,spec.2]; simp) left rfl
        exact ⟨g :: more,.cons step reads,by rw [List.map_cons,all,spec.1,spec.2]⟩

/-- No word is lost, added or moved. -/
theorem division_keeps_words (delimiter : Bool) (count : Std.Str → Option Std.Str → Std.Usize) (words : List Std.Str) :
    (divided delimiter count words).flatMap Piece.words = words := by
  induction words using divided.induct delimiter count with
  | case1 => simp [divided]
  | case2 head rest d => rw [divided,ite_eq_left d]; simp [Piece.words,d.2]
  | case3 head rest d ih => rw [divided,ite_eq_right d,List.flatMap_cons,ih]; simp [Piece.words]

/-- The options whose third word is a file, and the other options with several words. -/
def Files : List Std.Str := [toStr "-sectcreate",toStr "-segcreate",toStr "-sectorder"]
def Literal : List Std.Str :=
  [toStr "-add_empty_section",toStr "-alias",toStr "-move_to_ro_segment",toStr "-move_to_rw_segment",toStr "-platform_version",
   toStr "-rename_section",toStr "-rename_segment",toStr "-sectalign",toStr "-section_order",toStr "-sectobjectsymbols",
   toStr "-seg_page_size",toStr "-segaddr",toStr "-segprot"]

private theorem distribute {p q : Prop} [Decidable p] [Decidable q] {A : Type} (a b : A) :
    (if p ∨ q then a else b) = if p then a else if q then a else b := by
  by_cases p <;> by_cases q <;> simp [*]

theorem option_role (head : Std.Str) :
    MachOOperands.for_option head = ok (if head ∈ Files then some .SectionInput else if head ∈ Literal then some .Literals else none) := by
  unfold MachOOperands.for_option
  simp only [core.str.traits.PartialEqStr.eq,decide_eq_true_eq,bind_ok,bind_tc_ok,Files,Literal,List.mem_cons,List.not_mem_nil,or_false]
  simp only [distribute,apply_ite ok]

/-- Only the third word of a file option goes to the archive. Every other word stays as it was. -/
theorem replayed_word (inst : core.ops.function.FnOnce C Std.Str Std.Str) (relocate : C) (role : MachOOperands) (index : Std.Usize) (value : Std.Str) :
    role.replay inst index value relocate =
      match role with
      | .SectionInput => if index.val = 2 then inst.call_once relocate value else ok value
      | .Literals => ok value := by
  cases role with
  | Literals => rfl
  | SectionInput =>
    by_cases h : index = 2#usize
    · simp [MachOOperands.replay,h]
    · have : ¬ index.val = 2 := fun k => h (UScalar.eq_of_val_eq k)
      simp [MachOOperands.replay,h,this]

#print axioms next_exact
#print axioms groups_exact
#print axioms division_keeps_words
#print axioms option_role
#print axioms replayed_word
end ArgumentGroups
