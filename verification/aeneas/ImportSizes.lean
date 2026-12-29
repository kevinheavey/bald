import PeImport
import ParseRun
import PartialLoop

/-! Sums of Bald's import planner, and how much the tables of all libraries take. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open PartialLoop (bound returns next_element)
open ParseRun (same branched)
namespace ImportSizes
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Library := bstr.bstr.BStr × alloc.vec.Vec Needed

theorem layout {o : Option Std.U64} {v} (h : core.option.Option.ok_or o Fault.Layout = ok (.Ok v)) : o = some v := ParseRun.supplied h

theorem add_ok {a b c : Std.U64} (ran : add a b = ok (.Ok c)) : c.val = a.val+b.val := by
  unfold add at ran
  obtain ⟨o,sum,ran⟩ := bound ran
  have := U64.checked_add_bv_spec a b
  rw [same sum,layout ran] at this
  exact this.2.1

theorem bytes_ok {extra : Std.U64} {n : Std.Usize} {w c : Std.U64} (ran : bytes_for extra n w = ok (.Ok c)) : c.val = (n.val+extra.val)*w.val := by
  unfold bytes_for at ran
  obtain ⟨i,wide,ran⟩ := bound ran
  obtain ⟨r,sum,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · obtain ⟨o,mul,ran⟩ := bound ran
    have := U64.checked_mul_bv_spec v w
    rw [same mul,layout ran] at this
    rw [this.2.1,add_ok sum,← same wide,ParseRun.widened64]
  · exact (ParseRun.residual ran).elim

/-- What the lookup tables of the libraries take, with the empty entry of each. -/
def room (w : Nat) (l : List Library) : Nat := (l.map fun g => (g.2.val.length+1)*w).sum

theorem room_append {w : Nat} {l m : List Library} : room w (l ++ m) = room w l+room w m := by simp [room]

theorem tables_ok {groups : Slice Library} {w total : Std.U64} (ran : tables_size groups w = ok (.Ok total)) : total.val = room w.val groups.val := by
  unfold tables_size at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold tables_size_loop at ran
  refine returns (fun s => s.1.slice = groups ∧ s.1.i ≤ groups.val.length ∧ s.2.val = room w.val (groups.val.take s.1.i))
    (fun r => ∀ t, r = .Ok t → t.val = room w.val groups.val) ?_ ⟨rfl,by simp,by simp [room]⟩ ran total rfl
  rintro ⟨it,size⟩ r ⟨whole,within,so_far⟩ ran
  dsimp only at whole within so_far
  unfold tables_size_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    rintro t ⟨⟩
    have := (stop rfl).1
    rw [whole] at this
    rwa [List.take_of_length_le this] at so_far
  | some g =>
    obtain ⟨here,more⟩ := go g rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨r1,one,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    obtain ⟨r2,two,ran⟩ := bound ran
    obtain ⟨cf,go2,ran⟩ := bound ran
    obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    cases same ran
    refine ⟨same_.trans whole,by dsimp only; rw [more]; exact lt,?_⟩
    dsimp only
    rw [add_ok two,bytes_ok one,so_far,more,List.take_succ_eq_append_getElem lt,room_append,is]
    simp [room]

#print axioms add_ok
#print axioms bytes_ok
#print axioms tables_ok
end ImportSizes
