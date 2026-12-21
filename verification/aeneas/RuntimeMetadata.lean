import KindSections
import CliText

/-! A named section survives strip-all exactly when its bytes occur in
the configured set. Every String stored by Rust fits the native size. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link runtime
open Wasm.Kind.Link std.collections.hash.set
namespace Wasm.Runtime

abbrev bytes := Aeneas.Std.alloc.string.String.bytes

def bounded (xs : List String) :=
  ∀ x ∈ xs, (bytes x).length ≤ Usize.max

def key (x : String) : Str :=
  if h : (bytes x).length ≤ Usize.max then Slice.from (bytes x) h else toStr ""

theorem borrow (x : String) (fit : (bytes x).length ≤ Usize.max) :
    alloc.string.String.Insts.CoreBorrowBorrowStr.borrow x = ok (key x) ∧
    CliText.bytes (key x) = bytes x := by
  have valid : key x = Slice.from (bytes x) fit := by
    unfold key
    apply dite_eq_left
  rw [valid]
  refine ⟨?_,by simp [CliText.bytes]⟩
  unfold alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  dsimp only
  exact dite_eq_left fit

def namedKey (o : Options) (query : Str) :=
  decide (CliText.bytes query ∈ o.keep_sections.keys.map bytes)

theorem lookup (o : Options) (query : Str) (fit : bounded o.keep_sections.keys) :
    HashSet.contains alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpEq
      o.keep_sections query = ok (namedKey o query) := by
  rw [HashSet.contains.spec _ _ _ _ key (fun x hx => (borrow x (fit x hx)).1) (fun _ => rfl)]
  have member : query ∈ o.keep_sections.keys.map key ↔
      CliText.bytes query ∈ o.keep_sections.keys.map bytes := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(borrow x (fit x hx)).2.symm⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,CliText.same.mpr ((borrow x (fit x hx)).2.trans h)⟩
  simp [namedKey,member]

theorem metadata (o : Options) (s : Strip) (z : Bool) (query : Str)
    (pol : o.sections = sections s z) (fit : bounded o.keep_sections.keys) :
    runtime_metadata o query = ok (!all s || namedKey o query) := by
  have strip : o.sections.strips_all = ok (all s) := by
    rw [pol]
    cases s <;> rfl
  simp only [runtime_metadata,Options.keep_metadata,strip,bind_ok,lookup o query fit]
  cases all s <;> rfl

#print axioms borrow
#print axioms lookup
#print axioms metadata
end Wasm.Runtime
