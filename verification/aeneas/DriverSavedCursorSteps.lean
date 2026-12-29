import DriverSavedCursorStepsBase

namespace LinkReference.Equivalence.DriverSavedCursor
open Aeneas.Control Control_bald_resolve_run
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private def route (v : View Step) (sites : List Nat) : View Nat where
  emit pc _ := if pc ∈ sites then [pc] else []
  onEdge pc c := (v.onEdge pc c).map fun _ => []

private def moves (p : List (Option Block)) (sites : List (Nat × List Nat)) :=
  sites.flatMap fun (pc,positions) =>
    positions.filterMap fun i => do
      let b ← p[pc]?.join
      b.ops[i]?

private def resetOps : Prop :=
  fn_reset.toList.take 3 = [
    some ⟨[.assign "_6" "copy (*(*_1).inputs.options).symbols.ld_lld"], .switch (.value "move _6") [("true", 3), ("false", 1)] none⟩,
    some ⟨[.assign "_8" "&(*_4)", .call "_7" "alloc::vec::{alloc::vec::Vec<T>}::len<'69, bald_resolve_types::Global<'65>, alloc::alloc::Global>(move _8)"], .jump 2⟩,
    some ⟨[.assign "(*_1).first" "move _7"], .jump 3⟩]

private def bindOps : Prop :=
  (fn_bind.toList[3]?.join.map (·.exit) =
    some (.switch (.value "move _45") [("true", 4), ("false", 10)] none)) ∧
  moves fn_bind.toList
    [(0,[35,36,37,38]),
     (1,[0,1]),
     (2,[0]),
     (3,[0]),
     (10,[0]),
     (11,[0]),
     (12,[0]),
     (34,[1,2,3]),
     (35,[0,23])] =
    [.assign "_38" "&two-phase-mut (*_1).undefined",
     .assign "_41" "copy (*_1).first",
     .assign "_43" "&(*_3)",
     .call "_42" "alloc::vec::{alloc::vec::Vec<T>}::len<'730, bald_resolve_types::Global<'726>, alloc::alloc::Global>(move _43)",
     .assign "_40" "core::ops::range::Range { start: move _41, end: move _42 }",
     .call "_39" "core::iter::traits::iterator::Iterator::map<core::ops::range::Range<usize>, bald_input_types::GlobalId, bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked, usize>[core::iter::range::{impl core::iter::traits::iterator::Iterator<A> for core::ops::range::Range<A>}<usize>[core::iter::range::{impl core::iter::range::Step for usize}], bald_input_types::{bald_input_types::GlobalId}::{impl core::ops::function::FnMut<(usize,), bald_input_types::GlobalId> for bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked}](move _40, const bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked)",
     .call "_37" "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend<'734, bald_input_types::GlobalId, alloc::alloc::Global, core::iter::adapters::map::Map<core::ops::range::Range<usize>, bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked>, core::iter::adapters::map::Map<core::ops::range::Range<usize>, bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked>>[core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}<core::iter::adapters::map::Map<core::ops::range::Range<usize>, bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked>, bald_input_types::GlobalId>[core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}<bald_input_types::GlobalId, core::ops::range::Range<usize>, bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked, usize>[core::iter::range::{impl core::iter::traits::iterator::Iterator<A> for core::ops::range::Range<A>}<usize>[core::iter::range::{impl core::iter::range::Step for usize}], bald_input_types::{bald_input_types::GlobalId}::{impl core::ops::function::FnMut<(usize,), bald_input_types::GlobalId> for bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked}]]](move _38, move _39)",
     .assign "_45" "copy (*_1).facts.may_version",
     .call "_44" "bald_resolve_symver::dynamic_defaults::{impl core::default::Default for bald_resolve_symver::dynamic_defaults::Pending}::default()",
     .drop "conditional_drop[bald_resolve_symver::dynamic_defaults::Pending::{impl core::marker::Destruct for bald_resolve_symver::dynamic_defaults::Pending}::drop_glue<'746>] (*_1).dynamic_defaults -> bb12 (unwind: bb46)",
     .assign "(*_1).dynamic_defaults" "move _44",
     .assign "_131" "&(*_1).undefined",
     .assign "_130" "&(*_131)",
     .call "_129" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'2060, bald_input_types::GlobalId, alloc::alloc::Global>(move _130)",
     .assign "_128" "&(*_129) with_metadata(read _129.metadata)",
     .call "_123" "bald_resolve_bind_undefined::classify<'3190, '3191, '3192, '3193, '3194, true>(move _124, move _125, move _128, move _132)"]

/-- Check uses of the cursor, ID vector and pending defaults throughout
all normal callback blocks, including those skipped by the selected guards.
The scanner recognizes ASCII _1).fir, _1).u and _1).dy and whole-self
borrows in the assignment, destination and drop places of this projection.
This does not check call effects or aliasing through unrelated fields. -/
private def cursorPlace (xs : List UInt8) : Bool :=
  match xs.map UInt8.toNat with
  | [49]
  | 49 :: 41 :: 46 :: 102 :: 105 :: 114 :: _
  | 49 :: 41 :: 46 :: 117 :: _
  | 49 :: 41 :: 46 :: 100 :: 121 :: _
  | 49 :: 41 :: []
  | 49 :: 41 :: 32 :: _ => true
  | _ => false

private def fields : List UInt8 → Bool
  | [] => false
  | c :: rest => (c.toNat == 95 && cursorPlace rest) || fields rest

private def tracked (s : String) := fields s.toByteArray.data.toList

private def touches : Op → Bool
  | .assign lhs rhs => tracked lhs || tracked rhs
  | .call lhs _ => tracked lhs
  | .tag s | .check s | .drop s => tracked s
  | .mention _ => false

private def accesses (p : Program) :=
  p.toList.flatMap fun b => (b.toList.flatMap (·.ops)).filter touches

private def relevant : List Op :=
  [.assign "_38" "&two-phase-mut (*_1).undefined",
   .assign "_41" "copy (*_1).first",
   .drop "conditional_drop[bald_resolve_symver::dynamic_defaults::Pending::{impl core::marker::Destruct for bald_resolve_symver::dynamic_defaults::Pending}::drop_glue<'746>] (*_1).dynamic_defaults -> bb12 (unwind: bb46)",
   .assign "(*_1).dynamic_defaults" "move _44",
   .assign "_131" "&(*_1).undefined"]

structure Operands : Prop where
  resetRoute : traces fn_reset (route resetView [0,1,2]) 10 = some [[0,1,2]]
  bindRoute : traces fn_bind (route bindView [0,1,2,3,10,11,12,34,35]) 128 =
    some [[0,1,2,3,10,11,12,34,35]]
  reset : resetOps
  bind : bindOps
  targetFrame : accesses fn_target = []
  beforeFrame : accesses fn_before = []
  aliasesFrame : accesses fn_aliases = []
  resetFrame : accesses fn_reset = [.assign "(*_1).first" "move _7"]
  bindFrame : accesses fn_bind = relevant
  afterFrame : accesses fn_after = []

private theorem targetFrame : accesses fn_target = [] := by decide +kernel
private theorem beforeFrame : accesses fn_before = [] := by decide +kernel
private theorem aliasesFrame : accesses fn_aliases = [] := by decide +kernel
private theorem resetFrame : accesses fn_reset = [.assign "(*_1).first" "move _7"] := by decide +kernel
private theorem bindFrame : accesses fn_bind = relevant := by decide +kernel
private theorem afterFrame : accesses fn_after = [] := by decide +kernel

theorem operands : Operands := by
  constructor
  · rfl
  · rfl
  · rfl
  · exact ⟨rfl,rfl⟩
  · exact targetFrame
  · exact beforeFrame
  · exact aliasesFrame
  · exact resetFrame
  · exact bindFrame
  · exact afterFrame

#print axioms operands

end LinkReference.Equivalence.DriverSavedCursor
