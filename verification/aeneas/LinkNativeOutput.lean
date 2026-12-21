import LinkNativeCursor
import LinkNativeGroup

/-! Compute output section addresses, ends and input offsets together.
The next output starts at or after the previous output's actual end,
including the last advance in a script. -/
open Aeneas Aeneas.Std Result LinkObjects
open LinkReference.Packing
namespace LinkReference.Native
set_option maxHeartbeats 2000000

structure Section where
  addr : Nat
  stop : Nat
  zero : Bool
  entries : List Entry

def describeSection (x : Nat × Placed) : Section :=
  ⟨x.2.addr,x.2.stop,x.2.group.zero,x.2.pieces.map (describe x.2.addr x.1)⟩

def emit : Nat → Nat → List Group → Result (List Section)
  | _, _, [] => ok []
  | k, n, g :: gs => do
    let addr ← alignStart (max n (g.requested.getD 0)) g.align
    let (entries,stop) ← group addr k 0 g.parts g.padding
    let rest ← emit (k+1) stop gs
    ok (⟨addr,stop,g.zero,entries⟩ :: rest)

private theorem emit_ok (k n : Nat) (gs : List Group)
    (good : ∀ s ∈ arrange n gs, Eligible s) :
    emit k n gs = ok (((arrange n gs).indexedFrom k).map describeSection) := by
  induction gs generalizing k n with
  | nil => rfl
  | cons g gs ih =>
    rw [arrange] at good ⊢
    have h := good (locate n g) List.mem_cons_self
    have fit := lt_of_le_of_lt (advances ..) h.fits
    have start : alignStart (max n (g.requested.getD 0)) g.align = ok (locate n g).addr :=
      alignStart_ok h.power fit
    rw [emit,start,bind_ok]
    have next := ih (k+1) (locate n g).stop (fun s mem => good s (List.mem_cons_of_mem _ mem))
    rw [show g.parts = (locate n g).group.parts from rfl,
      show g.padding = (locate n g).group.padding from rfl,section_ok h k,bind_ok]
    change (Std.bind (emit (k+1) (locate n g).stop gs) fun rest => ok (⟨(locate n g).addr,
      (locate n g).stop,g.zero,(locate n g).pieces.map (describe (locate n g).addr k)⟩ :: rest)) = _
    rw [next,bind_ok]
    rfl

theorem emit_region {j : Job} (scope : Supported j) {r : Region} (inside : r ∈ regions j) (k : Nat) :
    emit k r.cursor r.run.groups = ok ((r.sections.indexedFrom k).map describeSection) := by
  apply emit_ok
  intro s mem
  apply eligible scope (s := ⟨r,s,r.fileStop,rfl⟩)
  exact List.mem_flatMap.mpr ⟨r,inside,List.mem_map_of_mem mem⟩

end LinkReference.Native
