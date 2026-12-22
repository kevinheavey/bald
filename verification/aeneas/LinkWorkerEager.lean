import LinkWorkerCollect
import LinkEagerInstall

/-! Specialize to the static eager projection. The callback reads
the actual resolved global. Its returned observation is the same
optional destination used by the serial address loop. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def applyGlobal (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (names : List Binding.Bytes) : Worker.Callback InputGlobal Std.U64 Destination := fun i g _ =>
  match names[i]? with
  | none => fail .arrayOutOfBounds
  | some word =>
    let target := byGlobal mode r j l word g
    ok ⟨g,address target,target⟩

def columns (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (names : List Binding.Bytes) (gs : List InputGlobal) :
    Worker.Columns InputGlobal Std.U64 Destination :=
  let records := names.zipWith (byGlobal mode r j l) gs
  ⟨gs,records.map address,records⟩

variable {r : Request} {j : Job} {l : Layout} {strict : Bool} {addr : NameAddress}
    {ps : List NamePart} {gs : Slice InputGlobal} {total : Std.U32}
    {initial : List Std.U64} {names : List Binding.Bytes} {schedule : List Worker.Iteration}

theorem serial (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (requested : Std.Usize) (len : names.length = gs.val.length)
    (space : gs.val.length ≤ initial.length) :
    Worker.Serial (Worker.config requested) [] (applyGlobal mode r j l names)
      (Worker.start gs.val initial) (columns mode r j l names gs.val) := by
  constructor
  · exact gs.property
  · intro i outside
    change gs.val.length ≤ i at outside
    have take : (initial.take gs.val.length).length ≤ i := by rw [List.length_take];omega
    have span : (names.zipWith (byGlobal mode r j l) gs.val).length ≤ i := by
      rw [List.length_zipWith];omega
    simp only [Worker.Columns.get,columns,Worker.start,List.getElem?_map,List.getElem?_eq_none span,
      List.getElem?_eq_none take,List.getElem?_replicate,ite_eq_right (Nat.not_lt.mpr outside)]
    rfl
  · intro i inside
    change i < gs.val.length at inside
    have a := List.getElem?_eq_getElem inside
    have b := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside space)
    have c := List.getElem?_eq_getElem (show i < names.length by omega)
    refine ⟨gs.val[i],initial[i]'(inside.trans_le space),none,?_,?_⟩
    · simp only [Worker.Columns.get,Worker.start,List.getElem?_replicate,List.getElem?_take,
        ite_eq_left inside,a,b]
    · simp only [Worker.marked,List.getElem?_nil,Option.any_none,Bool.false_eq_true,ite_false]
      let target := byGlobal mode r j l (names[i]'(by omega)) gs.val[i]
      refine ⟨⟨gs.val[i],address target,target⟩,?_,?_⟩
      · rw [applyGlobal,c]
      · simp only [Worker.Columns.get,columns,Worker.Row.words,List.getElem?_map,
          List.getElem?_zipWith,a,c]
        rfl

theorem parallel (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (requested : Std.Usize) (len : names.length = gs.val.length)
    (space : gs.val.length ≤ initial.length)
    (order : schedule.Perm (Worker.tasks (Worker.config requested).width gs.val.length)) :
    Worker.collect requested [] (applyGlobal mode r j l names) gs.val initial schedule =
      ok (columns mode r j l names gs.val) :=
  Worker.collect_all (serial mode r j l requested len space) space order

end LinkReference.Eager
