import DriverBinderResultFinish
import DriverBinderResultRows
import DriverBinderInstallControls

/-! Exercise a singleton shard and a nonempty symbol slice. Hold every
callback fixed while changing the layout, or the input section number. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderResult.Controls
open DriverDiagLive.Controls DriverBinderInstall.Controls
open bald_resolve_walk.DriverBinderResult (Numbered index_mem)
open bald_resolve_walk.DriverBinderResult.Rows (singleton accepted)
open bald_resolve_shard_state (ShardLists ShardOut gathered)
open SymbolStepCases (table reports list)
open private source initial nextRound runBind from DriverBinderResultRows
open private resolution from DriverDiagLiveControls
open private args from DriverResolutionStateControls
open private present capture single entry from DriverBinderInstallControls
attribute [local instance] instForeignUnit_driverDiagLiveControls instCallsUnit_driverDiagLiveControls
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

local instance : bald_resolve_shard_state.Foreign Unit := ⟨Unit,Unit,Unit⟩

private def row (b : Bool) : ShardOut (σ := Unit) :=
  ⟨[],alloc.vec.Vec.new _,b,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,()⟩

private def one (b : Bool) : Mid Unit := alloc.vec.Vec.from [row b] (by scalar_tac)
private def syms : Symbols := alloc.vec.Vec.from [(list [120#u8],true,false)] (by scalar_tac)
private def pred : DriverBinderQuiet.Predicate Unit := ⟨fun _ _ => ok true⟩
private def keep (_ : Unit) : Result Bool := ok true
private def state (b : Bool) := { resolution true with has_common := b }
private def fields (_ : Mid Unit) (_ : Slice Symbol) (_ : ShardLists) := ok (state true)

theorem walked (b : Bool) :
    Walked table reports (source (if b then 65522#u16 else 1#u16)) (one b) := by
  obtain ⟨out,ran,flag,_⟩ := singleton _ b rfl
  intro x hx
  change x ∈ [row b] at hx
  obtain rfl := List.mem_singleton.mp hx
  refine ⟨none,list [],initial,[],row (!b),?_⟩
  unfold shard
  apply runBind (show start initial = ok initial from by simp [start,initial,core.default.DefaultBool.default])
  rcases out with ⟨t,s,n,r⟩
  apply runBind ran
  change n.saw_common = b at flag
  change ok { row (!b) with saw_common := n.saw_common } = ok (row b)
  rw [flag]
  rfl

private theorem checkedZero : 0#usize + 0#usize = ok 0#usize := by
  obtain ⟨z,h,e⟩ := Straight.result (Std.Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
  rw [h]
  congr 1
  scalar_tac

private theorem wrappingZero : lift (Std.Usize.wrapping_add 0#usize 0#usize) = ok 0#usize := by
  have h : Std.Usize.wrapping_add 0#usize 0#usize = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [Std.Usize.wrapping_add_val_eq]
  rw [h]
  rfl

theorem resolved (b : Bool) :
    finish fields (one b) (alloc.vec.Vec.deref syms) = ok (.Ok (state b)) := by
  have joined : ∃ l, ShardLists.gather (alloc.vec.Vec.deref (one b)) = ok l := by
    let v := alloc.vec.Vec.deref (one b)
    have first := (LoopRounds.item v 0 (row b) [] rfl).1
    have last := LoopRounds.noItem v 1 rfl
    apply Exists.intro
    unfold ShardLists.gather
    apply runBind rfl
    apply runBind
    · apply nextRound
      · apply runBind first
        apply runBind (x := 0#usize)
        · solve_by_elim only [checkedZero,wrappingZero]
        apply runBind (x := 0#usize)
        · solve_by_elim only [checkedZero,wrappingZero]
        apply runBind (x := 0#usize)
        · solve_by_elim only [checkedZero,wrappingZero]
        rfl
      · apply LoopRounds.last
        apply runBind last
        rfl
    · apply runBind rfl
      apply nextRound
      · apply runBind first
        apply runBind
        · repeat' first | with_reducible rfl | with_unfolding_all apply runBind | with_unfolding_all rfl
        · rfl
      · apply LoopRounds.last
        apply runBind last
        rfl
  obtain ⟨l,ran⟩ := joined
  have flag : l.has_common = b := (gathered ran).2.2.2.trans (by cases b <;> rfl)
  simp only [finish,ran,fields,bind_ok,flag]
  rfl

theorem positive (eh : Bool) :
    closure eh (args true) pred keep capture syms (one false) (finish fields) =
      some (.Ok (resolution true)) := by
  have free : Numbered table (source 1#u16) :=
    fun _ f read _ _ _ _ _ x got => accepted.1 f (index_mem read) x (index_mem got)
  exact (fromShards free (walked false) (resolved false) eh (args true) pred keep capture rfl rfl).2.2.1

/-- The bounds predicate stays true, so the present layout gets all
the way to install. Its first name needs lookup. The partial certificate
does not establish any result for that branch. -/
theorem nowPresent (eh : Bool) :
    DriverBinderInstall.rejected present.script keep capture = ok single ∧
    closure eh present pred keep capture syms (one false) (finish fields) = none := by
  have take : DriverBinderInstall.rejected present.script keep capture = ok single := (dropped eh).2.1
  refine ⟨take,?_⟩
  have first : DriverBinderQuiet.bounds present.script pred present.relocatable (state false) =
      some ([0,1,2,3,4,13],state false) := by with_unfolding_all rfl
  have second : provide (state false) (alloc.vec.Vec.deref syms) present.ld_lld =
      some (state false,alloc.vec.Vec.deref syms) := by rw [provideEq]; rfl
  simp only [closure,defaultEq,take,Result.match.ok,resolved,DriverResolutionState.finishSites,
    Option.bind_eq_bind,Option.bind_some,DriverBinderInstall.linked,
    show continueOk (σ := Unit) (E := Unit) (.Ok (state false)) = some (state false) from rfl,
    first,second,DriverBinderInstall.nonemptyBody single entry [] rfl]

theorem nowCommon (eh : Bool) :
    closure eh (args true) pred keep capture syms (one true) (finish fields) = none := by
  have absent : (args true).script = none := rfl
  simp only [closure,defaultEq,provideEq,resolved,DriverResolutionState.finishSites,absent,DriverBinderInstall.absent,
    Result.match.ok,Option.bind_eq_bind,Option.bind_some]
  rfl

#print axioms walked
#print axioms resolved
#print axioms positive
#print axioms nowPresent
#print axioms nowCommon
end bald_undefined_diagnose.DriverBinderResult.Controls
