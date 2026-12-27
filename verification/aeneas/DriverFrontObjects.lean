import DriverFrontObjectsReply
import DriverProductionObserveInput

/-! Use the source installed by the native arrival. The indexed
workers use the same arena and scanner. The batch exposes precisely
the two raw records, before any population load-order assignment. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverFrontObjects
open DriverFrontRoot DriverProductionRoot DriverPositiveExample
open DriverOptionsFinish (PS)
open DriverReadRanks (Context one one_ok Time)
open DriverNativeArgv (Cut)
open DriverCommandInit (Reached)
open DirectInputOrder (Index)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {ρ : Type} [bald_output_apply_types.Foreign ρ]
  {τ D R : Type} [bald_args_types.Foreign τ]
  {strip word diag banner rejected} {c : Cut D R} {r : Reached D R}
  {s t : PS Unit} {n : Usize}
  (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
  (ctx : Context Sample.World ρ)

noncomputable def command : DriverReadJoin.Command :=
  fun _ => DriverCommandRoot.command (DriverCommandRoot.quiet (driver h.joined.first))

noncomputable def source := DriverReadJoin.source (workerReader ctx) (command h)

def raw (a b : Bald.Object ρ) : Inputs (Bald.Object ρ) :=
  [⟨"a.o",PC.first,tagged ctx 0 a⟩,⟨"b.o",LinkShared.second,tagged ctx 1 b⟩]

/-- Pre-write objects are retained so either invocation of the source
parser can be recovered without inverting an overwrite of origin.rank. -/
structure Loaded (a b : Bald.Object ρ) (keys : Keys) : Prop where
  native : (source h ctx).command PC.files r.call.input.1 = some (output strip t,names)
  hash : KeysOf (σ := Sample.World) ctx.storage keys
  caller : Reply ctx 0 "a.o" PC.first 1024#u32 a keys
  callee : Reply ctx 1 "b.o" LinkShared.second 2048#u32 b keys
  workers : ∃ xs : Groups.InputsOf RankWorld, (inputs t).mapM transfer = some xs.val ∧
    List.Forall₂ Matches xs.val names ∧
    (∃ v, bald_input_rank.scan_ranks xs 0#u32 = ok v ∧ v.val = ranks) ∧
    ∀ (time : Index names → Time) (j : Index names),
      (do
        let x ← xs.val[j.val]?
        let rank ← ranks[j.val]?
        one ctx PC.files time j x rank) = (raw ctx a b)[j.val]?

private theorem key_eq {a b : Keys} (ha : KeysOf (σ := Sample.World) ctx.storage a)
    (hb : KeysOf (σ := Sample.World) ctx.storage b) : a = b := by
  obtain ⟨_,_,x,y,z⟩ := ha
  obtain ⟨_,_,x',y',z'⟩ := hb
  cases ParseRun.same (x.symm.trans x')
  cases ParseRun.same (y.symm.trans y')
  exact ParseRun.same (z.symm.trans z')

theorem loaded (wide : System.Platform.numBits = 64) (gnu : ctx.storage.parse.lld.1 = false) :
    ∃ a b keys, Loaded h ctx a b keys := by
  obtain ⟨xs,transferRun,pairs⟩ := ranked h
  have slots := scan h xs pairs
  obtain ⟨a,keys,hash,left⟩ := replyAt ctx wide gnu h.joined.domain ⟨0,by decide⟩ (b := PC.first)
    (rank := 1024#u32) rfl rfl
  obtain ⟨b,keys',hash',right⟩ := replyAt ctx wide gnu h.joined.domain ⟨1,by decide⟩ (b := LinkShared.second)
    (rank := 2048#u32) rfl rfl
  have same := key_eq ctx hash hash'
  subst keys'
  refine ⟨a,b,keys,?_,hash,left,right,xs,transferRun,pairs,slots,?_⟩
  · rw [h.start.input]
    exact h.read.root
  · intro time j
    have bound : j.val < xs.val.length := by rw [pairs.length_eq]; exact j.isLt
    have kind := (List.forall₂_iff_get.mp pairs |>.2 j.val bound j.isLt).1
    rw [List.getElem?_eq_getElem bound]
    rcases j with ⟨_ | _ | k,hk⟩
    · exact one_ok ctx time _ _ kind (b := PC.first) rfl left.written
    · exact one_ok ctx time _ _ kind (b := LinkShared.second) rfl right.written
    · simp [names] at hk

variable {h ctx} {a b : Bald.Object ρ} {keys : Keys}

theorem Loaded.tabled (w : Loaded h ctx a b keys) :
    BaldStage.Tabled (lookOf keys) (raw ctx a b |>.map Raw.object)
      [PC.first,LinkShared.second] :=
  .cons (fun f read => (w.caller.tables f read).2)
    (.cons (fun f read => (w.callee.tables f read).2) .nil)

theorem Loaded.batch (w : Loaded h ctx a b keys) (i : BaldStage.Inner) :
    DriverReadJoin.Batch (workerReader ctx) (command h) i PC.files
      (output strip t) names (raw ctx a b) := by
  have left : (source h ctx).parse (output strip t) 0 "a.o" PC.first = some a :=
    w.caller.parsed
  have right : (source h ctx).parse (output strip t) 1 "b.o" LinkShared.second = some b :=
    w.callee.parsed
  refine ⟨expand_iff.mpr ⟨rfl,?_⟩,rfl,rfl,
    .cons (fun f read => (w.caller.tables f read).1)
      (.cons (fun f read => (w.callee.tables f read).1) .nil),?_⟩
  · rintro (_ | _ | j) hj
    · exact ⟨PC.first,tagged ctx 0 a,rfl,congrArg (Option.map (tagged ctx 0)) left,rfl⟩
    · exact ⟨LinkShared.second,tagged ctx 1 b,rfl,congrArg (Option.map (tagged ctx 1)) right,rfl⟩
    · simp [names] at hj
  · rintro (_ | _ | j) hj
    · obtain ⟨f,eligible,given,_⟩ := w.caller.read
      exact ⟨PC.first,f,_,rfl,eligible,rfl,given⟩
    · obtain ⟨f,eligible,given,_⟩ := w.callee.read
      exact ⟨LinkShared.second,f,_,rfl,eligible,rfl,given⟩
    · simp [names] at hj

/-- Discharge both calls of Arrival.eager on the actual command.
The parser reads the path and bytes. Only the stamp consumes the index. -/
theorem Loaded.root (w : Loaded h ctx a b keys) {i : BaldStage.Inner}
    (tail : LinkRoutes.Calls (Bald.Types i ρ)) :
    let prod := Bald.production (source h ctx) tail
    prod.openInputs PC.files r.call.input.1 = some (output strip t,raw ctx a b) ∧
      LinkRoutes.Ideal.objects prod PC.files r.call.input.1 =
        some [tagged ctx 0 a,tagged ctx 1 b] := by
  let src := source h ctx
  have cmd : (Bald.front i src).command PC.files r.call.input.1 =
      some (output strip t,names) := w.native
  have eq := (h.eager src.parse src.origin tail).2
  have left : src.parse (output strip t) 0 "a.o" PC.first = some a := w.caller.parsed
  have right : src.parse (output strip t) 1 "b.o" LinkShared.second = some b := w.callee.parsed
  rw [left,right] at eq
  refine ⟨?_,eq⟩
  change (calls (Bald.front i src) tail).openInputs _ _ = _
  rw [opened _ _ cmd]
  exact congrArg (Option.map (output strip t,·)) (w.batch i).run

#print axioms loaded

/-- A caller holding the earlier launch can use the join without
supplying a parse or a later command. Align both returned structures
by the complete preamble and call-frame results. -/
theorem fromLaunch (start : Launch (τ := τ) strip word diag banner rejected c r)
    (wide : System.Platform.numBits = 64) (gnu : ctx.storage.parse.lld.1 = false) :
    ∃ (s : PS Unit) (n : Usize) (t : PS Unit)
      (arrived : Arrival (τ := τ) strip word diag banner rejected c r s n t),
      ∃ a b keys, Loaded arrived ctx a b keys := by
  obtain ⟨c',r',s',n',t',arrived⟩ := arrive (τ := τ) strip word diag banner rejected
  have cut := CommandSteps.of_ok (start.link.symm.trans arrived.start.link)
  subst c'
  have frame := Option.some.inj (start.reached.symm.trans arrived.start.reached)
  subst r'
  exact ⟨s',n',t',arrived,loaded arrived ctx wide gnu⟩

#print axioms fromLaunch
#print axioms Loaded.tabled
#print axioms Loaded.batch
#print axioms Loaded.root
end LinkReference.Equivalence.DriverFrontObjects
