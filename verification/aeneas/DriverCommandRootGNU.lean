import DriverCommandRoot
import DriverProductionRootGNU

/-! Direct eager materialization uses DriverProductionRoot.calls. Its
identity select and extraction of the stamped objects describe the
all-direct live case. Agreement of the Rust materializer with these
operations, origin ranking and local eager reads remain external. -/
namespace LinkReference.Equivalence.DriverCommandRoot
open CoreLink (Files)
open DriverProductionCommand DriverProductionRoot DriverGnuDomain DriverStripParity
open SystemLink (Input ObjectFile)
open SystemLink.Stages (Chosen)
open bald_output_apply_types.bald_input_origin (Origin)
variable {σ ρ : Type} [bald_args.Foreign σ] [bald_output_apply_types.Foreign ρ]
  (d : CommandClaim.Driver σ)
  (parse : Bald.Settings → Nat → String → ByteArray → Option (Bald.Object ρ))
  (origin : Nat → Origin → Origin)
  {i : BaldStage.Inner} (tail : LinkRoutes.Calls (Bald.Types i ρ))
  {disk : Files} {strip : Bool} {paths : List String}

/-- Expose every residual binding operation. This statement includes a
failing comdat, globals or bind. No selected program is an input. -/
theorem selection (fit : CommandFiles.Fits disk) (h : Domain disk (argv strip paths))
    (off : tail.collects (projected strip paths) = false)
    {os : List (Bald.Object ρ)}
    (made : LinkRoutes.Ideal.objects (Bald.production (source d parse origin) tail)
      disk (argv strip paths) = some os) :
    let x := projected strip paths
    LinkRoutes.Stage.inputs (Bald.production (source d parse origin) tail) disk (argv strip paths) =
      (do
        let drop ← tail.comdat x os
        let shards ← tail.globals x os
        let binding ← tail.bind x os drop (tail.winners x os drop shards)
        return ⟨x,os,binding,tail.kept drop⟩) := by
  have cmd := frontCommand d parse origin i fit h
  unfold Bald.production at made
  rw [objects _ tail cmd] at made
  obtain ⟨us,batch,rfl⟩ := Option.map_eq_some_iff.mp made
  exact inputs _ tail cmd batch off

/-- On the same disk, construct the ordered files before binding.
MeantFor also permits duplicate and missing-symbol refusals.
The only parser obligation concerns individual reference reads.
The last implication supplies a program from successful local binding
operations and recovers each worker call from that very program. -/
theorem gnu (fit : CommandFiles.Fits disk) (h : Domain disk (argv strip paths))
    (meant : MeantFor inv disk (argv strip paths))
    (read : ∀ j (hj : j < paths.length) b f,
      disk.read paths[j] = some b → ObjectFile.read paths[j] b = .ok f →
      ∃ u, parse (projected strip paths) j paths[j] b = some u) :
    let x := projected strip paths
    let prod := Bald.production (source d parse origin) tail
    ∃ os : List (Bald.Object ρ),
      LinkRoutes.Ideal.objects prod disk (argv strip paths) = some os ∧
      os.length = paths.length ∧
      (∀ c : Chosen, ∃ src o ins,
        (job strip paths >>= System.opened).run disk = .ok (src,o,ins) ∧
        ins.length = os.length ∧
        (DriverDirectLibPair.report disk src c).files = Chosen.numbered paths ∧
        ∀ j (hj : j < paths.length), ∃ f u,
          ins[j]? = some (Input.object f) ∧ f.path = paths[j] ∧
          disk.read paths[j] = some f.bytes ∧ parse x j paths[j] f.bytes = some u ∧
          os[j]? = some (Bald.stamp origin j u) ∧
          (DriverDirectLibPair.report disk src c).files[j]? =
            some (paths[j],(paths.take j).count paths[j])) ∧
      (∀ drop shards binding, tail.collects x = false →
        tail.comdat x os = some drop → tail.globals x os = some shards →
        tail.bind x os drop (tail.winners x os drop shards) = some binding →
        ∃ p : DriverProductionRoot.Program (Bald.Types i ρ),
          LinkRoutes.Stage.inputs prod disk (argv strip paths) = some p ∧
          (Bald.asBald p).inner (i := i) = program p ∧
          Bald.asBald p = ⟨x,os,binding,tail.kept drop⟩ ∧
          ∀ j (hj : j < paths.length), ∃ b u, disk.read paths[j] = some b ∧
            parse x j paths[j] b = some u ∧
            (Bald.asBald p).files[j]? = some (Bald.stamp origin j u)) := by
  intro x prod
  let s := source d parse origin
  have cmd := frontCommand d parse origin i fit h
  obtain ⟨us,batch⟩ := batchOfReads (front := Bald.front i s) (x := x) h meant (by
    intro j hj b f found good
    obtain ⟨u,ok⟩ := read j hj b f found good
    exact ⟨Bald.stamp origin j u,congrArg (Option.map (Bald.stamp origin j)) ok⟩)
  let os := us.map Raw.object
  have made : LinkRoutes.Ideal.objects prod disk (argv strip paths) = some os := by
    unfold prod Bald.production
    rw [objects _ tail cmd,batch]
    rfl
  refine ⟨os,made,(Bald.atObject (s := s) (tail := tail) (command_eq d fit h) made).1,?_,?_⟩
  · intro c
    obtain ⟨src,o,ins,op,_,len,ids,rows⟩ := aligned tail h meant cmd made c
    refine ⟨src,o,ins,op,len,ids,?_⟩
    intro j hj
    obtain ⟨f,v,pos,slot,path,found,eager,id⟩ := rows j hj
    change (parse x j paths[j] f.bytes).map (Bald.stamp origin j) = some v at eager
    obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp eager
    exact ⟨f,u,pos,path,found,ok,slot,id⟩
  · intro drop shards binding off com glob bound
    let p : DriverProductionRoot.Program (Bald.Types i ρ) := ⟨x,os,binding,tail.kept drop⟩
    have selected : LinkRoutes.Stage.inputs prod disk (argv strip paths) = some p := by
      rw [selection d parse origin tail fit h off made]
      simp only [x] at com glob bound
      simp [com,glob,bound,p,x]
    exact ⟨p,selected,Bald.sameProgram p,rfl,
      (Bald.reached (s := s) (tail := tail) (command_eq d fit h) selected).2.2⟩

/-- Without a reference outcome, worker success on the actual bytes
suffices. The same ordered units account for the replay events and
the disk bytes, regardless of the order in which workers ran. -/
theorem materialize (fit : CommandFiles.Fits disk) (h : Domain disk (argv strip paths))
    (read : ∀ j (hj : j < paths.length) b, disk.read paths[j] = some b →
      ∃ u, parse (projected strip paths) j paths[j] b = some u) :
    let x := projected strip paths
    let prod := Bald.production (source d parse origin) tail
    ∃ us : Inputs (Bald.Object ρ),
      us.map Raw.path = paths ∧ paths.mapM disk.read = some (us.map Raw.bytes) ∧
      LinkRoutes.Ideal.objects prod disk (argv strip paths) = some (us.map Raw.object) ∧
      (∀ j (hj : j < paths.length), ∃ b u,
        disk.read paths[j] = some b ∧ parse x j paths[j] b = some u ∧
        (us.map Raw.object)[j]? = some (Bald.stamp origin j u)) ∧
      ∀ mix, LinkRoutes.Does prod mix disk (argv strip paths) (LinkRoutes.start prod)
        [.call .openInputs true,.call .select true,.call .parse true]
        {LinkRoutes.start prod with
          command := some (x,us)
          raw := some us
          objects := some (us.map Raw.object)} := by
  intro x prod
  let s := source d parse origin
  let f := Bald.front i s
  have cmd := frontCommand d parse origin i fit h
  obtain ⟨us,run,names⟩ := DirectInputOrder.expansion Raw.path (worker f disk x paths)
    (List.finRange paths.length) List.mem_finRange (by
      intro j
      obtain ⟨b,_,found,_⟩ := (operands h _ (paths.get_mem j)).read
      change disk.read paths[j.val] = some b at found
      obtain ⟨u,parsed⟩ := read j.val j.isLt b found
      have eager : f.eager x j.val paths[j.val] b = some (Bald.stamp origin j.val u) :=
        congrArg (Option.map (Bald.stamp origin j.val)) parsed
      exact ⟨⟨paths.get j,b,Bald.stamp origin j.val u⟩,
        by simp [worker,List.get_eq_getElem,found,eager]; rfl,rfl⟩)
  rw [scheduled f disk x paths _ List.mem_finRange] at run
  have made : LinkRoutes.Ideal.objects prod disk (argv strip paths) = some (us.map Raw.object) := by
    unfold prod Bald.production
    rw [objects _ tail cmd,run]
    rfl
  exact ⟨us,names,diskBytes run,made,
    (Bald.atObject (s := s) (tail := tail) (command_eq d fit h) made).2,
    fun mix => prefixRun tail mix cmd run⟩

#print axioms selection
#print axioms materialize
#print axioms gnu
end LinkReference.Equivalence.DriverCommandRoot
