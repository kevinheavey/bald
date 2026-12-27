import DriverProductionRootRows
import DriverDirectInputs

/-! The direct GNU reference and the eager driver meet at each disk
occurrence, before either strict binding or the undefined-symbol check.
No reference output, successful link or witness Program is required. -/
namespace LinkReference.Equivalence.DriverProductionRoot
open CoreLink (Files Snapshot)
open DriverGnuDomain DriverStripParity
open SystemLink (Input ObjectFile)
open SystemLink.Stages (Chosen)
open LinkRoutes (Types Calls)

variable {disk : Files} {paths : List String} {strip : Bool}

/-- Even the duplicate arm, where System.program need not succeed,
provides the opening for the very same job. -/
theorem meantOpened (domain : Domain disk (argv strip paths))
    (meant : MeantFor inv disk (argv strip paths)) :
    ∃ src o inputs, (job strip paths >>= System.opened).run disk = .ok (src,o,inputs) := by
  have fromHands : ∀ j, HandsFor inv disk (argv strip paths) j →
      j = (state strip paths).job := by
    intro j h
    cases h with
    | intro _ _ interpreted _ _ _ _ =>
      rw [parsed domain] at interpreted
      cases Except.ok.inj interpreted
      rfl
  rw [exactJob domain]
  have asked : ∀ p, AsksSystemFor inv disk (argv strip paths) p →
      ∃ src o inputs, (System.opened (state strip paths).job : Snapshot _).run disk =
        .ok (src,o,inputs) := by
    rintro p ⟨hands,opened,_⟩
    rw [fromHands _ hands] at opened
    exact ⟨_,_,_,opened⟩
  rcases meant with ⟨p,h⟩ | h
  · exact asked p h
  cases h with
  | missing h _ _ _ _ => exact asked _ h
  | twice hands opened _ _ _ _ _ | lazyTwice hands opened _ _ _ _ =>
    rw [fromHands _ hands] at opened
    exact ⟨_,_,_,opened⟩

variable {T : Types} {front : Front T} {x : Settings T}

/-- On each branch, local eager success on bytes accepted by the ordinary
object reader suffices to construct the entire ordered batch. The
command and parser contracts remain independent of binding. -/
theorem batchOfReads (domain : Domain disk (argv strip paths))
    (meant : MeantFor inv disk (argv strip paths))
    (read : ∀ i (h : i < paths.length) b f,
      disk.read paths[i] = some b → ObjectFile.read paths[i] b = .ok f →
      ∃ u, front.eager x i paths[i] b = some u) :
    ∃ us, expand front disk x paths = some us := by
  obtain ⟨src,o,inputs,op⟩ := meantOpened domain meant
  have reads := (DriverDirectInputs.opens_iff domain).mp ⟨_,op⟩
  obtain ⟨us,run,_⟩ := DirectInputOrder.expansion Raw.path (worker front disk x paths)
    (List.finRange paths.length) List.mem_finRange (by
      intro i
      obtain ⟨b,f,d,good⟩ := reads _ (paths.get_mem i)
      change disk.read paths[i.val] = some b at d
      obtain ⟨u,e⟩ := read i.val i.isLt b f d good
      exact ⟨⟨paths.get i,b,u⟩,by simp [worker,List.get_eq_getElem,d,e],rfl⟩)
  rw [scheduled front disk x paths _ List.mem_finRange] at run
  exact ⟨us,run⟩

/-- Ordered occurrence correspondence with the actual list of opened
reference inputs. Quantifying over reports avoids assuming a successful
choice, a bound name, or even a nonempty report. -/
theorem aligned (tail : Calls T) (domain : Domain disk (argv strip paths))
    (meant : MeantFor inv disk (argv strip paths))
    (cmd : front.command disk (argv strip paths) = some (x,paths))
    {os : List (Object T)}
    (made : LinkRoutes.Ideal.objects (calls front tail) disk (argv strip paths) = some os)
    (c : Chosen) :
    ∃ src o inputs, (job strip paths >>= System.opened).run disk = .ok (src,o,inputs) ∧
      os.length = paths.length ∧ inputs.length = os.length ∧
      (DriverDirectLibPair.report disk src c).files = Chosen.numbered paths ∧
      ∀ i (h : i < paths.length), ∃ f u,
        inputs[i]? = some (Input.object f) ∧ os[i]? = some u ∧
        f.path = paths[i] ∧ disk.read paths[i] = some f.bytes ∧
        front.eager x i paths[i] f.bytes = some u ∧
        (DriverDirectLibPair.report disk src c).files[i]? =
          some (paths[i],(paths.take i).count paths[i]) := by
  obtain ⟨src,o,inputs,op⟩ := meantOpened domain meant
  obtain ⟨fs,eq,names,ids,_,_,rows⟩ := DriverDirectInputs.ordered domain op c
  rw [objects front tail cmd] at made
  obtain ⟨us,run,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨len,localRows⟩ := expand_iff.mp run
  refine ⟨src,o,inputs,op,by rw [List.length_map,len],?_,ids,?_⟩
  · rw [eq,List.length_map,List.length_map,len,← names,List.length_map]
  intro i h
  obtain ⟨f,pos,path,d,_,_,id⟩ := rows i h
  obtain ⟨b,u,diskRead,eager,row⟩ := localRows i h
  cases Option.some.inj (diskRead.symm.trans d)
  exact ⟨f,u,pos,by rw [List.getElem?_map,row]; rfl,path,d,eager,id⟩

#print axioms meantOpened
#print axioms batchOfReads
#print axioms aligned
end LinkReference.Equivalence.DriverProductionRoot
