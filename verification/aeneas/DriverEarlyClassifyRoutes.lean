import DriverEarlyClassify
import DriverDomainTotals
import DriverMissRefuseTrace
import DriverPairRefuseTrace

/-! Install the early result in both refusal prefixes. The two direct
fixtures use Unit for Classes. Change that field and the two calls which
mention it, keeping selection, binding and diagnostic computation intact. -/
namespace LinkReference.Equivalence.DriverEarlyClassify
open LinkRoutes DriverPairRefuseTrace DriverMissRefuseTrace

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def withClasses (i : Between) (PreClass : Type) : Between :=
  {i with Classes := Option PreClass}

variable {i : Between} {PreClass : Type}

/-- The later binning call is supplied separately. Neither prefix reaches it. -/
def install (c : Calls i.types) (project : i.Object → Input) (icf : i.Settings → Bool)
    (bin : i.Settings → List i.Object → Option PreClass → (Nat → Nat → Bool) → Option i.Bin) :
    Calls (withClasses i PreClass).types :=
  {c with
    classify := fun x us _ => classify PreClass (icf x) (us.map project)
    bin := bin}

variable {c : Calls i.types} {project : i.Object → Input} {icf : i.Settings → Bool}
  {bin : i.Settings → List i.Object → Option PreClass → (Nat → Nat → Bool) → Option i.Bin}
  {fs : CoreLink.Files} {args : List String}

theorem classifyCall (x : i.Settings) (us : List i.Object) (d : i.Dropped)
    (off : force (icf x) (us.map project) = false) (small : count (us.map project) < 8192) :
    (install c project icf bin).classify x us d = some none := by
  change classify PreClass (icf x) (us.map project) = some none
  simp [classify,off,small]

theorem duplicatePrefix (mix : Nat → List Stores → ByteArray) {x xs raw us d g}
    (h : DriverPairRefuseTrace.Prepared c fs args x xs raw us d g)
    (off : force (icf x) (us.map project) = false) (small : count (us.map project) < 8192)
    (bad : c.bind x us d (c.winners x us d g) = none) :
    let calls := install c project icf bin
    Does calls mix fs args (start calls) trace (ready calls x xs raw us d g none) ∧
      Stage.link calls fs args = none := by
  have prep : DriverPairRefuseTrace.Prepared (install c project icf bin) fs args x xs raw us d g :=
    ⟨h.opened,h.selected,h.parsed,h.dropped,h.globals⟩
  exact prep.failure mix (classifyCall _ _ _ off small) bad

def retype (PreClass : Type) (p : LinkRoutes.Program i.types) :
    LinkRoutes.Program (withClasses i PreClass).types :=
  ⟨p.settings,p.files,p.binding,p.live⟩

theorem missingPrefix {p : LinkRoutes.Program i.types}
    (selected : Stage.inputs c fs args = some p)
    (off : force (icf p.settings) (p.files.map project) = false) (small : count (p.files.map project) < 8192) :
    let calls := install c project icf bin
    Stage.inputs calls fs args = some (retype PreClass p) ∧
      Ideal.classes calls fs args = some none := by
  obtain ⟨⟨xs,cmd⟩,objs,bound,live⟩ := known selected
  let calls := install c project icf bin
  have command : Ideal.command calls fs args = some (p.settings,xs) := cmd
  have objects : Ideal.objects calls fs args = some p.files := objs
  refine ⟨LinkRoutes.program command objects bound live,?_⟩
  have binding : Ideal.binding calls fs args = some p.binding := bound
  change Ideal.classes calls fs args = some none
  cases drop : Ideal.dropped calls fs args with
  | none => simp [Ideal.binding,command,objects,drop] at binding; cases binding
  | some d =>
    simp only [Ideal.classes,command,objects,drop]
    exact classifyCall (c := c) (bin := bin) p.settings p.files d off small

/-- All headers, including section zero and non-allocated tables. -/
def ofObject (o : SystemLink.ObjectFile) : Input :=
  ⟨o.sections.toList.map (·.flags)⟩

theorem ofObject_size (o : SystemLink.ObjectFile) :
    (ofObject o).sections.length = o.sections.size := by simp [ofObject]

/-- Domain arguments bound occurrences and each ordinary reader bounds its
own table. Charged allows edits that shrink the tables before this call. -/
theorem ordinaryBatch (PreClass : Type) (us : List SystemLink.ObjectFile) (strip : Bool)
    (domain : DriverGnuDomain.Domain fs (DriverGnuDomain.argv strip (us.map (·.path))))
    (paid : ∀ u ∈ us, DriverDomainTotals.Charged fs u) :
    us.length ≤ 64 ∧ count (us.map ofObject) ≤ 4096 ∧
      classify PreClass false (us.map ofObject) = some none := by
  have direct := DriverDomainOpen.directOfDomain domain
  obtain ⟨other,ps,eq,_,few,_⟩ := domain
  have paths : us.map (·.path) = ps := by
    cases strip <;> cases other <;> simp [DriverGnuDomain.argv] at eq <;> exact eq
  rw [← paths,List.length_map] at few
  have bound := (DriverDomainTotals.aggregate direct paid).1
  have same : count (us.map ofObject) = DriverDomainTotals.sections us := by
    simp [count,DriverDomainTotals.sections,Function.comp_def,ofObject_size]
  exact ⟨few,by omega,early _ _ (by omega)⟩

/-- A successful read at every path supplies the charges, including when
the same object occurs more than once. -/
theorem ordinaryReads (PreClass : Type) (strip : Bool) {paths : List String}
    {us : List SystemLink.ObjectFile}
    (domain : DriverGnuDomain.Domain fs (DriverGnuDomain.argv strip paths))
    (read : paths.mapM (fun p => (fs.read p).bind fun b =>
      (SystemLink.ObjectFile.read p b).toOption) = some us) :
    us.length ≤ 64 ∧ count (us.map ofObject) ≤ 4096 ∧
      classify PreClass false (us.map ofObject) = some none := by
  suffices us.map (·.path) = paths ∧ (∀ u ∈ us, DriverDomainTotals.Charged fs u) from
    ordinaryBatch PreClass us strip (by rw [this.1]; exact domain) this.2
  clear domain
  induction paths generalizing us with
  | nil =>
    cases read
    exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at read
    cases disk : fs.read p with
    | none => rw [disk] at read; cases read
    | some bytes =>
      rw [disk] at read
      simp only [Option.bind_some] at read
      cases parsed : SystemLink.ObjectFile.read p bytes with
      | error => rw [parsed] at read; cases read
      | ok obj =>
        rw [parsed] at read
        cases tail : ps.mapM (fun q => (fs.read q).bind fun b =>
            (SystemLink.ObjectFile.read q b).toOption) with
        | none => rw [tail] at read; cases read
        | some rest =>
          rw [tail] at read
          cases read
          obtain ⟨_,r⟩ := SystemLink.ObjectFile.read_reads parsed
          obtain ⟨paths,paid⟩ := ih tail
          refine ⟨by rw [List.map_cons,r.path,paths],?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | h
          · exact ⟨bytes,u,by rw [r.path]; exact disk,by rw [r.path]; exact parsed,
              Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
          · exact paid u h

open DriverRouteEvidence.Witness (o1 j1)
open DriverTwicePair DriverTwicePair.Model
open SystemExample (b)

private def directBin (P : Type) (calls : Calls types.types)
    (x : Unit) (us : List SystemLink.ObjectFile) (_ : Option P) (live : Nat → Nat → Bool) :=
  calls.bin x us () live

noncomputable def direct (PreClass : Type) (calls : Calls types.types) :=
  install (i := types) calls ofObject (fun _ => j1.finish.icf.isSome) (directBin PreClass calls)

theorem icfOff : j1.finish.icf.isSome = false := by kernel_rfl

theorem directForce (us : List SystemLink.ObjectFile) :
    force j1.finish.icf.isSome (us.map ofObject) = false := by
  simp [force,icfOff]

theorem directCall (P : Type) (calls : Calls types.types) (us : List SystemLink.ObjectFile)
    (small : count (us.map ofObject) < 8192) : (direct P calls).classify () us () = some none :=
  classifyCall (c := calls) (bin := directBin P calls) (icf := fun _ => j1.finish.icf.isSome)
    () us () (directForce us) small

section
open DriverGnuDomain DriverGnuDomain.Clash
open LinkShared (second)

theorem duplicate (PreClass : Type) (mix : Nat → List Stores → ByteArray) :
    let calls := direct PreClass (stages o1.multiple)
    let argv := DriverRouteEvidence.Witness.args
    count ([a,b].map ofObject) = 12 ∧
      calls.classify () [a,b] () = some none ∧
      Does calls mix files argv (start calls) trace
        (ready calls () ["a.o","b.o"] [("a.o",second),("b.o",second)] [a,b] () (rows [a,b]) none) ∧
      Stage.link calls files argv = none := by
  have size : count ([a,b].map ofObject) = 12 := by kernel_rfl
  have small : count ([a,b].map ofObject) < 8192 := by rw [size]; decide
  have prep : DriverPairRefuseTrace.Prepared (stages o1.multiple) files DriverRouteEvidence.Witness.args ()
      ["a.o","b.o"] [("a.o",second),("b.o",second)] [a,b] () (rows [a,b]) :=
    ⟨rfl,rfl,Model.parsed o1.multiple,rfl,rfl⟩
  refine ⟨size,directCall PreClass (stages o1.multiple) [a,b] small,
    duplicatePrefix (i := types) (PreClass := PreClass) (project := ofObject)
      (bin := directBin PreClass (stages o1.multiple))
      (icf := fun _ => j1.finish.icf.isSome) mix prep (directForce [a,b]) small ?_⟩
  change (if clean (rows [a,b]) (walk o1.multiple (rows [a,b])) then
    some (walk o1.multiple (rows [a,b])) else none) = none
  rw [DriverTwicePair.observed,ordinary.2.2.2.2]
  rfl
end

section
open DriverGnuDomain.MissingPair DriverGnuDomain.MissingPair.Direct

theorem missing (PreClass : Type) (mix : Nat → List Stores → ByteArray) :
    let installed := direct PreClass calls
    let argv := DriverRouteEvidence.Witness.args
    count ([a,b].map ofObject) = 14 ∧
      Ideal.classes installed files argv = some none ∧
      ∃ s, AtCheck (retype PreClass (selected a)) s ∧
        act installed mix files argv s .undefined = some none ∧
        Does installed mix files argv (start installed)
          DriverGnuDomain.MissingPair.Direct.trace s := by
  have size : count ([a,b].map ofObject) = 14 := by kernel_rfl
  have small : count ([a,b].map ofObject) < 8192 := by rw [size]; decide
  let installed := direct PreClass calls
  let argv := DriverRouteEvidence.Witness.args
  have h : Stage.inputs installed files argv = some (retype PreClass (selected a)) ∧
      Ideal.classes installed files argv = some none :=
    missingPrefix (i := types) (PreClass := PreClass) (project := ofObject)
      (bin := directBin PreClass calls) (icf := fun _ => j1.finish.icf.isSome)
      selects (directForce [a,b]) small
  obtain ⟨fit,track,kept⟩ := checks.select _ selects
  obtain ⟨_,s,_,_,ready,step,_,_,run⟩ := diagnosed mix h.1 rfl (by rw [h.2]; rfl)
    rooted lacks fit track kept (checks.pass (selected a))
  exact ⟨size,h.2,s,ready,step,run⟩
end

#print axioms ordinaryBatch
#print axioms ordinaryReads
#print axioms classifyCall
#print axioms duplicatePrefix
#print axioms missingPrefix
#print axioms directCall
#print axioms duplicate
#print axioms missing
end LinkReference.Equivalence.DriverEarlyClassify
