import BaldDriver
import DriverCallerProviders
import DriverDiagClosedWalk
import DriverSuccessGatesBinding

/-! Specialize the provider and ordered-binding arguments of
DriverSuccessGates.driver before the walk. After settlement, recover the
actual diagnostic resolution cells, including equality of the two IDs.
The translated walks, settlement and copying into this job are still
required. No winning global, ID or source is supplied by the caller. -/
namespace LinkReference.Equivalence.DriverCallerProviders
open Aeneas Aeneas.Std BindFinish DriverResolvedStrong
open DriverSuccessGates (Names binding row)
open DriverProductionRefusal (Job)
open DriverBindOrdinary.Pair (chosen)
open DriverPositiveExample.PC (program)
open Relr.Elf.Objects (FileInfo)
open SystemLink.Stages (Chosen)
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {infos : Nat → FileInfo} {raw : List ByteArray}

theorem decode (order : raw = buffers) (rows : Rows chosen.files raw infos) :
    Decoded buffers infos := by
  subst raw
  intro a lt
  obtain ⟨b,_,_,pos,_,_,read,_⟩ := rows.reads a lt
  exact ⟨b,pos,read⟩

theorem Provider.sole {n f} (p : Provider infos n f) : Sole chosen n f 1 :=
  ⟨p.strong,p.unique,p.section_,p.ordinary⟩

variable {σ ρ α δ : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  {inputs : bald_resolve_walk.Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents}
  {us : List (BaldStage.Parsed α)} {m : BaldStage.Match}

theorem before {content} (order : raw = buffers)
    (d : DirectRows inputs content infos us m raw chosen.files) (other : Chosen) :
    DriverDiagClosed.Providers chosen program other infos ∧
      ∀ f < inputs.files.val.length, LinkObjects.orderedBindings (infos f) = true := by
  have h := decode order d.rows
  refine ⟨⟨?_,?_⟩,fun f lt => (h.rows (d.size.symm ▸ lt)).1⟩
  · intro k mem
    obtain ⟨f,p⟩ := h.used other k mem
    exact ⟨f,1,p.sole⟩
  · intro a lt i z atRow global _ _
    obtain ⟨f,p,_⟩ := h.nonlocalRow lt atRow global
    exact ⟨f,1,p.sole⟩

private theorem splitAtOne (h : Decoded buffers infos)
    {content} (d : DirectRows inputs content infos us m raw chosen.files)
    {a : Nat} (lt : a < chosen.files.size) {u} (pos : us[a]? = some u) :
    u.file.first_global.val = 1 := by
  have slot : m.slots[a]? = some a := by
    rw [d.slots,List.getElem?_range (by rw [← d.length,← d.rows.size]; exact lt)]
  obtain ⟨_,_,_,atFile,_,_,_,obj⟩ := d.together.file a a _ slot
    (List.getElem?_eq_getElem (d.size ▸ lt))
  cases Option.some.inj (atFile.symm.trans pos)
  obtain ⟨ordered,_,rows⟩ := h.rows lt
  have null : (infos a).symbols[0]? = some zero := by
    rw [← Array.getElem?_toList,rows]; split <;> rfl
  have defined : ∃ z, (infos a).symbols[1]? = some z ∧ z.binding = 1 := by
    rw [← Array.getElem?_toList,rows]
    split
    · exact ⟨start,rfl,rfl⟩
    · exact ⟨target,rfl,rfl⟩
  obtain ⟨z,hit,one⟩ := defined
  have lo := (obj.reads.globals ordered _ _ null).mp rfl
  have hi := (obj.reads.globals ordered _ _ hit).not.mp (by rw [one]; decide)
  omega

variable {convert : Names δ α} {job : Job δ}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {route : List Nat → Nat}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}

/-- Offsets are in the nonlocal suffix, while source.sym is an absolute
symbol index. The lookup reads the unconverted resolution. -/
def Cell (job : Job δ) (file offset : Nat) (id : Std.U32) : Prop :=
  ∃ ids, job.res.file_globals.val[file]? = some ids ∧ ids.val[offset]? = some id

private theorem cell (h : Decoded buffers infos)
    {content} (d : DirectRows inputs content infos us m raw chosen.files)
    {a i : Nat} (lt : a < chosen.files.size) {x}
    (hit : (binding convert job).of us a i = some x) :
    ∃ id g, Cell job a (i - 1) id ∧ job.res.globals.val[id.val]? = some g ∧
      row convert g = x := by
  simp only [BaldStage.Binding.of,binding,Option.bind_eq_bind] at hit
  obtain ⟨u,pos,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest
  · contradiction
  obtain ⟨_,file,rest⟩ := Option.bind_eq_some_iff.mp rest
  rw [List.getElem?_map] at file
  obtain ⟨ids,atFile,rfl⟩ := Option.map_eq_some_iff.mp file
  obtain ⟨id,atId,atGlobal⟩ := Option.bind_eq_some_iff.mp rest
  rw [splitAtOne h d lt pos] at atId
  rw [List.getElem?_map] at atGlobal
  obtain ⟨g,mem,eq⟩ := Option.map_eq_some_iff.mp atGlobal
  exact ⟨id,g,⟨ids,atFile,atId⟩,mem,eq⟩

def Published (convert : Names δ α) (job : Job δ) (us : List (BaldStage.Parsed α)) : Prop :=
    ∃ id g src, Cell job 0 1 id ∧ Cell job 1 0 id ∧ job.res.globals.val[id.val]? = some g ∧
      (binding convert job).of us 0 DriverHomePair.pc32.symbol = some (row convert g) ∧
      (binding convert job).of us 1 1 = some (row convert g) ∧
      Spells (row convert g) target.name ∧ g.rank.val = 3 ∧
      g.def = .Section src ∧ src.file.val = 1 ∧ src.sym.val = 1

theorem lookup (order : raw = buffers)
    (run : Run spell inputs on infos route read shown raw us m (binding convert job) chosen.files) :
    Published convert job us := by
  have d := run.direct 0 (by decide)
  have h := decode order d.rows
  have l : 0 < chosen.files.size := by rw [size]; decide
  have r : 1 < chosen.files.size := by rw [size]; decide
  have use : (infos 0).symbols[2]? = some demand := by
    rw [← Array.getElem?_toList,(h.rows l).2.2]; rfl
  have defn : (infos 1).symbols[1]? = some target := by
    rw [← Array.getElem?_toList,(h.rows r).2.2]; rfl
  have single := h.pc32.unique
  obtain ⟨x,hx,_,sx,rank,source⟩ := run.cover r defn rfl (by decide) single l use (by decide) rfl
  obtain ⟨y,hy,_,sy,_⟩ := run.cover r defn rfl (by decide) single r defn (by decide) rfl
  obtain ⟨i,g,ci,gi,rfl⟩ := cell h d l hx
  obtain ⟨k,v,ck,vk,rfl⟩ := cell h d r hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,settled,copy⟩ := run.finished
  obtain ⟨_,a,sa⟩ := (copy.spells i.val target.name).mpr
    ⟨_,by simp [binding,gi],sx⟩
  obtain ⟨_,b,sb⟩ := (copy.spells k.val target.name).mpr
    ⟨_,by simp [binding,vk],sy⟩
  have same : i = k := UScalar.eq_of_val_eq (BindFinish.once settled.tabled a b (sa.trans sb.symm))
  subst k
  cases Option.some.inj (gi.symm.trans vk)
  have no : ¬bald_resolve_assign.Three target.name := by
    unfold bald_resolve_assign.Three; decide +kernel
  obtain ⟨_,src,eq,file,sym⟩ := source.resolve_left fun p => no p.1
  change DriverSuccessGates.definition g.def = .Section src at eq
  change g.rank = 3#u8 at rank
  cases e : g.def <;> simp [e,DriverSuccessGates.definition] at eq
  cases eq
  exact ⟨i,g,_,ci,ck,gi,hx,hy,sx,by rw [rank]; rfl,e,file,sym⟩

open DriverProductionObserve (Native Intake)
open DriverProductionRoot (Raw)

/-- At the very population used by the native caller, supply the gate
arguments independent of settlement. The same rows suffice to read back
the returned job when the walks and finish contracts are discharged. -/
theorem callerTables {i : BaldStage.Inner} {ε G P R D L : Type}
    {r : Native (i.types α) ε G P R D L} {fs : CoreLink.Files} {g : G} {pop : P}
    {x : BaldStage.Settings}
    {command : CoreLink.Files → List String → Option (BaldStage.Settings × List String)}
    {parse : BaldStage.Settings → Nat → String → ByteArray → Option (BaldStage.Parsed α)}
    {stamp : Nat → BaldStage.Parsed α → BaldStage.Parsed α}
    (reads : DriverScopeDisk.Reads fs .caller)
    (intake : Intake r (DriverCallerSelection.eagerFront command parse stamp) fs x)
    (opened : r.expand fs DriverFreshExits.argv = .ok g) (loaded : r.load g = .ok pop)
    (direct : ∀ sh < 16, DirectRows inputs (on sh) infos (r.objects pop) m
      ((intake.raw g).map Raw.bytes) chosen.files) (other : Chosen)
    (convert : Names δ α) (job : Job δ) :
    (intake.raw g).map Raw.path = (chosen.files.map (·.path)).toList ∧
    r.objects pop = (intake.raw g).map Raw.object ∧
    DriverDiagClosed.Providers chosen program other infos ∧
    (∀ f < inputs.files.val.length, LinkObjects.orderedBindings (infos f) = true) ∧
    (inputs.policy.lld_duplicates = false → (∀ n, route n < 16) →
      (∀ sh < 16, bald_resolve_walk.Occurs inputs (on sh) infos route sh) →
      (∀ sh < 16, DriverDiagClosed.WalkJob inputs (on sh) infos read (shown sh)) →
      Finish spell inputs on read shown (r.objects pop) (binding convert job) →
      Published convert job (r.objects pop)) := by
  obtain ⟨paths,order,objects⟩ := batch (T := i.types α) reads intake opened loaded
  obtain ⟨providers,ordered⟩ := before order (direct 0 (by decide)) other
  refine ⟨paths,objects,providers,ordered,?_⟩
  intro policy small occurs jobs finish_
  exact lookup order (spell := spell) (route := route) (infos := infos) (inputs := inputs)
    (on := on) (read := read) (shown := shown) (m := m)
    ⟨policy,small,direct,occurs,fun sh lt => (jobs sh lt).reached,finish_⟩

/-- Even two copies of an identical global in distinct slots would
violate the numbered lookup established above. -/
theorem Published.sameId (p : Published convert job us) {a b}
    (use : Cell job 0 1 a) (definition : Cell job 1 0 b) : a = b := by
  have unique {f k i j} (x : Cell job f k i) (y : Cell job f k j) : i = j := by
    obtain ⟨_,pos,hit⟩ := x
    obtain ⟨_,pos',hit'⟩ := y
    cases Option.some.inj (pos.symm.trans pos')
    exact Option.some.inj (hit.symm.trans hit')
  obtain ⟨_,_,_,left,right,_⟩ := p
  exact (unique use left).trans (unique right definition)

#print axioms callerTables
#print axioms Published.sameId
#print axioms before
#print axioms lookup
end LinkReference.Equivalence.DriverCallerProviders
