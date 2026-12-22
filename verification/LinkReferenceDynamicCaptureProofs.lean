import LinkReferenceDynamicCaptureGraph
import LinkReferenceDynamicGcOrdinaryProofs
import LinkReferenceDynamicProgramProofs

namespace LinkReference.Dynamic.Publication.Capture
open Relr.Dynamic Relr.Elf Flow.Input

variable {r : Invocation.Request} {prior : Invocation.Files} {p : Plan r prior}
    {i : Nat} {b : ByteArray} {u : Program.Use} {w : Packed p}

/-- Selected bodies are original occurrences with their pre-extraction
numbers, including thin and regular members at the same group rank. -/
theorem occurrence (p : Plan r prior) (h : p.chosen[i]? = some b) :
    let c := p.command.base.job.opts.cmd
    ∃ f ∈ (Link.extract c p.input).chosen, (Link.population c p.input)[i]? = some f ∧
      ∃ a, (ProofInput.occurrences p.command.base.job p.groups)[f.id-1]? = some a ∧ a.b = b := by
  intro c
  have ok := p.selected
  unfold objects at ok
  obtain ⟨len,each⟩ := ProofInput.point ok
  have lt := (List.getElem?_eq_some_iff.mp h).1
  rw [← len] at lt
  have pos := List.getElem?_eq_getElem lt
  obtain ⟨v,hv,hit⟩ := each i _ pos
  rw [h] at hv
  cases hv
  refine ⟨_,(Link.population_perm c p.input p.agreed).mem_iff.mp
    (List.mem_iff_getElem?.mpr ⟨i,pos⟩),pos,?_⟩
  rw [ProofInput.bytesAt p.inventory,List.getElem?_map] at hit
  split at hit <;> try contradiction
  rename_i x hx
  cases hit
  exact Option.map_eq_some_iff.mp hx

theorem inputFiles (w : Packed p) :
    ∃ fs, p.chosen.indexed.mapM (fun (k,b) => Batch.read p.chosen k b) = .ok fs ∧
      w.input.files = Batch.selectGroups fs := by
  have h := w.read
  unfold GcOrdinary.read at h
  obtain ⟨fs,read,h⟩ := Dir.bound h
  obtain ⟨_,_,h⟩ := Dir.bound h
  obtain ⟨_,_,h⟩ := Dir.bound h
  obtain ⟨_,_,h⟩ := Dir.bound h
  rw [← Except.ok.inj h]
  exact ⟨fs,read,rfl⟩

theorem live {f : Batch.ObjectFile} (selected : p.chosen[i]? = some b)
    (found : w.files[i]? = some f) :
    ∃ original, Batch.read p.chosen i b = .ok original ∧ f.info = original.info ∧
      ∀ id ∈ f.parts.map (·.block.id), id ∈ original.parts.map (·.block.id) ∧
        (p.command.base.job.opts.sweep →
          Gc.Reach (GcOrdinary.graph w.input w.required) id) := by
  obtain ⟨fs,source,selectedFiles⟩ := inputFiles w
  obtain ⟨orig,hi,read⟩ := (ProofInput.point source).2 i (i,b)
    (by simp [List.indexed,List.getElem?_indexedFrom,selected])
  let chosen := Batch.dropGroups (LinkResolve.losers [] (Batch.competingGroups fs)) orig
  have atI : w.input.files[i]? = some chosen := by
    simp [selectedFiles,Batch.selectGroups,hi,chosen]
  have retained : ∀ t ∈ chosen.parts, t ∈ orig.parts := fun _ h => (List.mem_filter.mp h).1
  refine ⟨orig,read,?_⟩
  unfold Packed.files collected at found
  split at found
  · obtain ⟨_,eq,members,_⟩ := GcOrdinary.collected atI found
    refine ⟨eq,?_⟩
    intro id mem
    obtain ⟨part,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inside,reach,_⟩ := (members part).mp hp
    exact ⟨List.mem_map_of_mem (retained _ inside),fun _ => reach⟩
  · rename_i no
    rw [atI] at found
    rw [← Option.some.inj found]
    refine ⟨rfl,fun _ h => ⟨?_,fun y => False.elim (no y)⟩⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (retained a ha)

theorem ordinal (p : Plan r prior) {f : Archive.File} {a : ProofInput.Occurrence}
    (selected : f ∈ (Link.extract p.command.base.job.opts.cmd p.input).chosen)
    (found : (ProofInput.occurrences p.command.base.job p.groups)[f.id-1]? = some a) :
    0 < f.id ∧ p.input.candidates[f.id-1]? = some f ∧
    f.rank = a.rank ∧ f.start = a.start ∧ f.eager = a.eager := by
  have mem := (Link.extraction _ _).2.1.mem_iff.mpr (List.mem_append_left _ selected)
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,len,each⟩ := ProofInput.ordinals p.inventory
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  rw [len] at lt
  obtain ⟨other,atK,eq,rest⟩ := each k _ (List.getElem?_eq_getElem lt)
  rw [hk] at atK
  cases atK
  rw [eq,Nat.add_sub_cancel] at found
  rw [List.getElem?_eq_getElem lt] at found
  cases found
  exact ⟨by omega,by rw [eq,Nat.add_sub_cancel]; exact hk,rest⟩

def Origin (w : Packed p) (u : Program.Use) :=
  let c := p.command.base.job
  ∃ file ∈ (Link.extract c.opts.cmd p.input).chosen, ∃ a,
    (ProofInput.occurrences c p.groups)[file.id-1]? = some a ∧
    (0 < file.id ∧ p.input.candidates[file.id-1]? = some file ∧
      file.rank = a.rank ∧ file.start = a.start ∧ file.eager = a.eager) ∧
    ∃ g ∈ w.groups, ∃ x ∈ g.slots,
      let k := x.part.block.id/LinkIndex.stride
      (Link.population c.opts.cmd p.input)[k]? = some file ∧
      (c.opts.sweep → Gc.Reach (GcOrdinary.graph w.input w.required) x.part.block.id) ∧
      ∃ f original, w.files[k]? = some f ∧ f.data = a.b ∧
        Batch.read p.chosen k a.b = .ok original ∧ f.info = original.info ∧
        ∃ s t n, original.info.sections[x.part.block.id%LinkIndex.stride]? = some s ∧
          t ∈ original.info.sections.toList ∧ n < t.size/24 ∧ Record w u x f s t n

theorem origin (source : Source w u) : Origin w u := by
  obtain ⟨g,hg,x,hx,f,hf,hb,part,s,hs,t,ht,n,hn,row⟩ := source
  simp only [Option.mem_toList] at hf hs
  obtain ⟨file,extracted,pos,a,ha,eq⟩ := occurrence p hb
  obtain ⟨o,read,info,keep⟩ := live (w := w) hb hf
  refine ⟨file,extracted,a,ha,ordinal p extracted ha,g,hg,x,hx,pos,(keep _ part).2,f,o,hf,eq.symm,
    by rw [eq]; exact read,info,s,t,n,?_,?_,List.mem_range.mp hn,row⟩
  · rw [← info]; exact hs
  · rw [← info]; exact (List.mem_filter.mp ht).1

theorem selection (p : Plan r prior) :
    let j := p.command.base.job
    let c := j.opts.cmd
    let x := p.input
    let e := Link.extract c x
    ProofInput.Prepared j p.groups ∧
      Archive.Trace c.policy (Archive.initial c.forced) x.candidates e.chosen e.rest e.state ∧
      x.candidates.Perm (e.chosen ++ e.rest) ∧
      ∀ a ∈ e.rest, ¬Archive.eligible c.policy e.state a :=
  ⟨ProofInput.armap p.archives,Link.extraction _ _⟩

def Actual (text : String) (p : Plan r prior) (os : List Name) :=
  let seq := Retention.marked p.libraries
  ∃ ids, MirExec.execute text seq.length (MirExec.usage seq) (MirExec.keys seq) = some ids ∧
    MirExec.namesAt seq ids = some os

theorem actual (p : Plan r prior) {text : String} (mir : MirExec.validate text) :
    Actual text p p.job.needed := by
  have size : (Retention.marked p.libraries).length = p.libraries.length := by
    simpa [Retention.marked] using congrArg List.length (Retention.numbers p.libraries [] 0)
  unfold Actual
  rw [← p.predicted]
  simpa only [size] using Retention.executed p.libraries p.fits mir

variable {xs : History} {s : Step}

theorem retained (a : Checked xs s) {text : String} (mir : MirExec.validate text) :
    Actual text a.plan a.pair.left.main.dir.needed ∧
    Actual text a.alternate a.pair.right.main.dir.needed ∧
    a.pair.left.main.dir.needed = a.pair.right.main.dir.needed := by
  rw [a.pair.lean.table.2.1,a.pair.native.table.2.1]
  exact ⟨actual a.plan mir,a.sameNeeded.symm ▸ actual a.alternate mir,rfl⟩

def Both (a : Checked xs s) (i : Nat) (u : Program.Use) (x y : Relr.Dynamic.Request) :=
  (Program.uses a.plan.job)[i]? = some u ∧ Origin a.packed u ∧
    a.pair.lean.rows[i]? = some x ∧ a.pair.native.rows[i]? = some y ∧
    ∃ result, Program.Delivered a.plan.job a.pair.left u x result ∧
      Program.Delivered a.plan.job a.pair.right u y result

theorem joint (a : Checked xs s) (row : (Program.uses a.plan.job)[i]? = some u) :
    ∃ x y, Both a i u x y := by
  obtain ⟨x,y,z,l,m,l',m'⟩ := Program.joint a.pair row
  exact ⟨x,y,row,origin (a.sources u (List.mem_iff_getElem?.mpr ⟨i,row⟩)),l,m,z,l',m'⟩

/-- Every physical site on either side has an input relocation and a
counterpart. A single site can serve multiple input instructions. -/
theorem complete (a : Checked xs s) :
    (∀ x ∈ a.pair.left.main.rs, ∃ i u y, Both a i u x y) ∧
    (∀ y ∈ a.pair.right.main.rs, ∃ i u x, Both a i u x y) := by
  constructor
  · intro x hx
    obtain ⟨i,u,row,eq,_⟩ := Program.origin a.pair.lean hx
    obtain ⟨x',y,h⟩ := joint a row
    exact ⟨i,u,y,Option.some.inj (h.2.2.1.symm.trans eq) ▸ h⟩
  · intro y hy
    obtain ⟨i,u,row,eq,_⟩ := Program.origin a.pair.native hy
    obtain ⟨x,y',h⟩ := joint a row
    exact ⟨i,u,x,Option.some.inj (h.2.2.2.1.symm.trans eq) ▸ h⟩

theorem Graph.outputs {ss : List Step} (g : Graph ss xs) :
    xs.map Pair.name = (ss.map Step.output).reverse ∧ (xs.map Pair.name).Nodup := by
  induction g with
  | empty => simp
  | next _ a ih =>
    exact ⟨by simp [output,ih.1],List.nodup_cons.mpr ⟨a.fresh,ih.2⟩⟩

theorem Graph.member {ss : List Step} (g : Graph ss xs) {x : Pair} (mem : x ∈ xs) :
    ∃ before after prior s, ss = before ++ s::after ∧ Graph before prior ∧
      ∃ a : Checked prior s, x = output a := by
  induction g with
  | empty => contradiction
  | @next ss xs s old a ih =>
    rcases List.mem_cons.mp mem with eq | earlier
    · exact ⟨ss,[],xs,s,rfl,old,a,eq⟩
    obtain ⟨bs,ts,ys,t,h,g,w,e⟩ := ih earlier
    exact ⟨bs,ts++[s],ys,t,by simp [h],g,w,e⟩

end LinkReference.Dynamic.Publication.Capture
