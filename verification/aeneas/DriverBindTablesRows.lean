import DriverBindTables

/-! Read defined reference symbols back at the same indices in the
resolution input. There is no premise about visiting a particular row. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverBindTables
open DriverProductionCarry (Kept across)
open DriverProductionRoot (Raw)
open Relr.Elf.Objects (readInfoAs)
open bald_resolve_walk (maskOf lost)
variable {σ : Type} [Foreign σ] [Calls σ]
  {r : DriverReadJoin.Reader σ (Kept σ)} {settings i tail disk strip paths}
  {us : Slice (Object σ)}

/-- The ordinal identifies both resolution records and the very
object_file execution that produced them. -/
theorem Joined.atFile (h : Joined r settings i tail disk strip paths us)
    (n : Nat) (lt : n < paths.length) :
    ∃ b f u, disk.read paths[n] = some b ∧ DriverReadJoin.Eligible paths[n] b f ∧
      DriverReadJoin.Delivered r n paths[n] b f u ∧ us.val[n]? = some u ∧
      (across groupFile us).val[n]? = some (groupFile u) ∧
      (walk us).files.val[n]? = some (walkFile u) := by
  obtain ⟨raw,read,val⟩ := h.batch
  obtain ⟨b,f,u,at_,good,here,given⟩ := read.each n lt
  have slot : us.val[n]? = some u := by rw [val,List.getElem?_map,here]; rfl
  exact ⟨b,f,u,at_,good,given,slot,by simp [across,slot],
    by simp [walk,DriverPassKeep.fast,across,slot]⟩

/-- Every defined row of the disk read is live at the visit boundary,
even if no shard schedule has been supplied. No assumption on the
section summary, the kind of binding, or the other files. -/
theorem Joined.retained (h : Joined r settings i tail disk strip paths us)
    {n : Nat} (lt : n < paths.length) {b f j s} (at_ : disk.read paths[n] = some b)
    (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[j]? = some s) (defn : s.sect ≠ 0) :
    ∃ u x, us.val[n]? = some u ∧ (walk us).files.val[n]? = some (walkFile u) ∧
      (walkFile u).symbols.val[j]? = some x ∧
      BaldStage.SameSymbol u.file j (bald_resolve_walk.sym x) s ∧
      x.st_shndx.val ≠ 0 ∧ maskOf (walk us) n = none ∧
      ∀ excludes, lost (walkFile u) (maskOf (walk us) n) excludes j = false := by
  obtain ⟨_,_,u,disk_,good,given,slot,_,file⟩ := h.atFile n lt
  cases Option.some.inj (disk_.symm.trans at_)
  cases Except.ok.inj (good.2.1.symm.trans read)
  obtain ⟨x,here,same⟩ := bald_resolve_walk.reading given.1.toReadsTables (symbols u) row
  refine ⟨u,x,slot,file,here,same,?_,h.pass.noLoss n,?_⟩
  · rcases bald_resolve_walk.placed (symbols u) here same with wide | reserved | ordinary
    · have := wide.1; omega
    · have := reserved.1; omega
    · exact ordinary.2 ▸ defn
  intro excludes
  rw [lost,h.pass.noLoss]
  cases bald_resolve_walk.sectionOf (walkFile u) j with
  | none => rfl
  | some k =>
    cases hd : (walkFile u).sections.val[k]? with
    | none => simp [hd]
    | some v =>
      have clear := h.pass.clear _ (List.mem_of_getElem? file) v (List.mem_of_getElem? hd)
      simp [hd,clear]

theorem Joined.live (h : Joined r settings i tail disk strip paths us)
    {n : Nat} (lt : n < paths.length) {b f j s} (at_ : disk.read paths[n] = some b)
    (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[j]? = some s) (defn : s.sect ≠ 0) :
    ∃ v, (walk us).files.val[n]? = some v ∧
      ∀ leaves, (bald_resolve_walk.look v (maskOf (walk us) n) leaves n j).live = true := by
  obtain ⟨_,_,_,file,slot,_,nz,_,kept⟩ := h.retained lt at_ read row defn
  refine ⟨_,file,fun leaves => ?_⟩
  simp [bald_resolve_walk.Visit.live,bald_resolve_walk.look,slot,kept leaves,nz]

/-- The static reference also needs nonempty allocated homes. Recover
the header correspondence from the batch, leaving only this restriction
on the reference rows. In particular the summary bit is unrestricted. -/
theorem Joined.headers (h : Joined r settings i tail disk strip paths us)
    {reg} (diskBytes : paths.mapM disk.read = some reg)
    (homes : ∀ b ∈ reg, ∀ f, readInfoAs 8 1 b = .ok f →
      ∀ (n : Nat) x, f.symbols[n]? = some x → x.sect ≠ 0 → x.sect < 2^32 →
        ∃ s, f.sections[x.sect]? = some s ∧ BindLeaves.Ordinary s)
    (on : bald_resolve_walk.Contents) : bald_resolve_walk.DirectHeaders (walk us) on reg := by
  obtain ⟨raw,read,val⟩ := h.batch
  have same : BaldStage.SameReading us.val reg := by
    rw [val,Option.some.inj (diskBytes.symm.trans read.diskBytes)]
    exact read.reading
  obtain ⟨length,rows⟩ := List.forall₂_iff_get.mp same
  constructor
  intro a b f at_ info
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have left : a < us.val.length := by rwa [length]
  have parsed := rows a left lt f info
  have file : (walk us).files.val[a]? = some (walkFile us.val[a]) := by
    simp [walk,DriverPassKeep.fast,across,List.getElem?_eq_getElem left]
  refine ⟨_,file,?_,homes _ (List.getElem_mem lt) f info⟩
  intro k s slot
  have pair := parsed.sections
  simp only [List.get_eq_getElem] at pair
  rw [← Array.getElem?_toList] at slot
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp slot
  have bound : k < us.val[a].file.sections.val.length := by rwa [pair.length_eq]
  have flag := ((List.forall₂_iff_get.mp pair).2 k bound inside).flags
  simp only [List.get_eq_getElem] at flag
  have below : k < (walkFile us.val[a]).sections.val.length := by
    simpa [walkFile,across] using bound
  refine ⟨_,List.getElem?_eq_getElem below,?_,?_⟩
  · simpa [walkFile,across] using flag
  · intro _ yes
    rw [h.pass.clear _ (List.mem_of_getElem? file) _ (List.getElem_mem below)] at yes
    contradiction

theorem Joined.definitions (h : Joined r settings i tail disk strip paths us)
    {reg opt mode input ps xs} (diskBytes : paths.mapM disk.read = some reg)
    (homes : ∀ b ∈ reg, ∀ f, readInfoAs 8 1 b = .ok f →
      ∀ (n : Nat) x, f.symbols[n]? = some x → x.sect ≠ 0 → x.sect < 2^32 →
        ∃ s, f.sections[x.sect]? = some s ∧ BindLeaves.Ordinary s)
    (on : bald_resolve_walk.Contents) (static : LinkReference.Targets.Static mode)
    (decoded : LinkObjects.decodeWith reg [] opt mode = .ok (input,ps,xs))
    (plain : opt.definitions = []) (simple : DriverPassKeep.Simple input)
    (owners : ∀ p ∈ ps, ∀ id, p.block.linkOrder = some id → ∃ q ∈ ps, q.block.id = id) :
    bald_resolve_walk.Leaves input ps [] ∧
      ∀ d ∈ (LinkResolve.select input).flatMap LinkResolve.Object.defs,
        ¬BaldStage.Unplaced input ps d :=
  h.pass.clear.definitions (h.headers diskBytes homes on) static decoded plain simple owners

#print axioms Joined.atFile
#print axioms Joined.retained
#print axioms Joined.live
#print axioms Joined.headers
#print axioms Joined.definitions
end LinkReference.Equivalence.DriverBindTables
