import LinkDemandSize
import LinkDemandSparse

/-! Selective repair over a sequence of committed attempts. The current
bytes are constructed, never supplied as a valid image. -/
namespace LinkDemand
open LinkPlan LinkClosure LinkLayout LinkReaders Relr.Store

structure Transition (a b : Snapshot) (flag : Bool) where
  index : Index
  env : LinkAdoption.Env
  start : LinkAdoption.Objects
  rounds : List LinkAdoption.Round
  attempt : Attempt
  final : LinkAdoption.State
  cache : attempt.flag = flag
  accepted : Accepted index env start rounds attempt final
  routes : Routes b
  fixed : FixedInputs (edit a b) start
  indexed : LinkClosure.indexed (edit a b) index.objects
  origins : ∀ s ∈ liveSites b.source, ∀ k ∈ s.key.toList, Origin a b attempt final.promotions k
  sizes : SizeInputs a b index start attempt final

structure CorrectImage (a : Snapshot) (flag : Bool) (i : Image) : Prop where
  valid : Valid i
  fields : i.fields = a.fields
  length : i.size = a.length
  tracked : Tracks a flag

variable {a b : Snapshot} {flag : Bool} {old now : Image}

/-- The planner selects whole objects. Each forwarding jump is always written. -/
def tasks (b : Snapshot) (whole : List Nat) : List Task :=
  (liveSites b.source).map (fun s => (whole.contains (owner s),b.reloc s)) ++
    (b.sizes.map (fun s => (whole.contains s.fileId,b.field s)) ++
      (b.jumps.flatMap Jump.fields).map (fun f => (true,f)))

theorem scheduled (b : Snapshot) (whole : List Nat) :
    (tasks b whole).map Prod.snd = b.fields := by
  simp [tasks,Snapshot.fields,List.map_map,Function.comp_def]

/-- Every omitted site has a live predecessor with identical operands.
This result needs the prior cache invariant, but no image bytes. -/
theorem per_site (step : Transition a b flag) (tracked : Tracks a flag) :
    (∀ s ∈ liveSites b.source, owner s ∉ step.final.whole →
      s ∈ liveSites a.source ∧ b.reloc s = a.reloc s ∧
        ∀ k ∈ s.key.toList, a.point k = b.point k) ∧
    (∀ s ∈ b.sizes, s.fileId ∉ step.final.whole →
      s ∈ a.sizes ∧ b.field s = a.field s ∧ a.symbolSize s.key = b.symbolSize s.key) := by
  constructor
  · intro s mem skip
    obtain ⟨earlier,base,excluded⟩ := left_site step.accepted step.fixed step.indexed mem skip
    have same : ∀ k ∈ s.key.toList, a.point k = b.point k := by
      intro k used
      obtain ⟨outside,noPromo⟩ := excluded k used
      exact unchanged step.accepted.done outside noPromo (step.origins s mem k used).public
    refine ⟨earlier,?_,same⟩
    change atId a.layout s.owner = atId b.layout s.owner at base
    have target : s.key.bind a.point = s.key.bind b.point :=
      Option.bind_congr (fun k key => same k (by simp [key]))
    unfold Snapshot.reloc
    rw [base,target]
  · intro s mem skip
    obtain ⟨earlier,eq⟩ := size_coverage step.accepted step.sizes
      (step.cache.symm ▸ tracked) mem skip
    exact ⟨earlier,eq,congrArg Field.target eq.symm⟩

/-- A preserved public address cannot excuse an embedded length change. -/
theorem must_revisit (step : Transition a b flag) (tracked : Tracks a flag) :
    (∀ s ∈ liveSites b.source, ∀ k ∈ s.key.toList,
      a.point k ≠ b.point k → owner s ∈ step.final.whole) ∧
    (∀ s ∈ b.sizes, a.symbolSize s.key ≠ b.symbolSize s.key → s.fileId ∈ step.final.whole) := by
  obtain ⟨address,size⟩ := per_site step tracked
  constructor
  · intro s m k h diff
    exact Classical.byContradiction (fun skip => diff ((address s m skip).2.2 k h))
  · intro s m diff
    exact Classical.byContradiction (fun skip => diff (size s m skip).2.2)

/-- No post-hoc repair or widening of the set of whole objects. -/
theorem retained (step : Transition a b flag) (prior : CorrectImage a flag old)
    {f : Field} (left : (false,f) ∈ tasks b step.final.whole) : f ∈ old.fields := by
  rw [prior.fields,Snapshot.fields]
  obtain ⟨direct,size⟩ := per_site step prior.tracked
  simp only [tasks,List.mem_append,List.mem_map,Prod.mk.injEq] at left
  rcases left with ⟨s,mem,skipSite,rfl⟩ | ⟨s,mem,skipped,rfl⟩ | ⟨_,_,bad,_⟩
  · obtain ⟨earlier,eq,_⟩ := direct s mem (by simpa using skipSite)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s,earlier,eq.symm⟩)
  · obtain ⟨earlier,eq,_⟩ := size s mem (by simpa using skipped)
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,earlier,eq.symm⟩))
  · contradiction

def patch (step : Transition a b flag) (old : Image) :=
  sparse old b.length (tasks b step.final.whole)

/-- With the same starting file, even non-field bytes agree with the
full repair. Both paths reject overflow and overlapping fields. -/
theorem equivalent (step : Transition a b flag) (prior : CorrectImage a flag old) :
    patch step old = LinkRepair.repairs old b.length b.fields := by
  unfold patch
  rw [sparse_eq prior.valid (fun _ h => retained step prior h),scheduled]

theorem preserves (step : Transition a b flag) (prior : CorrectImage a flag old)
    (wrote : patch step old = some now) : CorrectImage b flag now := by
  rw [equivalent step prior, LinkRepair.repairs_eq] at wrote
  obtain ⟨valid,fields,len⟩ := repair_correct wrote
  refine ⟨valid,fields,len,?_⟩
  rw [← step.cache]
  exact tracks_next step.accepted step.sizes (step.cache.symm ▸ prior.tracked)

/-- A fresh build can establish the SIZE invariant with an exact flag.
Conservative true flags are also permitted. -/
theorem baseline (linked : fresh a.length a.fields = some old)
    (flagged : a.sizes ≠ [] → flag = true) : CorrectImage a flag old := by
  obtain ⟨valid,fields,len⟩ := fresh_correct linked
  exact ⟨valid,fields,len,fun _ mem => flagged (by intro h; simp [h] at mem)⟩

/-- Only committed patches become predecessors. A rebuild can replace
both the cache summary and the image, without assuming rollback. -/
inductive History : Snapshot → Bool → Image → Prop
  | full {a flag i} (linked : fresh a.length a.fields = some i)
      (flagged : a.sizes ≠ [] → flag = true) : History a flag i
  | frame {a flag i} (prior : History a flag i) (bytes : File)
      (protectedBytes : ∀ f ∈ a.fields, read bytes f.file f.width = read i.bytes f.file f.width) :
      History a flag {i with bytes}
  | next {a b flag i j} (prior : History a flag i) (step : Transition a b flag)
      (wrote : patch step i = some j) : History b flag j

theorem history (h : History a flag old) : CorrectImage a flag old := by
  induction h with
  | full linked flagged => exact baseline linked flagged
  | next _ step wrote ih => exact preserves step ih wrote
  | frame _ bytes protectedBytes ih =>
    refine ⟨⟨ih.valid.1,?_⟩,ih.fields,ih.length,ih.tracked⟩
    intro f mem
    exact (protectedBytes f (ih.fields ▸ mem)).trans (ih.valid.2 f mem)

/-- A valid prior file with its actual headers and unused bytes is a
legal starting point. Only its modeled fields and cache bit matter. -/
theorem from_prior (prior : CorrectImage a flag old) : History a flag old := by
  have fits := prior.valid.1
  rw [prior.fields,prior.length] at fits
  let clean : Image :=
    ⟨a.length,a.fields,queue (fun _ => 0) (writes (fun _ => false) a.fields)⟩
  have linked : fresh a.length a.fields = some clean := ite_eq_left fits
  have exactFlag : a.sizes ≠ [] → flag = true := by
    intro used
    obtain ⟨s,m⟩ := List.exists_mem_of_ne_nil _ used
    exact prior.tracked s m
  have start := History.full linked exactFlag
  have equal : ∀ f ∈ a.fields, read old.bytes f.file f.width = read clean.bytes f.file f.width := by
    intro f m
    exact (prior.valid.2 f (prior.fields.symm ▸ m)).trans ((history start).valid.2 f m).symm
  have eq : {clean with bytes := old.bytes} = old := by
    simp [clean,← prior.fields,← prior.length]
  exact eq ▸ History.frame start old.bytes equal

/-- Fresh files may start with different padding. Every current field,
including each byte of each SIZE, must still agree. -/
theorem fresh_fields (h : History a flag old) (linked : fresh a.length a.fields = some now) :
    ∀ f ∈ a.fields, read old.bytes f.file f.width = read now.bytes f.file f.width := by
  intro f mem
  have prev := history h
  obtain ⟨valid,fields,_⟩ := fresh_correct linked
  exact (prev.valid.2 f (prev.fields.symm ▸ mem)).trans (valid.2 f (fields.symm ▸ mem)).symm

/-- Any admitted generation has a successful fresh counterpart. -/
theorem History.fresh_result (h : History b flag now) :
    Tracks b flag ∧ ∃ clean, fresh b.length b.fields = some clean ∧
      ∀ f ∈ b.fields, read now.bytes f.file f.width = read clean.bytes f.file f.width := by
  have correct := history h
  have allowed := correct.valid.1
  rw [correct.fields,correct.length] at allowed
  have linked : fresh b.length b.fields =
      some ⟨b.length,b.fields,queue (fun _ => 0) (writes (fun _ => false) b.fields)⟩ :=
    ite_eq_left allowed
  exact ⟨correct.tracked,_,linked,fresh_fields h linked⟩

end LinkDemand
