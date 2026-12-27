import DriverResolvedStrong
import DriverProductionEligibilityDomain

/-! Recover the origin of every non-bound name from the walks. A used
key and a dead-only spelling have separate provider obligations. -/
namespace LinkReference.Equivalence.DriverDiagClosed
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
open bald_resolve_walk (Inputs Occurs spelling places)
open bald_resolve_assign (Tabled Three At)
open BaldStage (Binding Parsed Match)
open Relr.Elf.Objects (FileInfo)
open SystemLink SystemLink.Meaning SystemLink.Stages
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Used keys include roots. A spelling with no such key may still have
a strong reference. Require coverage even then, except for GNU bounds.
Weak rows are allowed alongside the provider. -/
structure Providers (c : Choosing) (p : Selection) (other : Chosen) (infos : Nat → FileInfo) : Prop where
  used : ∀ k ∈ other.used p, ∃ f j, Sole c (p.link.name k) f j
  rest : ∀ a < c.files.size, ∀ (i : Nat) z, (infos a).symbols[i]? = some z → z.binding ≠ 0 →
    ¬ Three z.name → (∀ k ∈ other.used p, p.link.name k ≠ CoreLink.ofLetters z.name) →
    ∃ f j, Sole c (CoreLink.ofLetters z.name) f j

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {base : Nat → Nat} {m : Match} {us : List (Parsed α)} {raw : List ByteArray}
  {b : Binding α} {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}
  {c : Choosing} {p : Selection} {other : Chosen}
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}

section
open bald_resolve_walk (Table Report LawfulFor Steady ShardNotes walk_shard)

/-- A translated walk with its table and reporting callbacks. The start
is empty. Only the observations of the returned table are handed off. -/
structure WalkJob (inputs : Inputs (σ := ρ)) (on : bald_resolve_walk.Contents) (infos : Nat → FileInfo)
    (read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat)
    (table : Nat → Option (Walk.Global (σ := ρ))) where
  T : Type
  R : Type
  inst : Table (σ := ρ) T
  hears : Report (σ := ρ) R
  shows : T → Nat → Option (Walk.Global (σ := ρ))
  Inv : T → Option Nat → List bald_resolve_walk.Place → Prop
  Does : bald_resolve_walk.Place → Walk.Global (σ := ρ) → Walk.Global (σ := ρ) → Prop
  laws : LawfulFor Does inst on shows Inv
  steady : Steady Does inputs on
  plain : bald_resolve_walk.Plain inputs on
  few : inputs.files.val.length ≤ 2^32
  fresh : ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
    shows t (show Std.U32 from (on.at_ f.val a.val).id).val = none →
      read g.name = spelling infos on (f.val,a.val)
  start : T
  inv : Inv start none []
  clear : ∀ n, shows start n = none
  ids : Slice Std.U32
  notes : ShardNotes
  reports : R
  out : T × Slice Std.U32 × ShardNotes × R
  ran : walk_shard inst hears inputs start ids notes reports = ok out
  view : shows out.1 = table

theorem WalkJob.reached {content table} (job : WalkJob inputs content infos read table) :
    Reached inputs content infos read table := by
  rw [← job.view]
  exact DriverResolvedStrong.reached job.laws job.steady job.plain job.few job.fresh
    job.inv job.clear job.ran
end

/-- The two possible outputs in this fragment. -/
def Defined (g : Assign.Global (σ := σ)) : Prop :=
  g.rank = 3#u8 ∧ (g.def = .LinkerDefined ∨ ∃ s, g.def = .Section s)

open private occurrence from BindVisits in
/-- Go backwards from the merged number to a physical input row. Walk
forwards at that very place using the unique strong definition. -/
theorem original {gs : List (Assign.Global (σ := σ))} {shards}
    (r : Run spell inputs on infos route read shown raw us m b c.files)
    (providers : Providers c p other infos)
    (within : ∀ sh n h, shown sh n = some h → sh < 16)
    (joined : Joined spell read base shown gs) {n g}
    (old : At look shards gs n = some g) (initial : Tabled look spell shards gs)
    (free : ¬Three n) :
    g.rank = 3#u8 ∧ ∃ s, g.def = .Section s := by
  obtain ⟨i,num,row⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨a,atA,nm⟩ := (initial n i).mp num
  cases row.symm.trans atA
  obtain ⟨sh,k,h,rfl,hg⟩ := joined.all i g row
  have small := within sh k h hg
  obtain ⟨x,atX,same,rank,sp,_⟩ := joined.placed sh k h hg
  cases row.symm.trans atX
  have d := r.direct sh small
  have occ := r.occurs sh small
  have walked := r.walks sh small
  obtain ⟨q,place,idx,bytes⟩ := walked.called k h hg
  have text : spelling infos (on sh) q = n := bytes.symm.trans (sp.symm.trans nm)
  obtain ⟨f,inside,spot⟩ := List.mem_flatMap.mp place
  have lt := List.mem_range.mp inside
  obtain ⟨_,z,src,glob,_,eq⟩ := occurrence occ lt spot
  have valid : f < c.files.size := d.size.symm ▸ lt
  have zname := eq.symm.trans text
  obtain ⟨a,j,single⟩ : ∃ a j, Sole c (CoreLink.ofLetters z.name) a j := by
    by_cases used : ∃ t ∈ other.used p, p.link.name t = CoreLink.ofLetters z.name
    · obtain ⟨t,mem,e⟩ := used
      rw [← e]
      exact providers.used t mem
    · exact providers.rest f valid _ z src glob (zname ▸ free)
        fun t mem e => used ⟨t,mem,e⟩
  obtain ⟨y,provider,one,defn,_,nameEq,_⟩ := d.rows.provider single.strong
  have source := single.strong.file
  have equal : z.name = y.name := by
    have key := congrArg CoreLink.letters nameEq
    rwa [CoreLink.letters_exact (occ.bytes _ _ _ lt src),
      CoreLink.letters_exact (occ.bytes _ _ _ (d.size ▸ source) provider)] at key
  have unique := single.unique
  rw [nameEq] at unique
  obtain ⟨h',s,found,three,section_,_⟩ :=
    d.walk occ walked r.gnu place provider (eq.trans equal) one defn source unique
  rw [idx,hg] at found
  cases found
  rw [section_] at same
  refine ⟨rank.trans three,?_⟩
  generalize g.def = a at same ⊢
  cases same with
  | placed => exact ⟨_,rfl⟩

/-- Derive the Run and the full-table result from the same translated
settlement. Newly forced ordinary names are outside this slice. -/
theorem settled [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (handled : Handled inst inner rules marks spell)
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell read base shown gs.val)
    (bounds : plan.bounds = true) (free : plan.numbers.val = [])
    (forced : ∀ n ∈ plan.forced.val.map bald_resolve_assign.written, ¬Three n →
      ∃ g, At look shards gs.val n = some g)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (carried : Carried spell r.2.2.1.val inputs on base us b)
    (gnu : inputs.policy.lld_duplicates = false) (small : ∀ n, route n < 16)
    (direct : ∀ sh < 16, DirectRows inputs (on sh) infos us m raw c.files)
    (occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh)
    (walks : ∀ sh < 16, Reached inputs (on sh) infos read (shown sh))
    (within : ∀ sh n h, shown sh n = some h → sh < 16)
    (providers : Providers c p other infos) :
    Run spell inputs on infos route read shown raw us m b c.files ∧
    gs.val.length ≤ r.2.2.1.val.length ∧ ∀ g ∈ r.2.2.1.val, Defined g := by
  have done := (bald_resolve_assign.settled finds idle (binds static_ handled) few tabled ran).1
  have run : Run spell inputs on infos route read shown raw us m b c.files :=
    ⟨gnu,small,direct,occurs,walks,finish static_ handled finds idle few tabled joined bounds free ran carried⟩
  refine ⟨run,?_,?_⟩
  · by_contra! lt
    have here := List.getElem?_eq_getElem lt
    have keep := done.numbers _ _ ((tabled _ _).mpr ⟨_,here,rfl⟩)
    obtain ⟨_,row,_⟩ := (done.tabled _ _).mp keep
    simp at row
  intro g mem
  obtain ⟨i,row⟩ := List.getElem?_of_mem mem
  let n := spell g.name
  have hit := (done.tabled n i).mpr ⟨g,row,rfl⟩
  have endRow : At look r.2.1 r.2.2.1.val n = some g := by rw [At,hit]; exact row
  by_cases three : Three n
  · obtain ⟨_,is,defn,rank⟩ := done.own bounds n three
    cases endRow.symm.trans is
    exact ⟨rank,.inl defn⟩
  have noValue : bald_resolve_assign.latest (bald_resolve_assign.rows plan.numbers.val) n = none := by
    rw [free]; rfl
  obtain ⟨a,old⟩ : ∃ a, At look shards gs.val n = some a := by
    by_cases force : n ∈ plan.forced.val.map bald_resolve_assign.written
    · exact forced n force three
    · exact bald_undefined_diagnose.DriverProductionEligibility.previous finds idle (binds static_ handled)
        few tabled ran hit (fun _ => three) noValue force
  obtain ⟨rank,src,defn⟩ := original run providers within joined old tabled three
  obtain ⟨_,is,kept,level⟩ := done.object n a (fun _ => three) noValue old (by rw [rank]; decide)
  cases endRow.symm.trans is
  exact ⟨level.trans rank,.inr ⟨src,kept.trans defn⟩⟩

#print axioms WalkJob.reached
#print axioms original
#print axioms settled
end LinkReference.Equivalence.DriverDiagClosed
