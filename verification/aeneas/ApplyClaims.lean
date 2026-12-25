import ApplyDecide
import BaldStageFields
import BaldStageSited

/-! Stage 87 as a whole. `Supplied` lists what is still assumed: facts about the plan that other stages have to
prove, and that Bald's writer, which uses raw pointers, runs the translated loop on each section. -/
open Aeneas Aeneas.Std
namespace ApplyClaims
open BaldStage
open LinkBytes (bytes bytes_size)
open LinkObjects LinkPlan LinkReference LinkResolve
open bald_output_apply_x86_64_section (ForeignCalls Lookups run)
open Apply (Follows Known Checked Speaks Planned Roomy fieldOf)

variable {σ τ : Type} [bald_output_apply_types.Foreign σ] [bald_output_apply_x86_64_section.Foreign τ] [ForeignCalls τ]

/-- What the writer gives to the loop for one section: a copy of its bytes, and tables that agree with the reference
on every relocation. -/
structure Loop (τ : Type) [bald_output_apply_x86_64_section.Foreign τ] [ForeignCalls τ] (l : Layout) (r : Resolve) (k : Block) (n : Nat) where
  State : Type
  look : Lookups State
  mergeFirst : Bool
  lld : Bool
  tables : bald_output_apply_x86_64_section.Section (σ := τ)
  relas : bald_output_apply_x86_64_section.bald_reloc_records.Relocations
  first : Std.Usize
  stop : Std.Usize
  before : State
  after : State
  source : Slice Std.U8
  records : List bald_output_apply_x86_64_section.bald_elf_abi.Rela
  known : List Known
  rows : List Site
  same : tables.values.val.length = tables.symbol_flags.val.length
  follows : Follows mergeFirst look tables source.val.length records known before after
  checked : ∀ x ∈ known, Checked tables x
  count : first.val + records.length = stop.val
  read : ∀ j (h : j < records.length) (i : Std.Usize), i.val = first.val + j →
    bald_output_apply_x86_64_section.bald_reloc_records.Relocations.at relas i = .ok records[j]
  roomy : Roomy source
  /-- The relocations are the reference's fields, in any order. -/
  listed : rows.Perm (k.sites.filter fun x => x.kind != .literal)
  plan : List.Forall₂ (Planned (atId l k.id).file) known (rows.map (place l r))
  size : source.val.length = n
  copied : ∀ x ∈ k.sites, x.kind = .literal → Relr.Elf.bytes (bytes source.val) x.offset = x.addend.toNat

/-- The loop returned these bytes, and no error. A range error stops the link (`INSPECT` is off). -/
def Loop.Ok {l r k n} (j : Loop τ l r k n) (u : Slice Std.U8) : Prop :=
  ∃ b st, run j.mergeFirst j.lld false j.look j.tables j.before j.source j.relas j.first j.stop = .ok (.Ok b,st,u)

theorem Loop.decided {l r k n} (speaks : Speaks τ) (j : Loop τ l r k n) :
    (∃ u, j.Ok u) ↔ ∀ x ∈ j.rows, (place l r x).kind.form.admit (place l r x).expression = true := by
  have each := Apply.section_decided j.lld speaks j.same j.relas j.first j.stop j.source j.follows j.checked j.count j.read j.roomy _ j.plan
  have real : ∀ x ∈ j.rows, x.kind ≠ .literal := fun x m => by
    have := (List.mem_filter.mp (j.listed.mem_iff.mp m)).2
    simpa using this
  rw [List.forall_mem_map] at each
  constructor
  · rintro ⟨u,b,st,ran⟩ x m
    rw [← Apply.holds_admit (place l r x).kind (real x m)]
    exact each.mp ⟨b,st,u,ran⟩ x m
  · intro fit
    obtain ⟨b,st,u,ran⟩ := each.mpr fun x m => by
      have := fit x m
      rwa [← Apply.holds_admit (place l r x).kind (real x m)] at this
    exact ⟨u,b,st,ran⟩

theorem Loop.relocated {l r k n} {j : Loop τ l r k n} (speaks : Speaks τ) {u : Slice Std.U8} (ok : j.Ok u) {image : ByteArray}
    (stored : ∀ i < n, image.data[(atId l k.id).file + i]? = (bytes u.val).data[i]?) :
    Relocated l r k n j.rows (bytes j.source.val) (bytes u.val) image := by
  obtain ⟨b,st,ran⟩ := ok
  have fit := (Apply.section_decided j.lld speaks j.same j.relas j.first j.stop j.source j.follows j.checked j.count j.read j.roomy _ j.plan).mp
    ⟨b,st,u,ran⟩
  obtain ⟨u',ran',puts⟩ := Apply.section_planned j.lld false j.same j.relas j.first j.stop j.source j.follows j.count j.read j.roomy _ j.plan fit
  have same := ran.symm.trans ran'
  simp only [Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨_,_,rfl⟩ := same
  exact ⟨j.listed,by rw [bytes_size]; exact j.size,j.copied,puts,fun x m => fit _ (List.mem_map_of_mem m),stored⟩

/-- A thread-local part with its fields as the applier computes them. -/
def lowered (a : Addresses) (t : Target) (g : Plan) (p : Part) : Part :=
  {p with block := LinkReference.Tls.lowerBlock (LinkResolve.lookup (g.cut t).source.input) (LinkReference.Tls.Audit.pointer a.block) p.block}

/-- The sections with fields whose bytes the file holds. -/
inductive Owned (a : Addresses) (t : Target) (g : Plan) : Part → Prop
  | code {q} (mem : q ∈ (g.code t a.block).parts) (stored : ∀ x ∈ g.aliases, x.part.block.id ≠ q.block.id) (some_ : q.block.sites ≠ []) : Owned a t g q
  | data {x p} (runtime : t.runtime = some x) (mem : p ∈ g.tls t) (some_ : p.block.sites ≠ []) : Owned a t g (lowered a t g p)

/-- What the plan supplies for one link. -/
structure Ready (m : Match) (a : Addresses) (t : Target) (g : Plan) : Prop where
  names : g.entries = [] ∨ Entities.Added (Named.store t.job g.stored) g.entries
  proper : ∀ q, Owned a t g q → Proper (g.layout a t) (oracle (g.cut t).source.input) q.block q.size
  stored : ∀ q, Owned a t g q → ∃ o, a.outputs[(g.place q.block.id).1]? = some o ∧ o.sh_type.val ≠ 8 ∧ o.flags.val &&& 2 ≠ 0
  note : ∀ q, Owned a t g q → IsNote m q.block.id → ∀ x ∈ q.block.sites, x.kind = .literal
  clear : (g.tls t).Pairwise fun p q => Clear (g.place p.block.id) p.size (g.place q.block.id) q.size
  plain : ∀ p ∈ g.tls t, ¬IsNote m p.block.id
  /-- The plan has no part of a file or a section that the link leaves out. -/
  chosen : ∀ q, Owned a t g q → belongs (g.whole t a.block).source q.block = true

/-- The loop's input for each section, except for the build ID. -/
abbrev Jobs (τ : Type) [bald_output_apply_x86_64_section.Foreign τ] [ForeignCalls τ] (m : Match) (a : Addresses) (t : Target) (g : Plan) : Type 1 :=
  ∀ q, Owned a t g q → ¬IsNote m q.block.id → Loop τ (g.layout a t) (oracle (g.cut t).source.input) q.block q.size

/-- Bald's writer runs the translated loop with this input. -/
structure Supplied (τ : Type) [bald_output_apply_x86_64_section.Foreign τ] [ForeignCalls τ] (s : Stages σ) : Prop where
  speaks : Speaks τ
  ready : ∀ files args d xs raw m p sizes o a t g, Placed s files args d xs raw m p sizes o a t g → Ready m a t g
  writer : ∀ files args d xs raw m p sizes o a t g, Placed s files args d xs raw m p sizes o a t g → ∃ jobs : Jobs τ m a t g,
    /- It stores what the loop returns, and nothing else but padding. -/
    (∀ old new, a.finish ≤ old.size → s.apply p o a old = some new → Touches (fun i => inputZone o a i ∨ tail a i) old new ∧ Padded a t g new ∧
      ∀ q own plain, ∃ u, (jobs q own plain).Ok u ∧ ∀ i < q.size, new.data[(atId (g.layout a t) q.block.id).file + i]? = (bytes u.val).data[i]?) ∧
    /- Nothing but an error of the loop stops it. -/
    (∀ old, a.finish ≤ old.size → old.size ≤ Std.Usize.max → (∀ q own plain, ∃ u, (jobs q own plain).Ok u) → (s.apply p o a old).isSome)

/-- The fields of these sections are in the reference's plan for the whole image. -/
theorem owned_planned {d raw m p sizes o} {a : Addresses} {t : Target} {g : Plan} (plan_ : BaldStage.Planned d raw m (p : Program σ) sizes o t g)
    (ready : Ready m a t g) {q : Part} (own : Owned a t g q) {x : Site} (mx : x ∈ q.block.sites) :
    place (g.layout a t) (oracle (g.cut t).source.input) x ∈
      plan (g.whole t a.block).source (g.layout a t) (oracle (g.whole t a.block).source.input) := by
  obtain ⟨blocks,gc⟩ := cut_sited (sited plan_.knows.selects) plan_.scanned g
  have chosen := ready.chosen q own
  have facts : (g.whole t a.block).source.input = (g.cut t).source.input ∧ (g.whole t a.block).source.gc = false ∧
      q.block ∈ (g.whole t a.block).source.blocks := by
    cases own with
    | code mem _ _ =>
      unfold Plan.code at mem
      unfold Plan.whole
      cases runtime : t.runtime with
      | none =>
        rw [runtime] at mem
        exact ⟨rfl,gc,blocks ▸ List.mem_map_of_mem mem⟩
      | some y =>
        rw [runtime] at mem
        refine ⟨rfl,rfl,?_⟩
        obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
        exact List.mem_map.mpr ⟨p,List.mem_append_left _ mp,rfl⟩
    | data runtime mem _ =>
      unfold Plan.whole
      rw [runtime]
      exact ⟨rfl,rfl,List.mem_map.mpr ⟨_,List.mem_append_right _ mem,rfl⟩⟩
  obtain ⟨input,off,mem⟩ := facts
  rw [input]
  refine List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q.block,(kept_mem off _).mpr ⟨mem,chosen⟩,mx⟩)

/-- **Stage 87.** -/
theorem claim {s : Stages σ} (h : Supplied τ s) : ApplyClaim s where
  sound := by
    intro files args d xs raw m p sizes o a t g old new placed room ran
    have ready := h.ready _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain ⟨jobs,wrote,_⟩ := h.writer _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain ⟨touches,padded,each⟩ := wrote old new room ran
    have filled (q : Part) (own : Owned a t g q) : BaldStage.Filled m a t g (oracle (g.cut t).source.input) q new := by
      refine ⟨ready.proper q own,ready.stored q own,ready.note q own,fun plain => ?_⟩
      obtain ⟨u,ok,stored⟩ := each q own plain
      exact ⟨_,_,_,Loop.relocated h.speaks ok stored⟩
    exact applied (sited placed.planned.knows.selects) placed.planned.scanned placed.planned.arranged placed.planned.merged placed.addressed
      (by rw [touches.1]; exact room) touches
      ⟨ready.names,fun q mq free some_ => filled q (.code mq free some_),fun x runtime p mp some_ => filled _ (.data runtime mp some_),
        ready.clear,ready.plain⟩ padded
  complete := by
    intro files args d xs raw m p sizes o a t g old placed room most
    have ready := h.ready _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain ⟨jobs,_,ends⟩ := h.writer _ _ _ _ _ _ _ _ _ _ _ _ placed
    by_cases all : ∀ q own plain, ∃ u, (jobs q own plain).Ok u
    · exact .inl (ends old room most all)
    · right
      simp only [not_forall] at all
      obtain ⟨q,own,plain,bad⟩ := all
      rw [Loop.decided h.speaks] at bad
      simp only [not_forall] at bad
      obtain ⟨x,mx,far⟩ := bad
      have mx := (List.mem_filter.mp ((jobs q own plain).listed.mem_iff.mp mx)).1
      exact ⟨_,owned_planned placed.planned ready own mx,by simpa using far⟩

#print axioms Loop.decided
#print axioms claim
end ApplyClaims
