import DriverProviderPairStrong

/-! The boundary left to production is enumeration and numbering, the
successful shard walks, and settlement on those same shards. The walk
takes the initial masks. Any intervening linkonce or follower pass must
still deliver this input to use the theorem. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair DriverBindTables
open DriverProductionCarry (Kept)
open DriverBindOrdinary.Pair (chosen success)
open DriverPositiveExample.PC (program files)
open DriverResolvedStrong (Run Finish homes)
open BindFinish (Spells)
open SystemLink.Stages (Chosen)
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def letters (s : Slice Std.U8) := s.val.map (·.val)

variable {σ δ : Type} [Foreign σ] [bald_resolve_assign.Foreign δ]
  {us : Slice (Object σ)} {b : BaldStage.Binding (Kept σ)}

open bald_resolve_walk (Table Report Place LawfulFor Steady ShardNotes walk_shard)
open Aeneas.Std.Result (ok)

/-- Supply one shard of Execution from the translated call. The two-file
bound and the GNU unique-policy guard come from the reached input. -/
theorem shard [Calls σ] {reader : DriverReadJoin.Reader σ (Kept σ)}
    {settings i tail strip} (h : DriverBoundPair.Reached reader settings i tail strip us)
    {T R : Type} {inst : Table (σ := Kept σ) T} {hears : Report (σ := Kept σ) R}
    {shows : T → Nat → Option (BindFinish.Walk.Global (σ := Kept σ))}
    {on : bald_resolve_walk.Contents} {Inv : T → Option Nat → List Place → Prop}
    {Does : Place → BindFinish.Walk.Global (σ := Kept σ) → BindFinish.Walk.Global (σ := Kept σ) → Prop}
    (law : LawfulFor Does inst on shows Inv) (steady : Steady Does (walk us) on)
    (fresh : ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
      shows t (show Std.U32 from (on.at_ f.val a.val).id).val = none →
        letters g.name = bald_resolve_walk.spelling infos on (f.val,a.val))
    {initial : T} (inv : Inv initial none []) (clear : ∀ n, shows initial n = none)
    {s : Slice Std.U32} {notes : ShardNotes} {state : R} {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard inst hears (walk us) initial s notes state = ok out) :
    DriverResolvedStrong.Reached (walk us) on infos letters (shows out.1) :=
  DriverResolvedStrong.reached law steady (fun impossible => by cases impossible)
    (by rw [(count h).2]; decide) fresh inv clear ran

#print axioms shard

structure Execution (us : Slice (Object σ)) (b : BaldStage.Binding (Kept σ))
    (δ : Type) [bald_resolve_assign.Foreign δ] where
  spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := δ) → List Nat
  route : List Nat → Nat
  on : Nat → bald_resolve_walk.Contents
  shown : Nat → Nat → Option (BindFinish.Walk.Global (σ := Kept σ))
  small : ∀ n, route n < 16
  schedule : ∀ sh < 16, Schedule (on sh) route sh
  walks : ∀ sh < 16, DriverResolvedStrong.Reached (walk us) (on sh) infos letters (shown sh)
  finish : Finish spell (walk us) on letters shown us.val b

variable [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} (laws : DriverReadJoin.Contracts r)
  (h : Reached r settings i tail strip us) (e : Execution us b δ)
include laws h e

theorem run : Run e.spell (walk us) e.on infos e.route letters e.shown reg us.val positions b chosen.files :=
  ⟨rfl,e.small,fun sh _ => direct laws h (e.on sh),
    fun sh lt => occurs laws h (e.schedule sh lt),e.walks,e.finish⟩

/-- Three different file/symbol queries into the binding. Each returns
a published global with the exact GNU section source. -/
def Binds (us : Slice (Object σ)) (b : BaldStage.Binding (Kept σ))
    (a j : Nat) (n : List Nat) (f : Nat) : Prop :=
  ∃ x s, b.of us.val a j = some x ∧ x ∈ b.globals ∧ Spells x n ∧ x.rank.val = 3 ∧
    x.def = .Section s ∧ s.file.val = f ∧ s.sym.val = 1

theorem binding : Binds us b 0 1 DriverBoundPair.entry.name 0 ∧
    Binds us b 0 pc.symbol demand.name 1 ∧ Binds us b 1 1 provider.name 1 := by
  have cover := run laws h e
  have lift {a j f : Nat} {s z : Relr.Elf.Objects.Symbol} (lt : f < chosen.files.size)
      (row : (infos f).symbols[1]? = some z) (one_ : z.binding = 1) (nz : z.sect ≠ 0)
      (sole_ : DriverResolvedStrong.Sole chosen (CoreLink.ofLetters z.name) f 1)
      (valid : a < chosen.files.size) (use : (infos a).symbols[j]? = some s)
      (global : s.binding ≠ 0) (nm : s.name = z.name) (no : ¬bald_resolve_assign.Three z.name) :
      Binds us b a j s.name f := by
    obtain ⟨x,hit,mem,sp,rank,src⟩ := cover.cover lt row one_ nz sole_.unique valid use global nm
    obtain ⟨_,src_,eq,file,num⟩ := src.resolve_left fun p => no p.1
    exact ⟨x,src_,hit,mem,nm.symm ▸ sp,by rw [rank]; rfl,eq,file,num⟩
  have l : 0 < chosen.files.size := by rw [size]; decide
  have m : 1 < chosen.files.size := by rw [size]; decide
  have no : ¬bald_resolve_assign.Three provider.name := by unfold bald_resolve_assign.Three; decide +kernel
  refine ⟨lift l startRow rfl (by decide) ?_ l startRow (by decide) rfl ?_,
    lift m definition rfl (by decide) ?_ l reference (by decide) rfl no,
    lift m definition rfl (by decide) ?_ m definition (by decide) rfl no⟩
  · rw [show CoreLink.ofLetters DriverBoundPair.entry.name = "_start" by kernel_rfl]
    exact start
  · unfold bald_resolve_assign.Three; decide +kernel
  all_goals
    rw [show CoreLink.ofLetters provider.name = "f" from spelling]
    exact DriverProviderPair.target

theorem bothHomes :
    (homes (DriverResolvedHome.labels paths) us.val b)["_start"]? =
      some (Chosen.home program DriverHomePair.entry) ∧
    (homes (DriverResolvedHome.labels paths) us.val b)["f"]? =
      some (.inside ("b.o",0) 1 0) := by
  have rr := run laws h e
  have a := DriverResolvedStrong.agree (f := 0) (j := 1) (k := DriverHomePair.entry) ordinary success.search success.run order rr
    (by kernel_rfl) (by rw [show program.link.name DriverHomePair.entry = "_start" by kernel_rfl]; exact start)
  have v := DriverResolvedStrong.agree (f := 1) (j := 1) (k := DriverHomePair.target) ordinary success.search success.run order rr
    (by kernel_rfl) (by rw [show program.link.name DriverHomePair.target = "f" by kernel_rfl]; exact DriverProviderPair.target)
  rw [show program.link.name DriverHomePair.entry = "_start" by kernel_rfl] at a
  rw [show program.link.name DriverHomePair.target = "f" by kernel_rfl] at v
  exact ⟨a.2.2.2.2,v.2.2.2.2.trans (congrArg some DriverHomePair.home.1)⟩


/-- Even when a report does not retain the caller, every key it uses
is covered. The selected owner is derived by agree from search. -/
theorem report (other : Chosen) :
    let result := DriverResolvedStrong.report paths us.val b other
    result.used program = other.used program ∧ result.moved program = [] ∧
    (result.conditions program)[2]? = some ("definitions",true) := by
  obtain ⟨raw,batch,val⟩ := h.joined.batch
  have order_ := batch.names.trans order
  have rr := run laws h e
  have held : raw.map DriverProductionRoot.Raw.bytes = reg :=
    Option.some.inj (batch.diskBytes.symm.trans diskBytes)
  have supplied : ∀ k ∈ other.used program, ∃ f j,
      DriverResolvedStrong.Sole chosen (program.link.name k) f j := by
    intro k mem
    have a : ∃ f j, DriverResolvedStrong.Sole chosen (program.link.name DriverHomePair.entry) f j := by
      rw [show program.link.name DriverHomePair.entry = "_start" by kernel_rfl]
      exact ⟨_,_,start⟩
    rw [DriverHomePair.used] at mem
    split at mem
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact a
      · rw [show program.link.name DriverHomePair.target = "f" by kernel_rfl]
        exact ⟨_,_,target⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact a
  have out := DriverResolvedStrong.definitions raw DriverProductionRoot.Raw.path
    DriverProductionRoot.Raw.bytes DriverProductionRoot.Raw.object ordinary success.search
    success.run order_ (spell := e.spell) (inputs := walk us) (on := e.on)
    (infos := infos) (route := e.route) (read := letters) (shown := e.shown) (m := positions)
    (b := b) (by rw [held,← val]; exact rr) other supplied
  rw [batch.names,← val] at out
  exact out

#print axioms run
#print axioms report
#print axioms binding
#print axioms bothHomes
end LinkReference.Equivalence.DriverProviderPair
