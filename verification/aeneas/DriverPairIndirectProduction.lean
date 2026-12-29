import DriverImageSlotsProduction
import DriverPairIndirect

/-! One batch for the stripped caller. The returned rows supply the
dispatch and count facts of the resolver trace. Gather runs on those
same rows before filtering and section selection. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverPairIndirect
open DriverProductionSlots SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample DriverProductionObserve DriverScopeJoin
open DriverProductionRoot (Front calls)
open bald_layout_ifunc_aliases.bald_got_types
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Target := bald_layout_ifunc_aliases.bald_got_key.GotTarget

def rows (xs : Slice Scan) : List (DriverImageResolvers.Scan Target) :=
  xs.val.map fun s => ⟨s.ifunc_targets.val,s.canonical_ifuncs.map (·.val)⟩

variable {σ : Type} [Foreign σ] [Calls σ]
  {τ : Type} [bald_layout_ifunc_aliases.Foreign τ] [bald_layout_ifunc_aliases.ForeignCalls τ]
  {T : LinkRoutes.Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : Front T} {t : LinkRoutes.Calls T} {fs : CoreLink.Files}
  {e : Execution u f t fs} {a : R} {d : D}

/-- The install equation observes both projections of the reached scan.
After gather, sharing and retention may discard keys but cannot invent
the first one. The caller still owes these native transport facts. -/
theorem production (v : DriverImageResolvers.View T L Target) (l : Layout T L)
    (out : Output r e.prep a d) (layout : Assigned v l out)
    (reads : DriverScopeDisk.Reads fs .caller)
    (bound : r.bind e.pop = .ok a) (diagnosed : r.diagnose e.pop a = .ok d)
    (p : BaldStage.Program σ) (jobs : Jobs σ)
    (flags : Slice Std.U8) (parallel hasIfuncs : Bool) (schedule : Scheduled p jobs flags false)
    (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (backing : files.val.map (fun f => BaldStage.bytesOf f.data) =
      p.files.map (fun u => BaldStage.bytesOf u.file.data))
    (o : bald_layout_ifunc_aliases.origins.Origins (σ := τ))
    {U : Type} (inst : core.ops.function.Fn U Std.U32 Bool) (imported : U)
    (inputs : p.files.map (fun u => BaldStage.bytesOf u.file.data) =
      e.batch.map DriverProductionRoot.Raw.bytes)
    (changes : Section → Nat → Bool)
    (table : T.Slots → GotTable)
    (install : ∀ (xs : Slice Scan) g, batch jobs p.files.length = some xs.val →
      DriverGotFallback.collect inst imported files o flags false parallel hasIfuncs xs =
        some (ok (.Ok (),g)) →
      (DriverImageSlots.scan out).map (fun s => (v.scans s,table s)) = some (rows xs,g))
    (retain : ∀ (xs : Slice Scan) sample flags' stubs direct,
      batch jobs p.files.length = some xs.val →
      bald_layout_ifunc_aliases.stubs.gather xs (files,o) ⟨false,false,true,false⟩
        flags noStubs ⟨[]⟩ = ok (sample,flags',stubs,direct) →
      ∀ k ∈ v.keys out.plan.slots, k ∈ stubs.keys.val)
    (parsed : (e.batch.map DriverProductionRoot.Raw.bytes).mapM DriverImageResolvers.kinds =
      some ((r.postObjects d).map v.kindsOf))
    (configure : ∃ rest : Option Sections, l.sections out.native =
      if (v.keys out.plan.slots).isEmpty then none else rest)
    (decode : bald_layout_ifunc_aliases.bald_got_key.GotEntry × Std.U64 → SystemLink.Slot × SystemLink.Key)
    {extra} (allowed : PC.program.allows extra = true)
    (headers : DriverOpenStatic.Headers out.jobs.image) :
    let got := table out.plan.slots
    let logical := DriverImageSlots.inventory decode got.entries.val
    let w := DriverImageResolvers.placed v out
    (∃ xs : Slice Scan, batch jobs p.files.length = some xs.val ∧
      DriverGotFallback.collect inst imported files o flags false parallel hasIfuncs xs =
        some (ok (.Ok (),got)) ∧ NoDemand xs.val got ∧
      v.scans out.plan.slots = rows xs ∧ rows xs = [⟨[],none⟩,⟨[],none⟩]) ∧
    got = initial ∧ got.entries.val = [] ∧ logical = {} ∧
    logical.Enough (PC.program.grown extra) changes (fun s => w.base[s]?.isSome) ∧
    v.keys out.plan.slots = [] ∧ l.sections out.native = none ∧ v.ifunc out.native = none ∧
    l.iplt out.native = 0 ∧ l.igot out.native = 0 ∧ w.startup = some (0,0) ∧
    u.run fs DriverFreshExits.argv = .ok out.jobs.image ∧
    LinkRoutes.Stage.link (calls f t) fs DriverFreshExits.argv = some out.jobs.image ∧
    ∃ file, File.open out.jobs.image w.startup = .ok file ∧ file.bytes = out.jobs.image ∧
      (⟨PC.program.grown extra,w,file⟩ : Case).slots = true ∧
      (⟨PC.program.grown extra,w,file⟩ : Case).resolvers = true := by
  have chosen : p.files.map (fun u => BaldStage.bytesOf u.file.data) =
      PC.program.link.source.files.toList.map (·.bytes) := by
    rw [inputs,DriverImageResolvers.inputs e reads,PC.selected,PC.one_is,LinkShared.Run.two_is]
  obtain ⟨xs,ran,n,_,merged,quiet,_⟩ := DriverGotFallback.scheduled p jobs flags false
    parallel hasIfuncs schedule files backing o inst imported PC.program DriverImageSlots.domain chosen changes
  let returned := fun (ys : Slice Scan) g => batch jobs p.files.length = some ys.val ∧
    DriverGotFallback.collect inst imported files o flags false parallel hasIfuncs ys =
      some (ok (.Ok (),g))
  have run : returned xs initial := ⟨ran,merged⟩
  have gathered := DriverGotFallback.gather o files ⟨false,false,true,false⟩ flags xs (by
    intro s mem
    rw [quiet.files s mem]
    exact ⟨rfl,rfl,rfl⟩)
  have h : ScanReturn v l out returned rows table := by
    refine ⟨fun ys g h => install ys g h.1 h.2,?_,?_,?_,parsed,configure⟩
    · intro ys g h
      have len := congrArg List.length (DriverImageResolvers.inputs e reads)
      rw [List.length_map] at len
      erw [rows,List.length_map,← Option.some.inj (ran.symm.trans h.1),n,out.objects,
        e.files,List.length_map,len]
      kernel_rfl
    · intro ys g h s mem active
      rw [rows,← Option.some.inj (ran.symm.trans h.1),List.mem_map] at mem
      obtain ⟨row,m,rfl⟩ := mem
      rw [quiet.files row m] at active
      exact False.elim (active.elim (fun ne => ne rfl) (fun eq => Bool.false_ne_true eq))
    · intro ys g h k mem
      exact False.elim (List.not_mem_nil (retain xs _ _ _ _ ran gathered k mem))
  obtain ⟨gotEq,two,keys,absent,code,words,empty⟩ := paired v l out h layout run reads
  obtain ⟨⟨ys,batchEq,collectEq,noDemand⟩,entries,logical,enough,_,_⟩ :=
    DriverImageSlots.production out (place (T := T) v out) p jobs flags parallel hasIfuncs schedule files
      backing o inst imported chosen changes table
      (fun zs g hz hg => installed v l out h zs g ⟨hz,hg⟩) decode allowed empty headers
  obtain ⟨driver,link,⟨file,read,bytes⟩,check⟩ :=
    written v l out h layout run reads bound diagnosed headers
  have agree := install ys _ batchEq collectEq
  erw [DriverImageSlots.scan,out.plan.hscan,Option.map_some] at agree
  have same : rows ys = rows xs := by
    rw [rows,rows,Option.some.inj (batchEq.symm.trans ran)]
  exact ⟨⟨ys,batchEq,collectEq,noDemand,congrArg Prod.fst (Option.some.inj agree),same.trans two⟩,
    gotEq,entries,logical,enough,keys,absent,by rw [layout.selector,absent]; rfl,
    code,words,empty,driver,link,file,read,bytes,
    (check file read).2 extra allowed⟩

/- A GOT count of zero alone would allow this second row. The stronger
NoDemand.files observation rules it out, even with an empty GOT. -/
namespace Controls

def indirect : Scan :=
  {quiet with ifunc_targets := .from [.Global 3#u32] (by simp; scalar_tac)}

def pair : Slice Scan := .from [quiet,indirect] (by simp; scalar_tac)

theorem zeroGot :
    count pair.val = 0 ∧
    rows pair = [⟨[],none⟩,⟨[.Global 3#u32],none⟩] ∧
    ¬ NoDemand pair.val initial := by
  refine ⟨rfl,rfl,fun h => ?_⟩
  have eq := h.files indirect (by simp [pair])
  have bad := congrArg (fun s : Scan => s.ifunc_targets.val) eq
  change [bald_layout_ifunc_aliases.bald_got_key.GotTarget.Global 3#u32] = [] at bad
  contradiction

#print axioms zeroGot
end Controls

#print axioms production
end LinkReference.Equivalence.DriverPairIndirect
