import DriverPositiveExampleCommand
import DriverWriterAbsentLayout

/-! Join successful calls on the original GNU PC pair. The relation
records the caller's moves, not the chosen variants. In particular the
dynamic observation must be defined, and neither a failed scan nor a
failed prepare can count as an absent field. The totality theorem below
constructs the relation for any surrounding layout at this boundary. -/
open Aeneas Aeneas.Std Result LoadStage HeaderHandover
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace LinkReference.Equivalence.DriverWriterAbsent
open DriverProductionSlots DriverPositiveExample DriverGnuDomain
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open CoreLink LinkEvaluate DriverRouteEvidence.Witness in
theorem selected : AsksSystemFor inv PC.files args PC.program := by
  have hands : HandsFor inv PC.files args stateOf.job :=
    .intro (words := words) (by kernel_rfl) plugged (by kernel_rfl) given (by kernel_rfl)
      ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl)) (.inr (by rw [job_]; kernel_rfl))
  rw [job_] at hands
  exact .intro hands ((go_is _ _).symm.trans PC.opens) ((go_is _ _).symm.trans PC.programs)
    PC.covers PC.within

#print axioms selected

structure Options (α : Type) where
  binding : α → Bool
  supplied : Bool
  empty : Bool
  keep : List (String × Bool) → Bool
  route : DriverNoIPLT.Route
  magic : DriverNoInterpreter.Magic
  headerless : Bool
  segments : DriverNoInterpreter.Segments
  ends : Std.U64 × Std.U64
  required : Bool

variable {σ τ δ α : Type} [bald_reloc_scan_x86_64.Foreign σ] [bald_reloc_scan_x86_64.Calls σ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]

noncomputable def observe (a : Options α) (s : Command.State) (ds : List Demands) :=
  DriverNoDynamicInfo.projected PC.program s.job ds a.binding a.supplied a.empty a.keep

/-- Read both the vector and the index from the *returned* OutSecs. -/
def prepare (a : Options α) (out : DriverNoIPLT.Out) (x : Layout (σ := δ)) :=
  let xs : Slice Step.Section := over (fun s =>
    ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
      s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩)
    out.secs.slice
  DriverNoInterpreter.prepare x xs out.by_name (.new _)
    a.magic a.headerless a.segments a.ends a.required

/-- The extraction boundary. Files, flags, placements, scriptless name
index and the candidate layout refer to this call. The copy of the
section vector through configuration is proved by guard, below. -/
def Reached (p : BaldStage.Program σ) (jobs : Jobs σ) (flags : Slice Std.U8)
    (files : DriverNoIPLT.Files (τ := τ)) (o : DriverNoIPLT.Origins (τ := τ))
    (out : OutSecs) (a : Options α) (x y : Layout (σ := δ)) : Prop :=
  ∃ s rs ds, ∃ ss : Slice Scan, ∃ base iplt r,
    (inv.interpret p.settings.words : CoreLink.Snapshot _) = pure s ∧
    List.Forall₂ (fun i => full (jobs i)) (List.range p.files.length) rs ∧
    List.Forall₂ DriverNoDynamicInfo.ran rs ds ∧
    ds.mapM publish = some ss.val ∧
    dynamic x (observe a s ds) = some base ∧
    DriverNoIPLT.Calls files o flags ss (forIPLT out) a.route.routing a.route.retpoline
      a.route.ibt a.route.pac a.route.replacing iplt r ∧
    prepare a r.2 (DriverNoIPLT.store base r) = ok y

variable {p : BaldStage.Program σ} {jobs : Jobs σ} {flags : Slice Std.U8}
  {files : DriverNoIPLT.Files (τ := τ)} {o : DriverNoIPLT.Origins (τ := τ)}
  {out : OutSecs} {ps : Places} {stage : BaldStage.Sections} {order : Slice LoadBody.Id}
  {ys : Slice Step.Section} {x y : Layout (σ := δ)} {a : Options α}

theorem sameRuns {rs : List (DriverNoDynamicInfo.Ranges σ)} {ds es}
    (d : List.Forall₂ DriverNoDynamicInfo.ran rs ds)
    (e : List.Forall₂ DriverNoDynamicInfo.ran rs es) : ds = es := by
  induction d generalizing es with
  | nil => cases e; rfl
  | cons f _ ih =>
    cases e with
    | cons g rest =>
      obtain ⟨_,_,_,u⟩ := f
      obtain ⟨_,_,_,v⟩ := g
      have both := ParseRun.same (u.symm.trans v)
      exact congrArg₂ List.cons (congrArg (fun z => z.2.2) both) (ih rest)

theorem allRows (h : Scheduled p jobs flags false) {rs}
    (ordered : List.Forall₂ (fun i => full (jobs i)) (List.range p.files.length) rs) :
    ∀ r ∈ rs, DriverNoDynamicInfo.eligible r := by
  intro r m
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  have lt : k < (List.range p.files.length).length := ordered.length_eq.symm ▸ hk
  obtain ⟨job,idx⟩ := (List.forall₂_iff_get.mp ordered).2 k lt hk
  obtain ⟨s,lo,hi,run,le,reads⟩ := h.direct _ (List.mem_range.mp (List.getElem_mem lt))
  have eq := ParseRun.same (idx.symm.trans run)
  simp only [core.ops.range.Range.mk.injEq] at eq
  unfold DriverNoDynamicInfo.eligible
  simp only [List.get_eq_getElem] at job eq
  rw [job,eq.1,eq.2]
  exact ⟨s,⟨lo,hi⟩,run,⟨le,le_refl _⟩,reads⟩

variable (site : Site p jobs flags files out ps stage order ys x)
include site

theorem length : p.files.length = PC.program.link.source.files.size := by
  simpa using congrArg List.length site.chosen

/-- All successful traces, including one supplied by a caller. Neither
the dynamic discriminant nor the IFUNC or interpreter id is a premise. -/
theorem guard (go : Reached p jobs flags files o out a x y) :
    Three y ∧ y.sections = x.sections ∧ y.synthetic.eh_sec = x.synthetic.eh_sec ∧
    y.sections.order.val = order.val ∧ y.sections.outsecs.val = ys.val.map DriverAddressPass.output ∧
    y.image.phdr = false := by
  obtain ⟨s,rs,ds,ss,base,iplt,r,parse,ordered,runs,finished,copy,calls,prepared⟩ := go
  have count := ordered.length_eq.symm.trans (List.length_range.trans (length site))
  obtain ⟨_,_,s',ds',parse',_,runs',_,decision⟩ :=
    DriverNoDynamicInfo.gnu (α := α) pc selected rs
      (allRows site.schedule ordered) count
  rw [site.command] at parse
  have states : s = s' := by
    have eq := congrArg (fun z : CoreLink.Snapshot Command.State => z.run PC.files) (parse.symm.trans parse')
    exact Except.ok.inj eq
  subst s'
  obtain rfl := sameRuns runs runs'
  unfold observe at copy
  rw [(decision a.binding a.supplied a.empty a.keep).1] at copy
  have actual : base = {x with dynamic := {x.dynamic with info := none}} :=
    (Option.some.inj copy).symm
  have n : ss.val.length = p.files.length := by
    have fit : p.files.length ≤ Std.Usize.max := by
      rw [← show files.val.length = p.files.length by simpa using congrArg List.length site.same]
      exact files.property
    obtain ⟨actual,h⟩ := shared site.schedule fit ordered runs
    exact (congrArg List.length (Option.some.inj (finished.symm.trans h.finish))).trans h.count
  have sent : DriverNoIPLT.Delivered copies p jobs files o flags (forIPLT out) a.route
      (DriverNoIPLT.store base r) iplt r :=
    ⟨ss,(sameBatch ordered runs).trans finished,n,calls,rfl⟩
  obtain ⟨_,eq,_,_⟩ := DriverNoIPLT.guard (inputs site.schedule) sent
  subst r
  subst base
  unfold prepare at prepared
  obtain rfl := ParseRun.same (prepared.symm.trans
    (DriverNoInterpreter.static (x := (DriverNoIPLT.store {x with dynamic := {x.dynamic with info := none}} (none,forIPLT out)))
        (bins site.fill) _ site.gnu rfl _ _ _ _ _))
  exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,site.addressOrder,site.sections,rfl⟩

/-- Existence does not require any successful guard or layout return.
The original program is selected by its actual raw GNU argument list. -/
theorem production (o : DriverNoIPLT.Origins (τ := τ)) (a : Options α) :
    ∃ y, Reached p jobs flags files o out a x y ∧ Three y ∧
      y.sections = x.sections ∧ y.synthetic.eh_sec = x.synthetic.eh_sec := by
  obtain ⟨rs,ordered,good⟩ := ranges site.schedule
  have count := ordered.length_eq.symm.trans (List.length_range.trans (length site))
  obtain ⟨_,_,s,ds,parse,_,runs,_,decision⟩ :=
    DriverNoDynamicInfo.gnu (α := α) pc selected rs good count
  have fit : p.files.length ≤ Std.Usize.max := by
    rw [← show files.val.length = p.files.length by simpa using congrArg List.length site.same]
    exact files.property
  obtain ⟨ss,same⟩ := shared site.schedule fit ordered runs
  obtain ⟨t,call,_⟩ := DriverNoIPLT.configured files o flags ss same.ordinary
    (forIPLT out) a.route.routing a.route.retpoline a.route.ibt a.route.pac a.route.replacing
  let base := {x with dynamic := {x.dynamic with info := none}}
  have copy : dynamic x (observe a s ds) = some base := by
    unfold observe
    rw [(decision a.binding a.supplied a.empty a.keep).1]
    rfl
  let step := DriverNoIPLT.store base (none,forIPLT out)
  let y := DriverNoInterpreter.install step none (false,step.image.phnum)
  rw [← site.command] at parse
  have go : Reached p jobs flags files o out a x y :=
    ⟨s,rs,ds,ss,base,t,(none,forIPLT out),parse,ordered,runs,same.finish,copy,call,
      DriverNoInterpreter.static (x := step)
        (bins site.fill) _ site.gnu rfl _ _ _ _ _⟩
  exact ⟨y,go,(guard site go).1,rfl,rfl⟩

#print axioms sameRuns
#print axioms allRows
#print axioms length
#print axioms guard
#print axioms production
end LinkReference.Equivalence.DriverWriterAbsent
