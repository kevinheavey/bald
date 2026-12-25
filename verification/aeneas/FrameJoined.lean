import FrameCollected
import FrameShipped

/-! From the collector to the writer of unwind records: `FrameClaims.Writer` holds if layout passes on what `collect_with_policy` returned. -/
open Aeneas Aeneas.Std Result
open BaldStage LinkReference LinkReference.Frames
open FrameShipped (Shipped)
namespace FrameJoined
variable {ρ : Type} [_root_.bald_output_apply_types.Foreign ρ]
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]
variable {υ : Type} [_root_.bald_eh_frame.Foreign υ] [_root_.bald_eh_frame.Calls υ]
local notation "Out" => _root_.bald_output_apply_types.bald_layout_merge_types.OutputSection

/-- The sections `parts` of the files `link` that the reference reads its records from, one list for each section. -/
def Sources (r : Request) (x : Audit.Input) (link : List ByteArray) (parts : List LinkObjects.Part) (rss : List (List Frames.Record)) : Prop :=
  ∃ j, Runtime.input r = .ok (j,link) ∧ parts = (j.parts.partition (·.block.unwind)).1 ∧ parts.mapM (Frames.read link) = .ok rss ∧ x.raw = rss.flatten

theorem sources {r : Request} {x : Audit.Input} (ok : Audit.prepare r = .ok x) : ∃ link parts rss, Sources r x link parts rss := by
  unfold Audit.prepare at ok
  obtain ⟨⟨j,files⟩,input,ok⟩ := FrameCells.ok_bind ok
  dsimp only at ok
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := FrameCells.ok_bind ok
    obtain ⟨rss,read,ok⟩ := FrameCells.ok_bind ok
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst ok
    exact ⟨_,_,rss,_,input,rfl,read,rfl⟩

/-- What the reference links in runtime mode, it reads all records of. -/
theorem prepared {files : CoreLink.Files} {args : List String} {d : Demand} (asks : Equivalence.Asks files args d) (linked : BaldStage.Linked files args)
    (mode : d.mode = .runtime) : ∃ x, Audit.prepare d.request = .ok x := by
  obtain ⟨img,ok⟩ := Option.isSome_iff_exists.mp linked
  obtain ⟨own,built,_⟩ := Equivalence.reference_link asks ok
  rw [mode] at built
  have plain : d.request.options.script = none := by cases asks; assumption
  obtain ⟨img,made,_⟩ := FrameCells.ok_bind (show Runtime.link d.request = .ok own from built)
  unfold Runtime.prepare at made
  obtain ⟨⟨j,files⟩,input,made⟩ := FrameCells.ok_bind made
  simp only [plain] at made
  unfold Runtime.place at made
  dsimp only at made
  obtain ⟨_,_,made⟩ := FrameCells.ok_bind made
  obtain ⟨all,read,_⟩ := FrameCells.ok_bind made
  unfold Audit.prepare
  simp only [input,plain,Option.isSome_none,Bool.false_eq_true,ite_false,Bind.bind,Except.bind,pure,Except.pure]
  simp only [read]
  exact ⟨_,rfl⟩

/-- The code sections that the link keeps. -/
def kept (x : Audit.Input) (code : Nat) : Bool := x.job.parts.any fun p => p.block.id == code

/-- Layout passes on what the collector returned. -/
structure Passed (eh : _root_.bald_eh_frame.bald_layout_script_types.EhFrames) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  frags : ∀ fs : List _root_.bald_eh_frame_collect.bald_layout_script_types.Frag, eh.frags.val = fs.map FrameWholeLink.frag → c.layout.eh.frags.val = fs.map FrameServed.frag
  size : layout.eh.size = eh.size
  small : eh.size.val < 2^32-16

omit [bald_output_apply_eh.Calls σ] in
/-- **The collector succeeds, and layout gets the live records from it.** Without live records, it gets nothing to write. -/
theorem collector {x : Audit.Input} (l : LinkPlan.Layout)
    (sections_ : FrameSection.Linked υ) (outputs : FrameOutput.Linked υ)
    (nothing : _root_.bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := υ) = ok ⟨false,false,false,false,false⟩)
    (serial : FrameWholeLink.Serial υ) (parallel : FrameWholeLink.Parallel υ) (boxes : FrameTrack.Boxes υ) (collects : FramePlan.Collects υ)
    (cpar : bald_par.Par) (diags : _root_.bald_eh_frame.bald_args_diagnostics.Diagnostics)
    (objects : Slice _root_.bald_eh_frame.bald_input_types.ObjectFile) (resolution : _root_.bald_eh_frame.bald_resolve_types.Resolution)
    (placements : Slice (Slice _root_.bald_eh_frame.bald_layout_placement.Placement)) (policy : _root_.bald_eh_frame.bald_eh_frame_policy.Policy)
    {ats : alloc.vec.Vec _root_.bald_eh_frame.bald_input_types.InputSectionId} (inputs : _root_.bald_eh_frame.input_sections (σ := υ) cpar placements = ok ats)
    {link : List ByteArray} {parts : List LinkObjects.Part} {rss : List (List Frames.Record)} {id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId}
    (read : parts.mapM (Frames.read link) = .ok rss) (all : x.raw = rss.flatten)
    (same : List.Forall₂ (FrameCollected.Read (σ := υ) objects resolution placements link (kept x) id) parts ats.val)
    (few : parts.length + rss.flatten.length < 4294967295) (many : parts.length < Std.Usize.max) :
    ∃ eh, _root_.bald_eh_frame.collect_with_policy (σ := υ) cpar diags objects resolution placements policy = ok (.Ok eh) ∧
      (x.records = [] → eh.frags.val = [] ∧ eh.size.val = 0) ∧ (eh.table ≠ .Omit → eh.fde_count.val = x.records.length) ∧
      ∀ {layout} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}, x.records ≠ [] → Passed (σ := σ) eh layout c →
        (∀ q ∈ parts, ∃ s, s.id = FrameServed.ident (id q) ∧ FrameServed.Serves c link (kept x) l q s) → ∃ fs, FrameShipped.Collected x l layout c link parts id fs := by
  obtain ⟨eh,run,is⟩ := FrameCollected.reference_records sections_ outputs nothing serial parallel cpar diags objects resolution placements policy boxes collects inputs read same
    few many l
  have records_ : rss.flatten.filter (fun r => kept x r.code) = x.records := by rw [← all]; rfl
  simp only [records_] at is
  refine ⟨eh,run,fun e => ?_,fun table => ?_,fun some_ passed serves => ?_⟩
  · rw [ite_eq_left e] at is; exact ⟨is.1,is.2.1⟩
  · split at is
    · rename_i e; rw [e]; exact is.2.2 table
    · obtain ⟨_,_,_,_,count⟩ := is; exact count table
  · rw [ite_eq_right some_] at is
    obtain ⟨fs,frags,shown,size,_⟩ := is
    exact ⟨fs,shown,passed.frags fs frags,serves,by rw [passed.size,size],by rw [passed.size]; exact passed.small⟩

omit [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ] [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ] in
/-- **`Supplied.sizes` for a link in runtime mode**: if the reference links the inputs, the collector succeeds. `calls` says that the stage
gives the collector's result, and `same` that the collector reads the same sections. -/
theorem sizes {s : Stages ρ} {files : CoreLink.Files} {args : List String} {d : Demand} {raw : List ByteArray} {m : Match} {p : BaldStage.Program ρ} {xs}
    (understood : Understood s files args d xs raw m p) (linked : BaldStage.Linked files args) (mode : d.mode = .runtime)
    (sections_ : FrameSection.Linked υ) (outputs : FrameOutput.Linked υ)
    (nothing : _root_.bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := υ) = ok ⟨false,false,false,false,false⟩)
    (serial : FrameWholeLink.Serial υ) (parallel : FrameWholeLink.Parallel υ) (boxes : FrameTrack.Boxes υ) (collects : FramePlan.Collects υ)
    (cpar : bald_par.Par) (diags : _root_.bald_eh_frame.bald_args_diagnostics.Diagnostics)
    (objects : Slice _root_.bald_eh_frame.bald_input_types.ObjectFile) (resolution : _root_.bald_eh_frame.bald_resolve_types.Resolution)
    (placements : Slice (Slice _root_.bald_eh_frame.bald_layout_placement.Placement)) (policy : _root_.bald_eh_frame.bald_eh_frame_policy.Policy)
    {ats : alloc.vec.Vec _root_.bald_eh_frame.bald_input_types.InputSectionId} (inputs : _root_.bald_eh_frame.input_sections (σ := υ) cpar placements = ok ats)
    {id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId}
    (same : ∀ x link parts rss, Audit.prepare d.request = .ok x → Sources d.request x link parts rss →
      List.Forall₂ (FrameCollected.Read (σ := υ) objects resolution placements link (kept x) id) parts ats.val ∧
        parts.length + rss.flatten.length < 4294967295 ∧ parts.length < Std.Usize.max)
    (calls : ∀ eh, _root_.bald_eh_frame.collect_with_policy (σ := υ) cpar diags objects resolution placements policy = ok (.Ok eh) → (s.unwind p).isSome) :
    (s.unwind p).isSome := by
  obtain ⟨x,ready⟩ := prepared understood.asks linked mode
  obtain ⟨link,parts,rss,from_⟩ := sources ready
  obtain ⟨read,few,many⟩ := same x link parts rss ready from_
  obtain ⟨_,_,_,reads,all⟩ := from_
  obtain ⟨eh,run,_⟩ := FrameCollected.reference_records sections_ outputs nothing serial parallel cpar diags objects resolution placements policy boxes collects inputs reads read
    few many default
  exact calls eh run

/-- **For an x86-64 link with an index and a live function, `Writer` follows from what the collector and the writer read and what layout settles.**
The collector succeeds, and `ship` and `passed` say how the stages use it. -/
theorem joined {s : Stages ρ} {files : CoreLink.Files} {args : List String} {d : Demand} {raw : List ByteArray} {m : Match} {p : BaldStage.Program ρ}
    {sizes : List Nat} {o : Sections} {a : Addresses} {t : Target} {g : Plan} {xs} (placed : Placed s files args d xs raw m p sizes o a t g)
    {x : Audit.Input} (runtime : t.runtime = some x) (asked : d.index = true) (some_ : x.records ≠ [])
    {q : _root_.bald_output_apply_types.bald_layout_placement.Segment} (named : a.index = some q) {fr hd : Out} (framed : Framed o a q fr hd)
    (loaded : fr.flags.val &&& 2 ≠ 0 ∧ hd.flags.val &&& 2 ≠ 0) (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    (sections_ : FrameSection.Linked υ) (outputs : FrameOutput.Linked υ)
    (nothing : _root_.bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := υ) = ok ⟨false,false,false,false,false⟩)
    (serial : FrameWholeLink.Serial υ) (parallel : FrameWholeLink.Parallel υ) (boxes : FrameTrack.Boxes υ) (collects : FramePlan.Collects υ)
    (cpar : bald_par.Par) (diags : _root_.bald_eh_frame.bald_args_diagnostics.Diagnostics)
    (objects : Slice _root_.bald_eh_frame.bald_input_types.ObjectFile) (resolution : _root_.bald_eh_frame.bald_resolve_types.Resolution)
    (placements : Slice (Slice _root_.bald_eh_frame.bald_layout_placement.Placement)) (policy : _root_.bald_eh_frame.bald_eh_frame_policy.Policy)
    {ats : alloc.vec.Vec _root_.bald_eh_frame.bald_input_types.InputSectionId} (inputs : _root_.bald_eh_frame.input_sections (σ := υ) cpar placements = ok ats)
    {link : List ByteArray} {parts : List LinkObjects.Part} {rss : List (List Frames.Record)} {id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId}
    (read : parts.mapM (Frames.read link) = .ok rss) (all : x.raw = rss.flatten)
    (same : List.Forall₂ (FrameCollected.Read (σ := υ) objects resolution placements link (kept x) id) parts ats.val)
    (few : parts.length + rss.flatten.length < 4294967295) (many : parts.length < Std.Usize.max) :
    ∃ eh, _root_.bald_eh_frame.collect_with_policy (σ := υ) cpar diags objects resolution placements policy = ok (.Ok eh) ∧
      ∀ {par cache preserve objects' layout osec hdr} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}, Passed (σ := σ) eh layout c →
        eh.table ≠ .Omit → layout.eh.fde_count = eh.fde_count → Shipped (σ := σ) s p o a fr hd par cache preserve objects' layout osec hdr c →
        (∀ q ∈ parts, ∃ s, s.id = FrameServed.ident (id q) ∧ FrameServed.Serves c link (kept x) (g.layout a t) q s) →
        Nonempty (FrameClaims.Writer s d p o a t g) := by
  obtain ⟨eh,run,_,count,is⟩ := collector (σ := σ) (τ := τ) (g.layout a t) sections_ outputs nothing serial parallel boxes collects cpar diags objects resolution placements
    policy inputs read all same few many
  refine ⟨eh,run,fun passed table counted ship serves => ?_⟩
  obtain ⟨_,got⟩ := is some_ passed serves
  exact FrameShipped.collected placed runtime asked some_ named framed loaded solid ship got (by rw [counted,count table])

#print axioms sources
#print axioms prepared
#print axioms sizes
#print axioms collector
#print axioms joined
end FrameJoined
