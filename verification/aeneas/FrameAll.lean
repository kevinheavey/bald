import FrameKept

/-! All input sections of a link together: from what the walk through them and the collector give (`FrameAnyLink.any_finds`, `any_link`) and the claim's own list of
functions (`described`) to the claim about unwind data in the finished file. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open SystemLink.Meaning (Case)
open SystemLink.Frames (Piece)
open SystemLink.Stages (Described Describes Listing Starts Disjoint spans)
open FrameGather (Item isFde)
open FrameServed (frag)
open FrameSections (bytes place)
open FrameStored (IsFile)
open FrameKept (Id)
open bald_output_apply_eh (write_eh_frame)
open bald_eh_frame (CieKey)
namespace FrameAll
variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {τ : Type} [Foreign τ] [Calls τ]
variable {ρ : Type} [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ]
variable {κ : Type} [_root_.bald_eh_frame_collect.Foreign κ]

/-- The sections `zs` with unwind data. -/
structure Inputs (cs : Case) (c : FragContext (σ := τ)) (src : Nat → bald_eh_frame.Source (σ := σ)) (at_ : Id → Nat) (zs : List (Id × List (FrameMixed.Part CieKey))) : Prop where
  each : ∀ z ∈ zs, FrameComes.Section cs c src (at_ z.1) z.1 z.2 ∧ FrameMixed.Owned [] z.2
  /-- A target of the collector stands for one symbol of the claim. -/
  one : ∀ i n j m t, FrameSaid.Named src i n t → FrameSaid.Named src j m t →
    cs.link.key cs.program.atoms[i]!.file n = cs.link.key cs.program.atoms[j]!.file m

/-- What `any_link` says about the collector's result. -/
structure Result (zs : List (Id × List (FrameMixed.Part CieKey))) (eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)) (out : List (Item CieKey × Nat)) : Prop where
  made : FrameGather.Collected eh out
  linked : FrameGather.Linked out
  has : List.Forall₂ (fun (x : Id × FrameMany.Live CieKey) i => FrameMany.Has x.1 x.2 i) (FrameMany.all zs) (FrameGather.fdes out)
  from_ : ∀ e ∈ out, ∃ z ∈ zs, FrameMany.From z.1 z.2 e.1

/-- Bald keeps the function `d`, whose record is in one of the sections, and it is no resolver of an indirect function. -/
structure Keeps (cs : Case) (at_ : Id → Nat) (zs : List (Id × List (FrameMixed.Part CieKey))) (keep : SystemLink.Meaning.Section → Bool) (d : Described) : Prop where
  data : cs.data d.atom = cs.program.atoms[d.atom]!.data
  part : ∃ z ∈ zs, at_ z.1 = d.atom ∧ ∃ a b o k, FrameMixed.Part.fde a b o k true ∈ z.2 ∧ a.val = d.record.start
  plain : ∀ x, d.record.subject = .ok x → cs.indirect (cs.link.key cs.program.atoms[d.atom]!.file x.symbol) = false
  room : ∀ base, cs.places.base[d.code]? = some base → 0 ≤ (base : Int)+d.offset ∧ (base : Int)+d.offset < 2^64

/-- **The claim about unwind data holds for the file after `write_eh_frame`**, for all functions that the claim lists. `l` is where their records are, and
`ys` are Bald's own for its PLT. -/
theorem lists {par : bald_par.Par} {cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := ρ)} {preserve : Bool} {out_ image : FrameSections.Image}
    {files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := ρ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)} {c : FragContext (σ := τ)} {cs : Case} {src : Nat → bald_eh_frame.Source (σ := σ)} {at_ : Id → Nat}
    {zs : List (Id × List (FrameMixed.Part CieKey))} {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)} {out : List (Item CieKey × Nat)}
    (given : FrameBody.Given par cache out_ files layout osec hdr c) (stored : FrameFields.Stored τ) (fixed : FrameWriter.Static c) (collect : FrameWriteRun.collects c = true)
    (inputs : Inputs cs c src at_ zs) (result : Result zs eh out) (some_ : out ≠ []) {ps : List FramePlans.Plan}
    (plt : FrameRights.Plt cs layout osec eh out (FrameComes.origin cs at_) ps) (sizes : layout.eh.size.val = eh.size.val+FramePlt.total_ ps ∧ layout.eh.fde_count.val = eh.fde_count.val+ps.length)
    (placed : FrameRights.Placed cs c (osec.addr.val+layout.eh.base.val) (eh.frags.val.map frag)) (short : layout.eh.fde_count.val < 2^32)
    (low : osec.addr.val+layout.eh.base.val+layout.eh.size.val < 2^63 ∧ hdr.addr.val+4 < 2^63)
    (ran : write_eh_frame par cache preserve out_ files layout = ok (.Ok (),image)) (file : IsFile cs.bytes (bytes image))
    (mapped : FrameFilled.Mapped cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) layout.eh.size.val hdr.addr.val (place hdr) layout.eh.fde_count.val)
    {keep : SystemLink.Meaning.Section → Bool} {ds : List Described} (described : SystemLink.Stages.described cs.program keep = .ok ds) (keeps : ∀ d ∈ ds, Keeps cs at_ zs keep d) :
    ∃ (xs ys : List Piece) (l : Listing), xs.length = out.length ∧ l.length = ds.length ∧
      (∀ (n : Nat) y m g x, out[n]? = some (y,m) → eh.frags.val[n]? = some g → xs[n]? = some x →
        FrameRights.Called cs (osec.addr.val+layout.eh.base.val) (FrameComes.origin cs at_ y) (isFde y.record) g x) ∧ List.Forall₂ (FramePlt.Spans layout.eh osec layout.outsecs) ps.reverse (spans ys) ∧
      SystemLink.Frames.total (xs ++ ys)+4 = layout.eh.size.val ∧
      (∀ x ∈ ds.zip l, ∃ (n : Nat) (y : Item CieKey) (m : Nat) (g : FrameDrawn.Got), out[n]? = some (y,m) ∧ eh.frags.val[n]? = some g ∧ isFde y.record = true ∧
        x.2 = osec.addr.val+layout.eh.base.val+g.out_off.val ∧ FrameRights.Kept cs x.1 (FrameComes.origin cs at_ y)) ∧ (Disjoint (spans (xs ++ ys)) → (∀ x ∈ spans (xs ++ ys), x.code < 2^63) →
        (cs.options.static = true → ∀ x ∈ cs.present, SystemLink.Frames.named (cs.data x.1) = true →
          Starts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) (xs ++ ys) (ds.zip l) x.1 x.2) → l.Lists cs ds) := by
  have comes : ∀ e ∈ out, FrameRights.Comes cs c (FrameSaid.Says cs (FrameSaid.Named src)) e.1 (FrameComes.origin cs at_ e.1) := fun e m => by
    obtain ⟨z,mz,from_⟩ := result.from_ e m
    exact FrameComes.comes (inputs.each z mz).1 from_
  have len := result.made.frags.length_eq
  -- The place of each function's record.
  have spot : ∀ d ∈ ds, ∃ a : Nat, ∃ (n : Nat) (y : Item CieKey) (m : Nat) (g : FrameDrawn.Got), out[n]? = some (y,m) ∧ eh.frags.val[n]? = some g ∧ isFde y.record = true ∧
      a = osec.addr.val+layout.eh.base.val+g.out_off.val ∧ FrameRights.Kept cs d (FrameComes.origin cs at_ y) := by
    intro d m
    obtain ⟨_,_,rs,x,off,read,is⟩ := SystemLink.Stages.describes described m
    obtain ⟨data,⟨z,mz,atom,part⟩,plain,room⟩ := keeps d m
    obtain ⟨sect,own⟩ := inputs.each z mz
    obtain ⟨n,y,k,hy,fde,kept⟩ := FrameKept.kept sect own (zs := zs) mz result.has atom.symm data (by rw [data]; exact read) is part (plain x is.subject) room
    have lt := (List.getElem?_eq_some_iff.mp hy).1
    exact ⟨_,n,y,k,_,hy,List.getElem?_eq_getElem (by omega),fde,rfl,kept⟩
  obtain ⟨l,long_,all⟩ : ∃ l : List Nat, l.length = ds.length ∧ ∀ x ∈ ds.zip l, ∃ (n : Nat) (y : Item CieKey) (m : Nat) (g : FrameDrawn.Got), out[n]? = some (y,m) ∧
      eh.frags.val[n]? = some g ∧ isFde y.record = true ∧ x.2 = osec.addr.val+layout.eh.base.val+g.out_off.val ∧ FrameRights.Kept cs x.1 (FrameComes.origin cs at_ y) := by
    clear keeps described
    induction ds with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons d ds ih =>
      obtain ⟨a,here⟩ := spot d List.mem_cons_self
      obtain ⟨l,long_,all⟩ := ih fun d m => spot d (List.mem_cons_of_mem _ m)
      refine ⟨a :: l,by simp [long_],fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact here
      · exact all x m
  obtain ⟨xs,ys,size,called,spans_,total,rest⟩ := FrameRights.rights_lists given stored fixed collect result.made result.linked some_ plt sizes placed (FrameSaid.twins inputs.one) comes short low ran file mapped
  exact ⟨xs,ys,l,size,long_,called,spans_,total,all,fun disjoint small starts => rest disjoint small long_ all starts⟩

#print axioms lists
end FrameAll
