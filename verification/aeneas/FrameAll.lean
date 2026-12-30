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

/-- Where the output has the record of `d`, if its section starts at `base`: at the place of the first fragment that comes from there. -/
def address (base : Nat) (eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)) (out : List (Item CieKey × Nat)) (at_ : Id → Nat) (d : Described) : Nat :=
  base + match (out.zip eh.frags.val).find? fun e => isFde e.1.1.record && (at_ e.1.1.file == d.atom && e.1.1.record.in_off.val == d.record.start) with
    | some e => e.2.out_off.val
    | none => 0

/-- **The claim about unwind data holds for the file after `write_eh_frame`**, for all functions that the claim lists. `l` is where their records are, and
`ys` are Bald's own for its PLT. -/
theorem lists
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)} {c : FragContext (σ := τ)} {cs : Case} {src : Nat → bald_eh_frame.Source (σ := σ)} {at_ : Id → Nat}
    {zs : List (Id × List (FrameMixed.Part CieKey))} {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)} {out : List (Item CieKey × Nat)}
    (left : FrameBody.Left cs layout osec c hdr hdrAt) (stored : FrameFields.Stored τ) (fixed : FrameWriter.Static c) (collect : FrameWriteRun.collects c = true)
    (inputs : Inputs cs c src at_ zs) (result : Result zs eh out) (some_ : out ≠ []) {ps : List FramePlans.Plan}
    (plt : FrameRights.Plt cs layout osec eh out (FrameComes.origin cs at_) ps) (sizes : layout.eh.size.val = eh.size.val+FramePlt.total_ ps ∧ layout.eh.fde_count.val = eh.fde_count.val+ps.length)
    (placed : FrameRights.Placed cs c (osec.addr.val+layout.eh.base.val) (eh.frags.val.map frag)) (short : layout.eh.fde_count.val < 2^32)
    (low : osec.addr.val+layout.eh.base.val+layout.eh.size.val < 2^63)
    (mapped : FrameFilled.Mapped cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) layout.eh.size.val hdr hdrAt layout.eh.fde_count.val)
    {keep : SystemLink.Meaning.Section → Bool} {ds : List Described} (described : SystemLink.Stages.described cs.program keep = .ok ds) (keeps : ∀ d ∈ ds, Keeps cs at_ zs keep d) :
    ∃ (xs ys : List Piece) (l : Listing), xs.length = out.length ∧ l = ds.map (address (osec.addr.val+layout.eh.base.val) eh out at_) ∧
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
  have spot : ∀ d ∈ ds, ∃ (n : Nat) (y : Item CieKey) (m : Nat) (g : FrameDrawn.Got), out[n]? = some (y,m) ∧ eh.frags.val[n]? = some g ∧ isFde y.record = true ∧
      address (osec.addr.val+layout.eh.base.val) eh out at_ d = osec.addr.val+layout.eh.base.val+g.out_off.val ∧ FrameRights.Kept cs d (FrameComes.origin cs at_ y) := by
    intro d m
    obtain ⟨_,_,rs,x,off,read,is⟩ := SystemLink.Stages.describes described m
    obtain ⟨data,⟨z,mz,atom,part⟩,plain,room⟩ := keeps d m
    obtain ⟨sect,own⟩ := inputs.each z mz
    obtain ⟨n,y,k,hy,fde,in_,kept⟩ := FrameKept.kept sect own (zs := zs) mz result.has atom.symm data (by rw [data]; exact read) is part (plain x is.subject) room
    have lt := (List.getElem?_eq_some_iff.mp hy).1
    have pair : (out.zip eh.frags.val)[n]? = some ((y,k),eh.frags.val[n]'(by omega)) := List.getElem?_zip_eq_some.mpr ⟨hy,List.getElem?_eq_getElem (by omega)⟩
    have input : at_ y.file = d.atom := kept.input
    unfold address
    cases found : (out.zip eh.frags.val).find? fun e => isFde e.1.1.record && (at_ e.1.1.file == d.atom && e.1.1.record.in_off.val == d.record.start) with
    | none => have := List.find?_eq_none.mp found _ (List.mem_of_getElem? pair); simp [fde,in_,input] at this
    | some e =>
      obtain ⟨⟨y',k'⟩,g⟩ := e
      have right := List.find?_some found
      simp only [Bool.and_eq_true,beq_iff_eq] at right
      obtain ⟨n',at'⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some found)
      obtain ⟨one,two⟩ := List.getElem?_zip_eq_some.mp at'
      have same : FrameComes.origin cs at_ y' = FrameComes.origin cs at_ y := by
        unfold FrameComes.origin
        simp only [right.2.1,right.2.2,input,in_]
      exact ⟨n',y',k',g,one,two,right.1,rfl,same ▸ kept⟩
  obtain ⟨l,is,all⟩ : ∃ l : List Nat, l = ds.map (address (osec.addr.val+layout.eh.base.val) eh out at_) ∧ ∀ x ∈ ds.zip l, ∃ (n : Nat) (y : Item CieKey) (m : Nat) (g : FrameDrawn.Got), out[n]? = some (y,m) ∧
      eh.frags.val[n]? = some g ∧ isFde y.record = true ∧ x.2 = osec.addr.val+layout.eh.base.val+g.out_off.val ∧ FrameRights.Kept cs x.1 (FrameComes.origin cs at_ y) := by
    refine ⟨_,rfl,fun x m => ?_⟩
    obtain ⟨i,h⟩ := List.getElem?_of_mem m
    obtain ⟨one,two⟩ := List.getElem?_zip_eq_some.mp h
    rw [List.getElem?_map,one] at two
    rw [← Option.some.inj two]
    exact spot x.1 (List.mem_of_getElem? one)
  have long_ : l.length = ds.length := by rw [is]; simp
  obtain ⟨xs,ys,size,called,spans_,total,rest⟩ := FrameRights.rights_lists left stored fixed collect result.made result.linked some_ plt sizes placed (FrameSaid.twins inputs.one) comes short low mapped
  exact ⟨xs,ys,l,size,is,called,spans_,total,all,fun disjoint small starts => rest disjoint small long_ all starts⟩

#print axioms lists
end FrameAll
