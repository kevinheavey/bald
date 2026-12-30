import UnwindKeep127Lists

/-! The claim about unwind data for links that also have records for their PLT. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case Section)
open SystemLink.Stages (Described Listing spans Span)
open FrameGather (Item)
open FrameSections (bytes place)
open FrameKept (Id)
open bald_eh_frame (CieKey)
namespace UnwindPltLists
open UnwindKeep127

variable {cs : Case} {keep : Section → Bool} {ds : List Described} {at_ : Id → Nat} {zs : Sections}
variable {κ : Type} [_root_.bald_eh_frame_collect.Foreign κ]
variable {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)} {out : List (Item CieKey × Nat)}
variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {τ : Type} [bald_output_eh_record.Foreign τ] [bald_output_eh_record.Calls τ]
variable {ρ : Type} [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ]

/-- **The parts of the PLT that have records** lie apart from each other and from the sections with functions of the inputs. The layout owes this. -/
structure Beside (cs : Case) (ds : List Described) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ))
    (osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)) (ps : List FramePlans.Plan) : Prop where
  code : ∀ p ∈ ps, ∀ a, FramePlt.Site layout.eh osec layout.outsecs p a → 0 < p.span.val ∧ a.val < 2^63 ∧
    ∀ d ∈ ds, ∀ b, cs.places.base[d.code]? = some b → a.val+p.span.val ≤ b ∨ b+width cs d.code ≤ a.val
  each : ps.Pairwise fun p q => ∀ a b, FramePlt.Site layout.eh osec layout.outsecs p a → FramePlt.Site layout.eh osec layout.outsecs q b →
    a.val+p.span.val ≤ b.val ∨ b.val+q.span.val ≤ a.val

omit [bald_output_apply_eh.Calls ρ] in
theorem Beside.reversed {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)} {osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)}
    {ps : List FramePlans.Plan} (h : Beside cs ds layout osec ps) : Beside cs ds layout osec ps.reverse :=
  ⟨fun p m => h.code p (List.mem_reverse.mp m),List.pairwise_reverse.mpr (h.each.imp fun k a b x y => (k b a y x).symm)⟩

omit [bald_output_apply_eh.Calls ρ] in
theorem beside {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)} {osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)} {ps : List FramePlans.Plan}
    (apart : Beside cs ds layout osec ps) (bounds : Bounds cs ds) {xs ys : List Span} (own : List.Forall₂ (FramePlt.Spans layout.eh osec layout.outsecs) ps ys)
    (disjoint : SystemLink.Stages.Disjoint xs) (low : ∀ s ∈ xs, s.code < 2^63) (placed : ∀ d ∈ ds, (Listing.codeOf cs d).isSome) (from_ : ∀ s ∈ xs, ∃ d ∈ ds, region cs d = (s.code,s.size)) :
    SystemLink.Stages.Disjoint (xs ++ ys) ∧ ∀ s ∈ xs ++ ys, s.code < 2^63 := by
  have mem : ∀ s ∈ ys, ∃ p ∈ ps, ∃ a, FramePlt.Site layout.eh osec layout.outsecs p a ∧ s.code = a.val ∧ s.size = p.span.val := fun s m => by
    obtain ⟨p,mp,a,site,rfl⟩ := FrameRights.among own s m
    exact ⟨p,mp,a,site,rfl,rfl⟩
  refine ⟨⟨fun s m => ?_,List.pairwise_append.mpr ⟨disjoint.2,?_,fun s ms t mt => ?_⟩⟩,fun s m => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact disjoint.1 s m
    · obtain ⟨p,mp,a,site,_,size⟩ := mem s m
      rw [size]; exact (apart.code p mp a site).1
  · have each := apart.each
    clear mem from_ apart
    induction own with
    | nil => exact .nil
    | @cons p s ps ys one rest ih =>
      obtain ⟨first,each⟩ := List.pairwise_cons.mp each
      obtain ⟨a,site,rfl⟩ := one
      refine .cons (fun t mt => ?_) (ih each)
      obtain ⟨q,mq,b,site',rfl⟩ := FrameRights.among rest t mt
      exact first q mq a b site site'
  · obtain ⟨p,mp,a,site,code,size⟩ := mem t mt
    obtain ⟨d,md,is⟩ := from_ s ms
    obtain ⟨b,base⟩ : ∃ b, cs.places.base[d.code]? = some b := by
      have := placed d md
      unfold Listing.codeOf at this
      cases h : cs.places.base[d.code]? with
      | none => rw [h] at this; cases this
      | some b => exact ⟨b,rfl⟩
    have where_ : address cs d = b+d.offset.toNat := by
      unfold address Listing.codeOf
      rw [base]
      change ((b : Int)+d.offset).toNat = _
      have := bounds.fits d md; omega
    have fits := bounds.fits d md
    have := (apart.code p mp a site).2.2 d md b base
    simp only [region,Prod.mk.injEq] at is
    omega
  · rcases List.mem_append.mp m with m | m
    · exact low s m
    · obtain ⟨p,mp,a,site,code,_⟩ := mem s m
      rw [code]; exact (apart.code p mp a site).2.1

/-- **Links with records for their PLT**, which `ps` are. Without any, this is `plain_lists`. In a static program, the records of the inputs come first. -/
theorem plt_lists {par : bald_par.Par} {cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := ρ)}
    {preserve : Bool} {old image : FrameSections.Image} {files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := ρ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)}
    {c : bald_output_eh_record.FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)}
    (given : FrameBody.Given par cache old files layout osec hdr c) (stored : FrameFields.Stored τ) (fixed : FrameWriter.Static c)
    (collect : FrameWriteRun.collects c = true) (inputs : FrameAll.Inputs cs c src at_ zs) (result : FrameAll.Result zs eh out)
    (some_ : out ≠ []) {ps : List FramePlans.Plan} (plt : FrameRights.Plt cs layout osec eh out (FrameComes.origin cs at_) ps)
    (sizes : layout.eh.size.val = eh.size.val+FramePlt.total_ ps ∧ layout.eh.fde_count.val = eh.fde_count.val+ps.length)
    (passed : c.layout.eh.frags.val = eh.frags.val.map FrameServed.frag)
    (addr : c.osec.addr.val+c.layout.eh.base.val = osec.addr.val+layout.eh.base.val)
    (small : layout.eh.size.val < 2^32-4) (short : layout.eh.fde_count.val < 2^32)
    (low : osec.addr.val+layout.eh.base.val+layout.eh.size.val < 2^63 ∧ hdr.addr.val+4 < 2^63)
    (ran : bald_output_apply_eh.write_eh_frame par cache preserve old files layout = ok (.Ok (),image))
    (file : FrameStored.IsFile cs.bytes (bytes image))
    (region_ : FrameFilled.Mapped cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) layout.eh.size.val hdr.addr.val (place hdr) layout.eh.fde_count.val)
    (start : cs.options.static = true → ∀ x ∈ cs.present, SystemLink.Frames.named (cs.data x.1) = true →
      x.2 = osec.addr.val+layout.eh.base.val ∧ ∃ n, (cs.view.segments.findSome? fun s =>
        if s.kind == 1 && s.vaddr ≤ x.2 && x.2 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-x.2) else none) = some n ∧
        cs.near x.2 n = some (place osec+layout.eh.base.val) ∧ layout.eh.size.val ≤ n)
    (described : SystemLink.Stages.described cs.program keep = .ok ds) (bounds : Bounds cs ds)
    (sections : ∀ i < cs.program.atoms.size, SystemLink.Frames.named cs.program.atoms[i]!.data = true →
      ∃ z ∈ zs, at_ z.1 = i ∧ Walk cs keep i (src i) z.2)
    (few : (FrameMany.all zs).length ≤ ds.length) (sep : SystemLink.Stages.separate ds = true) (apart : Beside cs ds layout osec ps) :
    ∃ l : Listing, l.length = ds.length ∧ l.Lists cs ds := by
  have placed_ := placed result.made region_ addr passed (by omega) small (by omega)
  obtain ⟨xs,ys,l,size,long,called,own,total,lies,rest⟩ := FrameAll.lists given stored fixed collect inputs result some_ plt sizes placed_ short low ran file region_
    described (live_keeps described bounds sections)
  obtain ⟨free,below,from_⟩ := rows result size long called lies few bounds sep
  have codes : ∀ d ∈ ds, (Listing.codeOf cs d).isSome := fun d md => by
    have fst : (ds.zip l).map Prod.fst = ds := by rw [← List.unzip_fst]; exact List.unzip_zip_left long.ge
    obtain ⟨⟨d',a⟩,mem,rfl⟩ := List.mem_map.mp (fst.symm ▸ md : d ∈ (ds.zip l).map Prod.fst)
    obtain ⟨n,y,m,g,hy,hg,fde,_,kept⟩ := lies _ mem
    have lt := (List.getElem?_eq_some_iff.mp hy).1
    have h := (called n y m g _ hy hg (List.getElem?_eq_getElem (by omega))).2
    rw [ite_eq_left fde] at h
    obtain ⟨k,symbol,_,_,stands⟩ := h
    rw [kept.code symbol stands]; rfl
  have both := beside apart.reversed bounds own free below codes from_
  rw [← SystemLink.Stages.spans_append] at both
  refine ⟨l,long,rest both.1 both.2 fun stat x m named => ?_⟩
  obtain ⟨eq,n,segment,near,le⟩ := start stat x m named
  refine ⟨[],_,n,rfl,eq,segment,near,total.le.trans le,?_,fun y my _ => ?_⟩
  · exact SystemLink.Stages.near_inside near
  · obtain ⟨_,_,_,_,_,_,_,pos,_⟩ := lies y my
    rw [eq,pos]
    exact Nat.le_add_right _ _

#print axioms plt_lists
end UnwindPltLists
