import UnwindKeep127

/-! Turn the location and origin of each retained FDE into coverage by actual rows.
No ordering of the collector relative to the claim is needed. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case Section)
open SystemLink.Frames (Piece)
open SystemLink.Stages (Described Listing spans spanOf)
open FrameGather (Item isFde)
open FrameSections (bytes place)
open FrameKept (Id)
open bald_eh_frame (CieKey)
namespace UnwindKeep127

private theorem count : ∀ {xs : List Piece} {out : List (Item CieKey × Nat)},
    List.Forall₂ (fun x e => x.row.isSome = isFde e.1.record) xs out →
    (xs.filterMap Piece.row).length = (FrameGather.fdes out).length
  | _, _, .nil => rfl
  | _, _, .cons (a := x) (b := e) same rest => by
    have ih := count rest
    unfold FrameGather.fdes at ih ⊢
    rw [List.map_cons,List.filter_cons,← same,List.filterMap_cons]
    cases x.row <;> simp [ih]

variable {cs : Case} {keep : Section → Bool} {ds : List Described}
variable {at_ : Id → Nat} {zs : Sections}
variable {κ : Type} [_root_.bald_eh_frame_collect.Foreign κ]
variable {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)}
variable {out : List (Item CieKey × Nat)}

theorem rows {xs : List Piece} {l : Listing} {base : Nat}
    (result : FrameAll.Result zs eh out) (size : xs.length = out.length) (long : l.length = ds.length)
    (called : ∀ (n : Nat) y m g x, out[n]? = some (y,m) → eh.frags.val[n]? = some g → xs[n]? = some x →
      FrameRights.Called cs base (FrameComes.origin cs at_ y) (isFde y.record) g x)
    (lies : ∀ x ∈ ds.zip l, ∃ (n : Nat) (y : Item CieKey) (m : Nat) (g : FrameDrawn.Got), out[n]? = some (y,m) ∧
      eh.frags.val[n]? = some g ∧ isFde y.record = true ∧ x.2 = base+g.out_off.val ∧ FrameRights.Kept cs x.1 (FrameComes.origin cs at_ y))
    (few : (FrameMany.all zs).length ≤ ds.length) (bounds : Bounds cs ds) (sep : SystemLink.Stages.separate ds = true) :
    SystemLink.Stages.Disjoint (spans xs) ∧ (∀ s ∈ spans xs, s.code < 2^63) ∧ ∀ s ∈ spans xs, ∃ d ∈ ds, region cs d = (s.code,s.size) := by
  have agrees : List.Forall₂ (fun (x : Piece) (e : Item CieKey × Nat) => x.row.isSome = isFde e.1.record) xs out := by
    refine List.forall₂_iff_get.mpr ⟨size,fun n a b => ?_⟩
    have len := result.made.frags.length_eq
    have h := (called n out[n].1 out[n].2 _ _ (List.getElem?_eq_getElem b)
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem a)).2
    simp only [List.get_eq_getElem]
    cases e : isFde out[n].1.record <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at h
    · rw [h]; rfl
    · obtain ⟨_,_,r,_,_⟩ := h
      rw [r]; rfl
  have each (d) (md : d ∈ ds) : 0 < d.size ∧ ∃ s ∈ spans xs, Listing.codeOf cs d = some s.code ∧ d.size = s.size := by
    have fst : (ds.zip l).map Prod.fst = ds := by rw [← List.unzip_fst]; exact List.unzip_zip_left long.ge
    obtain ⟨⟨d',a⟩,mem,rfl⟩ := List.mem_map.mp (fst.symm ▸ md : d ∈ (ds.zip l).map Prod.fst)
    obtain ⟨n,y,m,g,hy,hg,fde,_,kept⟩ := lies _ mem
    have lt := (List.getElem?_eq_some_iff.mp hy).1
    have ix : n < xs.length := by omega
    have h := (called n y m g _ hy hg (List.getElem?_eq_getElem ix)).2
    rw [ite_eq_left fde] at h
    obtain ⟨k,symbol,row,extent,stands⟩ := h
    have code := kept.code symbol stands
    rw [kept.input,kept.record] at extent
    have same := Except.ok.inj (kept.size.symm.trans extent)
    refine ⟨kept.some_,⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨_,List.getElem_mem ix,row⟩,rfl⟩,?_⟩,code,same⟩⟩
    change (k != 0) = true
    have := kept.some_
    simp only [bne_iff_ne]; omega
  refine separated sep bounds (fun d m => (each d m).1) (fun d m => (each d m).2) ?_
  unfold spans
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_map,count agrees,← result.has.length_eq]
  exact few

variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {τ : Type} [bald_output_eh_record.Foreign τ] [bald_output_eh_record.Calls τ]
variable {ρ : Type} [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ]

/-- Links with no generated PLT records. For static registration the unwind input
starts at the beginning of the writer's region. -/
theorem plain_lists {par : bald_par.Par} {cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := ρ)}
    {preserve : Bool} {old image : FrameSections.Image} {files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := ρ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)}
    {c : bald_output_eh_record.FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)}
    (given : FrameBody.Given par cache old files layout osec hdr c) (stored : FrameFields.Stored τ) (fixed : FrameWriter.Static c)
    (collect : FrameWriteRun.collects c = true) (inputs : FrameAll.Inputs cs c src at_ zs) (result : FrameAll.Result zs eh out)
    (some_ : out ≠ []) (none_ : FramePlans.Chain layout.eh.generated [])
    (sizes : layout.eh.size.val = eh.size.val ∧ layout.eh.fde_count.val = eh.fde_count.val)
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
    (few : (FrameMany.all zs).length ≤ ds.length) (sep : SystemLink.Stages.separate ds = true) :
    ∃ l : Listing, l.length = ds.length ∧ l.Lists cs ds := by
  have placed_ := placed result.made region_ addr passed sizes.1.ge small (by omega)
  obtain ⟨xs,ys,l,size,long,called,own,total,lies,rest⟩ := FrameAll.lists given stored fixed collect inputs result some_ (ps := [])
    ⟨fun h => absurd rfl h,none_,trivial,by simp,by simp⟩ sizes placed_ short low ran file region_ described (live_keeps described bounds sections)
  have empty : spans ys = [] := by generalize spans ys = ss at own; cases own; rfl
  obtain ⟨apart,below,_⟩ := rows result size long called lies few bounds sep
  refine ⟨l,long,rest (by rwa [SystemLink.Stages.spans_append,empty,List.append_nil])
    (by rwa [SystemLink.Stages.spans_append,empty,List.append_nil]) fun stat x m named => ?_⟩
  obtain ⟨eq,n,segment,near,le⟩ := start stat x m named
  refine ⟨[],_,n,rfl,eq,segment,near,total.le.trans le,?_,fun y my _ => ?_⟩
  · exact SystemLink.Stages.near_inside near
  · obtain ⟨_,_,_,_,_,_,_,pos,_⟩ := lies y my
    rw [eq,pos]
    exact Nat.le_add_right _ _

#print axioms plain_lists
end UnwindKeep127
