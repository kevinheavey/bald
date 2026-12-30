import MergeStageRuns
import MergeNamesFit

/-! `Merged` for the calls of `merge_names`, `dedup_named` and `finish_merge_dedup`, one after another. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_merge_types (OutputSectionId OutputSection FragMap)
open bald_layout_script_types (OutSecs)
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
open _root_.bald_layout_bin_merge_names (NameInputs Header Named SameNames Reads Room keyOfH traitOfH placeOf Key)
open _root_.bald_layout_bin_merge_dedup (Bytes NoCollision GoodScan Cuts_ Cut bytesIn place fragment)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans FragStage MergeInputId)
open LinkReference BaldStage LinkObjects
open LinkPlan hiding place

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ]
  {ν : Type} [_root_.bald_layout_bin_merge_names.Foreign ν] [_root_.bald_layout_bin_merge_names.ForeignCalls ν] {υ : Type} [Foreign υ] [Calls υ]

/-- What the scans made of the merge inputs with these headers. `shape` says of an input whether it has strings, and the size of its units. -/
structure Scanned_ {n : Std.Usize} (inp : NameInputs (σ := ν)) (hs : List Header) (scans : DedupScans n) (g : FragStage → Nat) (shards : Nat) (shape : Nat → Bool × Nat) (hash2 : Nat → Bool) : Prop where
  count : scans.representatives.val.length = hs.length
  reps : inp.representatives.val.map placeOf = scans.representatives.val.map place
  /-- An input comes after its representative, which represents itself. -/
  back : ∀ (i : Nat) (r : MergeInputId), scans.representatives.val[i]? = some r → place r ≤ i
  fixed : ∀ (i : Nat) (r r' : MergeInputId), scans.representatives.val[i]? = some r → scans.representatives.val[place r]? = some r' → place r' = place r
  /-- `read_header_ends`. The claim is not about GNU MBIND sections. -/
  headers : ∀ h ∈ hs, (∃ k, h.align.val = 2^k) ∧ h.data.val.length ≤ h.size.val ∧ h.data.val ≠ [] ∧ h.meta.mbind = 0#u32
  cut : ∀ (o : MergeInputId) (h : Header), scans.representatives.val[place o]? = some o → hs[place o]? = some h → ∃ sec st f, scans.sections.val[place o]? = some sec ∧ GoodScan sec st g ∧
    (∀ f ∈ st, g f < shards) ∧ Cut (σ := τ) h.data.val (shape (place o)).1 (shape (place o)).2 (hash2 (place o)) st h.data.val.length ∧ inp.fragments.val[place o]? = some f ∧ f.val = sec.frags.val.length
  /-- Sections share a table only under one name. -/
  alike : ∀ (i : Nat) (r : MergeInputId) (h h' : Header), scans.representatives.val[i]? = some r → hs[i]? = some h → hs[place r]? = some h' → keyOfH h' = keyOfH h
  /-- `hash2` says which scans have second hashes. -/
  hashed : ∀ i, scans.hashed2 = true → hash2 i = true

/-- The reference's part is merge input `j`. -/
structure PartAt {n : Std.Usize} (scans : DedupScans n) (hs : List Header) (shape : Nat → Bool × Nat) (j : Nat) (p : Part) : Prop where
  plain : Sharing.eligible p = true
  same : ∃ r h h', scans.representatives.val[j]? = some r ∧ hs[j]? = some h ∧ hs[place r]? = some h' ∧ h.meta.flags.val.testBit 1 = true ∧ h'.align.val = max 1 p.alignment ∧
    p.block.sites.map Site.addend = h'.data.val.map (fun b => (b.val : Int)) ∧ h'.data.val.length = p.size ∧ shape (place r) = (p.flags &&& 32 != 0,p.stride)

private theorem mapped_at {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β} (same : xs.map f = ys.map g) {i : Nat} {x : α}
    (at_ : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ f x = g y := by
  have := congrArg (·[i]?) same
  simp only [List.getElem?_map,at_,Option.map_some] at this
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨y,hy,eq.symm⟩

/-- **The three functions of a link with merged sections give `Merged`.** Each translation has its own copy of what one function hands to the next (`SameNames`, `SameHanded`). -/
theorem merged_of_calls {s : Sections} {m : Match} {t : Target} {d : Demand} {ids : List Nat} {flags : InputSectionId → Nat} (selects : Selects d t) (scanned : Scanned t) (tidy : ¬Strays s m t)
    -- `merge_names`
    {par1 par2 par3 : bald_par.Par} {inp : NameInputs (σ := ν)} {n1 : _root_.bald_layout_bin_merge_names.MergeNames}
    (run1 : _root_.bald_layout_bin_merge_names.merge_names par1 inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments = ok (.Ok n1))
    (few : inp.merge_inputs.val.length + 1 < 2^32) (room : Room inp 0 inp.merge_inputs.val.length)
    -- `dedup_named`
    {SHARDS n : Std.Usize} (wide : n.val = SHARDS.val + 1) {storage : _root_.bald_layout_bin_merge_dedup.bald_input_storage.LinkStorage} {scans : DedupScans n}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} (same1 : SameNames n1 names) {dd : _root_.bald_layout_bin_merge_dedup.PreDedupN n}
    (run2 : _root_.bald_layout_bin_merge_dedup.dedup_named SHARDS par2 storage scans names = ok (.Ok dd))
    {g : FragStage → Nat} {shape : Nat → Bool × Nat} {hash2 : Nat → Bool} (scans_ : ∀ hs, hs.length = inp.merge_inputs.val.length → Reads inp 0 hs → Scanned_ (τ := τ) inp hs scans g SHARDS.val shape hash2)
    (free : ∀ starts, ¬ _root_.bald_layout_bin_merge_dedup.Bytewise SHARDS storage scans names dd starts → NoCollision (σ := τ) (Used (τ := τ) names shape hash2 dd.frag_table_sections.val))
    -- `finish_merge_dedup`
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} (same2 : SameHanded dd pd) {T : OutSecs → Prop} (context : MergeDedupContext (σ := υ)) {out out' : OutSecs}
    {placements : Slice (Slice Placement)} {most : Nat} (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := υ))) (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := υ)))
    (still : ∀ osec sections, Ends (take_small_data context.files context.naming osec sections) fun r => r = (none,sections))
    (now : ∀ x ∈ dd.deferred.val, x = false) (covered : dd.frag_tables.val.length ≤ dd.deferred.val.length)
    (table : T out) (space : out.secs.val.length + inp.merge_inputs.val.length + 1 < 2^32) (fine : Aligned out.secs.val) (small : ∀ x ∈ out.secs.val, x.size.val ≤ most) (bound : most < 2^62)
    (inputs_ : context.merge_inputs.val.length = inp.merge_inputs.val.length) (ready : Routes SHARDS pd context.merge_inputs.val.length → Ready SHARDS par3 pd context placements)
    {merge many plan x y} (run3 : finish_merge_dedup SHARDS par3 pd context out placements = ok (.Ok (merge,many,plan),x,y,out'))
    -- The finished layout
    (collected : Collected s context.merge_inputs.val placements.val) (copied : s.merges = merge.maps.val.map deliveredMap) (accepted : AcceptedInputs context.merge_inputs.val m t flags)
    (laid : ∀ (osec : List OutputSectionId) (regions : Nat → Array Region SHARDS) (bases : Nat → Array Std.U64 SHARDS) (first size : Nat → Nat), Whole pd out.secs.val out'.secs.val merge.maps.val osec regions bases first size →
      (∀ (i : Nat) (o : OutputSectionId) (t : OutputSection), osec[i]? = some o → out'.secs.val[o.val]? = some t → ∃ q, s.outputs[o.val]? = some q ∧ t.size.val ≤ q.size.val ∧
        q.align.val = t.align.val ∧ q.sh_type.val ≠ 8 ∧ (t.flags.val.testBit 1 = true → q.flags.val.testBit 1 = true) ∧ LinkObjects.isTls q.flags.val = false) ∧
      ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2)
    -- The parts of the reference. Each input has its own.
    (once : ∀ (j j' : Nat) (x x' : InputSectionId), context.merge_inputs.val[j]? = some x → context.merge_inputs.val[j']? = some x' → x.file.val < m.slots.length → x'.file.val < m.slots.length →
      m.section x.file.val x.section.val = m.section x'.file.val x'.section.val → j = j')
    (parts : ∀ hs, hs.length = inp.merge_inputs.val.length → Reads inp 0 hs → ∀ (j : Nat) (x : InputSectionId), context.merge_inputs.val[j]? = some x → x.file.val < m.slots.length →
      ∀ p ∈ t.job.parts, p.block.id = m.section x.file.val x.section.val → PartAt scans hs shape j p ∧
        ∀ (a : FragMap) q, merge.maps.val[j]? = some a → s.outputs[a.1.val]? = some q → Shown t.job.parts p q.flags.val)
    (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat) (place_ : Nat → Nat × Nat) :
    ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place_ id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g ∧ Seated s m t g := by
  obtain ⟨hs,rows,named⟩ := _root_.bald_layout_bin_merge_names.names_read par1 inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments (by omega) room _ run1 _ rfl
  have long : hs.length = inp.merge_inputs.val.length := named.size
  have sc := scans_ hs long named.reads
  -- Names have what their sections have.
  have every := named.every (fun k a => k.1 = 0#u32 ∧ ∃ e, max 1 a = 2^e) fun h mh => by
    obtain ⟨⟨e,pow⟩,_,_,flat⟩ := sc.headers h mh
    have := Nat.two_pow_pos e
    exact ⟨⟨flat,0,rfl⟩,flat,e,by rw [pow]; exact Nat.max_eq_right (by omega)⟩
  have flat : ∀ q ∈ n1.name_meta.val, q.mbind = 0#u32 := fun q mq => by
    have : q.mbind ∈ rows.map (·.1.1) := by rw [← named.meta_]; exact List.mem_map_of_mem mq
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp this
    rw [← eq]; exact (every r mr).1.1
  obtain ⟨metadata,aligns,differ⟩ := named.differ flat
  have metadata_ : names.names.val.length = names.name_meta.val.length := by rw [same1.names,metadata]; simpa using (congrArg List.length same1.meta_).symm
  have flat_ : ∀ q ∈ names.name_meta.val, q.mbind = 0#u32 := fun q mq => by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mq
    obtain ⟨q',h1,h2⟩ := mapped_at same1.meta_ hi
    simp only [Prod.mk.injEq] at h2
    rw [h2.2.2]; exact flat q' (List.mem_of_getElem? h1)
  have pow : ∀ a ∈ names.name_align.val, ∃ k, max 1 a.val = 2^k := fun a ma => by
    rw [same1.name_align] at ma
    have : a.val ∈ rows.map (·.2.1.align) := by rw [← named.name_align]; exact List.mem_map_of_mem ma
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp this
    obtain ⟨e,h⟩ := (every r mr).2.2
    exact ⟨e,by rw [← eq]; exact h⟩
  -- What the inputs have in the tables of names.
  have header (j : Nat) (h : Header) (at_ : hs[j]? = some h) : bytesIn names.merge_data.deref j = h.data ∧ names.sec_align.val[j]? = some h.align := by
    refine ⟨?_,by rw [same1.sec_align,named.sec_align,List.getElem?_map,at_]; rfl⟩
    unfold bytesIn
    rw [_root_.bald_layout_bin_merge_dedup.read_vec,same1.merge_data,named.merge_data,List.getElem?_map,at_]
    rfl
  have headers (o : MergeInputId) (mine : scans.representatives.val[place o]? = some o) : ∃ h, hs[place o]? = some h :=
    ⟨_,List.getElem?_eq_getElem (by rw [← sc.count]; exact (List.getElem?_eq_some_iff.mp mine).1)⟩
  have fit : ∀ tables owners, _root_.bald_layout_bin_merge_dedup.Numbered scans.representatives.val scans.representatives.val.length tables owners → _root_.bald_layout_bin_merge_dedup.NamesFit scans names g owners :=
    fun tables owners numbered => _root_.bald_layout_bin_merge_names.fit_of_named named same1 room numbered sc.count sc.reps (fun h mh => ⟨(sc.headers h mh).1,(sc.headers h mh).2.1⟩) fun o mo h at_ => by
      obtain ⟨sec,st,f,h1,h2,_,h4,h5,h6⟩ := sc.cut o h (numbered.below o mo).2 at_
      refine ⟨sec,st,f,h1,h2,fun f mf => ?_,Nat.le_of_eq h4.total,h5,h6⟩
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mf
      exact (h4.pieces k f hk).1.some_
  obtain ⟨starts,slots,made⟩ := _root_.bald_layout_bin_merge_dedup.named_sound par2 storage scans names g wide (by rw [sc.count,long]; exact few) sc.fixed sc.back fit _ run2 _ rfl
  have mine (o : MergeInputId) (mo : o ∈ dd.frag_table_sections.val) := made.numbered.below o mo
  have cut : Cuts_ scans g dd.frag_table_sections.val SHARDS.val (CutOf (τ := τ) names shape hash2) := fun o mo => by
    obtain ⟨h,at_⟩ := headers o (mine o mo).2
    obtain ⟨sec,st,f,h1,h2,h3,h4,_⟩ := sc.cut o h (mine o mo).2 at_
    exact ⟨sec,st,h1,h2,h3,by unfold CutOf; rw [(header _ h at_).1]; exact h4⟩
  have whole_ (id : MergeInputId) (st : List FragStage) (c : CutOf (τ := τ) names shape hash2 id st) : _root_.bald_layout_bin_merge_dedup.Fragments_ (σ := τ) scans names id st := ⟨_,_,_,c,sc.hashed _⟩
  have bytes : ∀ id ∈ dd.frag_table_sections.val, (bytesIn names.merge_data.deref (place id)).val ≠ [] := fun o mo => by
    obtain ⟨h,at_⟩ := headers o (mine o mo).2
    rw [(header _ h at_).1]
    exact (sc.headers h (List.mem_of_getElem? at_)).2.2.1
  have powers : ∀ a ∈ names.sec_align.val, ∃ k, a.val = 2^k := fun a ma => by
    rw [same1.sec_align,named.sec_align] at ma
    obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ma
    exact (sc.headers h mh).1
  -- Inputs of one key have one name.
  have share (i : Nat) (r : MergeInputId) (hr : scans.representatives.val[i]? = some r) : names.sec_ni.val[place r]? = names.sec_ni.val[i]? := by
    have li : i < hs.length := by rw [← sc.count]; exact (List.getElem?_eq_some_iff.mp hr).1
    have lr : place r < hs.length := Nat.lt_of_le_of_lt (sc.back i r hr) li
    obtain ⟨a,x,_,h1,h2,_⟩ := named.each i _ (List.getElem?_eq_getElem li)
    obtain ⟨b,y,_,g1,g2,_⟩ := named.each (place r) _ (List.getElem?_eq_getElem lr)
    have key := sc.alike i r _ _ hr (List.getElem?_eq_getElem li) (List.getElem?_eq_getElem lr)
    rw [same1.sec_ni,h1,g1]
    have la := (List.getElem?_eq_some_iff.mp h2).1
    have lb := (List.getElem?_eq_some_iff.mp g2).1
    have eq : (a : Std.U32).val = (b : Std.U32).val := by
      refine (List.Nodup.getElem?_inj (xs := rows.map (·.1)) (by rw [List.length_map]; exact la) named.apart).mp ?_
      rw [List.getElem?_map,List.getElem?_map,h2,g2]
      simp only [Option.map_some,key]
    exact congrArg some (UScalar.eq_of_val_eq eq).symm
  have each : names.sec_ni.val.length = scans.representatives.val.length := by
    rw [same1.sec_ni,named.numbered,sc.count]
  have known : ∀ q ∈ names.sec_ni.val, q.val < names.names.val.length := fun q mq => by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mq
    have li : i < hs.length := by rw [← sc.count,← each]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨a,x,_,h1,h2,_⟩ := named.each i _ (List.getElem?_eq_getElem li)
    rw [same1.sec_ni,h1] at hi
    cases hi
    rw [same1.names,named.names,List.length_map]
    exact (List.getElem?_eq_some_iff.mp h2).1
  have handed := handed_of_deduped (T := T) (out := out) (most := most) same2 wide made slots (fit _ _ made.numbered) cut whole_ bytes metadata_ (by rw [same1.names,same1.name_align]; exact aligns)
    (by rw [same1.names]; exact differ) flat_ pow now covered table (by have := named.few; rw [same1.names,named.names,List.length_map]; omega) fine small bound powers
  have routes := routes_of_deduped same2 wide made slots (fit _ _ made.numbered) cut whole_ bytes now covered each known share
  have ready := ready (by rw [inputs_,← long,← sc.count]; exact routes)
  have ends := finish_delivers par3 pd context out placements plain default_ still handed ready
  obtain ⟨res,ran,post⟩ := ends
  rw [run3] at ran
  obtain rfl := Result.ok_injective ran
  obtain ⟨delivery,osec,regions,bases,first,size,whole⟩ := post merge many plan rfl s collected copied
  obtain ⟨final,range⟩ := laid _ _ _ _ _ whole
  refine merged_of_results selects scanned tidy delivery accepted same2 wide made slots (fit _ _ made.numbered) shape hash2 sc.hashed cut (free starts) now covered whole share powers final range once
    (fun j x hx lt p mp id => ?_) b mixes joined place_
  obtain ⟨⟨plain,r,h,h',e1,e2,e3,e4,e5,e6,e7,e8⟩,shown⟩ := parts hs long named.reads j x hx lt p mp id
  obtain ⟨data_,align_⟩ := header _ h' e3
  refine ⟨⟨plain,⟨r,_,e1,align_,e5,by rw [data_]; exact e6,by rw [data_]; exact e7,e8⟩,fun ni mt n1_ n2_ => ?_⟩,shown⟩
  -- The name has the flags of the input.
  obtain ⟨a,x,_,h1,h2,h3⟩ := named.each j h e2
  rw [same1.sec_ni,h1] at n1_
  cases n1_
  obtain ⟨mt',g1,g2⟩ := mapped_at same1.meta_ n2_
  simp only [Prod.mk.injEq] at g2
  have : (n1.name_meta.val.map (·.flags.val))[(ni : Std.U32).val]? = some x.flags := by rw [named.flags,List.getElem?_map,h2]; rfl
  rw [List.getElem?_map,g1] at this
  have this : mt'.flags.val = x.flags := Option.some.inj this
  rw [g2.1,this]
  exact h3.2 1 e4

#print axioms merged_of_calls
end bald_layout_bin_merge_finish
