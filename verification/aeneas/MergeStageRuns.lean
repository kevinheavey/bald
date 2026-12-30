import MergeHanded
import MergeStageCut

/-! From the three functions that merge sections to stage 84. `merge_names` gives every merge input its output name, `dedup_named` puts the
fragments of each name into shards, and `finish_merge_dedup` lays the shards out. What they return gives `Merged`, without further
assumptions about shards, regions or rows. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_merge_types (OutputSectionId OutputSection FragMap)
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
open _root_.bald_layout_bin_merge_dedup (Bytes Deduped Bytewise NamesFit NoCollision SlotStarts slotsOf Cuts_ Cut Kept bytesIn place rows_rest fragment startOf Owned Book Distinct Rests)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans FragStage MergeInputId)
open LinkReference BaldStage LinkObjects
open LinkPlan hiding place

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ]

private theorem mapped_at {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β} (same : xs.map f = ys.map g) {i : Nat} {x : α}
    (at_ : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ f x = g y := by
  have := congrArg (·[i]?) same
  simp only [List.getElem?_map,at_,Option.map_some] at this
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨y,hy,eq.symm⟩

/-- `st` cuts the bytes of this section into its strings or constants. -/
def CutOf (names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames) (shape : Nat → Bool × Nat) (hash2 : Nat → Bool) (id : MergeInputId) (st : List FragStage) : Prop :=
  Cut (σ := τ) (bytesIn names.merge_data.deref (place id)).val (shape (place id)).1 (shape (place id)).2 (hash2 (place id)) st (bytesIn names.merge_data.deref (place id)).val.length

/-- The strings and constants of a link: the fragments of the sections that own a table. -/
def Used (names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames) (shape : Nat → Bool × Nat) (hash2 : Nat → Bool) (owners : List MergeInputId) (b : Bytes) : Prop :=
  ∃ id ∈ owners, ∃ st k f, CutOf (τ := τ) names shape hash2 id st ∧ st[k]? = some f ∧ b = fragment (bytesIn names.merge_data.deref (place id)) st k f

/-- What the reference's part has of merge input `j`. The input shares the table of its representative, which has the same bytes and alignment.
`shape` says for a representative whether it has strings, and the size of its units. -/
structure PartOf {n : Std.Usize} (scans : DedupScans n) (names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames) (shape : Nat → Bool × Nat)
    (j : Nat) (p : Part) : Prop where
  plain : Sharing.eligible p = true
  alike : ∃ r al, scans.representatives.val[j]? = some r ∧ names.sec_align.val[place r]? = some al ∧ al.val = max 1 p.alignment ∧
    p.block.sites.map Site.addend = (bytesIn names.merge_data.deref (place r)).val.map (fun b => (b.val : Int)) ∧ (bytesIn names.merge_data.deref (place r)).val.length = p.size ∧
    shape (place r) = (p.flags &&& 32 != 0,p.stride)
  /-- The reference only has loaded parts, so the name is loaded, too. -/
  loaded : ∀ ni mt, names.sec_ni.val[j]? = some ni → names.name_meta.val[ni.val]? = some mt → mt.flags.val.testBit 1 = true

/-- **`Merged` from what the three functions leave** (`Named`, `Deduped`, `Whole`), for both ways to compare strings. The other assumptions are about the scans of the sections,
the parts of the reference, and what the layout does with the finished sections afterwards. -/
theorem merged_of_results {s : Sections} {m : Match} {t : Target} {d : Demand} {ids : List Nat} {inputs : List InputSectionId} {places : List (Slice Placement)}
    {maps : List FragMap} {flags : InputSectionId → Nat} (selects : Selects d t) (scanned : Scanned t) (tidy : ¬Strays s m t)
    (h : MergeDelivery s inputs places maps) (accepted : AcceptedInputs inputs m t flags)
    {SHARDS n : Std.Usize} {storage : _root_.bald_layout_bin_merge_dedup.bald_input_storage.LinkStorage} {scans : DedupScans n}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} {dd : _root_.bald_layout_bin_merge_dedup.PreDedupN n}
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat}
    (same : SameHanded dd pd) (wide : n.val = SHARDS.val + 1)
    -- `named_sound`
    (made : Deduped (SHARDS := SHARDS) storage scans names dd starts) (slots : SlotStarts (dd.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val)
    (fit : NamesFit scans names g dd.frag_table_sections.val)
    -- The scans
    (shape : Nat → Bool × Nat) (hash2 : Nat → Bool) (both : ∀ i, scans.hashed2 = true → hash2 i = true) (cut : Cuts_ scans g dd.frag_table_sections.val SHARDS.val (CutOf (τ := τ) names shape hash2))
    -- No two strings of the link have the same hashes, if Bald compares those.
    (free : ¬ Bytewise SHARDS storage scans names dd starts → NoCollision (σ := τ) (Used (τ := τ) names shape hash2 dd.frag_table_sections.val))
    (now : ∀ x ∈ dd.deferred.val, x = false) (covered : dd.frag_tables.val.length ≤ dd.deferred.val.length)
    -- `finish_ends`
    {old new : List OutputSection} {osec : List OutputSectionId} {regions : Nat → Array Region SHARDS} {bases : Nat → Array Std.U64 SHARDS} {first size : Nat → Nat}
    (whole : Whole pd old new maps osec regions bases first size)
    (routes : ∀ (i : Nat) (r : MergeInputId), scans.representatives.val[i]? = some r → names.sec_ni.val[place r]? = names.sec_ni.val[i]?)
    (powers : ∀ a ∈ names.sec_align.val, ∃ k, a.val = 2^k)
    -- What comes after makes the sections only larger.
    (final : ∀ (i : Nat) (o : OutputSectionId) (t : OutputSection), osec[i]? = some o → new[o.val]? = some t → ∃ out, s.outputs[o.val]? = some out ∧ t.size.val ≤ out.size.val ∧
      out.align.val = t.align.val ∧ out.sh_type.val ≠ 8 ∧ (t.flags.val.testBit 1 = true → out.flags.val.testBit 1 = true) ∧ LinkObjects.isTls out.flags.val = false)
    (range : ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2)
    -- The parts of the reference. Each input has its own.
    (once : ∀ (j j' : Nat) (x x' : InputSectionId), inputs[j]? = some x → inputs[j']? = some x' → x.file.val < m.slots.length → x'.file.val < m.slots.length →
      m.section x.file.val x.section.val = m.section x'.file.val x'.section.val → j = j')
    (parts : ∀ (j : Nat) (x : InputSectionId), inputs[j]? = some x → x.file.val < m.slots.length → ∀ p ∈ t.job.parts, p.block.id = m.section x.file.val x.section.val →
      PartOf scans names shape j p ∧ ∀ (a : FragMap) out, maps[j]? = some a → s.outputs[a.1.val]? = some out → Shown t.job.parts p out.flags.val)
    (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat) (place_ : Nat → Nat × Nat) :
    ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place_ id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g ∧ Seated s m t g := by
  classical
  have nameCount : pd.names.val.length = names.names.val.length := by rw [same.names,made.names_]
  have shard {sh : Nat} {x} (hx : pd.shards.val[sh]? = some x) : ∃ y, dd.shards.val[sh]? = some y ∧ x.sizes.val = y.sizes.val ∧ x.aligns.val = y.aligns.val := by
    obtain ⟨y,hy,eq⟩ := mapped_at same.shards hx
    exact ⟨y,hy,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  obtain ⟨count,steady⟩ := made.steady
  -- No shard passes 4 GiB, since each lies in its section.
  have tops : ∀ x ∈ dd.shards.val, ∀ z ∈ x.sizes.val, z.val < 2^32 := by
    intro x mx z mz
    obtain ⟨sh,hx⟩ := List.mem_iff_getElem?.mp mx
    obtain ⟨v,hz⟩ := List.mem_iff_getElem?.mp mz
    have lv : v < osec.length := by rw [whole.count,nameCount,← (steady x mx).1]; exact (List.getElem?_eq_some_iff.mp hz).1
    have ls : sh < SHARDS.val := by rw [← count]; exact (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨of_,laid,small⟩ := whole.laid v lv
    obtain ⟨x',sz,al,h1,h2,_,h4⟩ := of_ sh ls
    obtain ⟨y,g1,g2,_⟩ := shard h1
    rw [hx] at g1
    cases g1
    rw [g2,hz] at h2
    cases h2
    obtain ⟨b,_,_,far⟩ := laid.each sh _ ls h4
    rcases Nat.eq_zero_or_pos z.val with zero | pos
    · omega
    · have := (far pos).2.2; dsimp only at this; omega
  obtain ⟨K,stands,kept,distinct,books,rest⟩ := rows_rest (σ := τ) wide made slots fit cut (fun id st c => ⟨_,_,_,c,both _⟩) tops
  have apart := distinct _ free
  let kept' (i sh : Nat) : List (Owned K) := if sh < SHARDS.val then kept sh i else []
  have named : Names s osec kept' regions bases first size := by
    refine names_of_whole whole (fun i lt rs of_ sh => ?_) (fun x mx a ma => ?_) (fun i o t io at__ => ?_) range
    · by_cases ls : sh < SHARDS.val
      · obtain ⟨x,sz,al,h1,h2,_,h4⟩ := of_ sh ls
        obtain ⟨y,g1,g2,_⟩ := shard h1
        obtain ⟨y',b1,_,_,book⟩ := books sh ls
        rw [g1] at b1
        cases b1
        simp only [kept',ls,ite_true,at_,h4,Option.map_some,Option.getD_some]
        exact book i sz (by rw [← g2]; exact h2)
      · have none_ : rs.val[sh]? = none := List.getElem?_eq_none (by rw [rs.property]; exact Nat.not_lt.mp ls)
        simp only [kept',ls,ite_false,at_,none_]
        trivial
    · obtain ⟨sh,hx⟩ := List.mem_iff_getElem?.mp mx
      obtain ⟨y,g1,_,g3⟩ := shard hx
      rw [g3] at ma
      rcases (steady y (List.mem_of_getElem? g1)).2.2 a ma with rfl | ma
      · exact ⟨0,rfl⟩
      · exact powers a ma
    · obtain ⟨out,h1,h2,h3,h4,_,h5⟩ := final i o t io at__
      exact ⟨out,h1,h2,h3,h4,h5⟩
  -- The table of input `j`, its owner's bytes and their fragments, and its rows with the bases of the name.
  let Of (j : Nat) (a : FragMap) (bytes : Slice Std.U8) (st : List FragStage) (second : Bool) : Prop := ∃ (r id : MergeInputId) (sec : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core.ScanSec n) (al : Std.U64)
    (ni : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNameId) (table : Slice _root_.bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag) (o : OutputSectionId)
    (old new' : Slice bald_layout_merge_types.MergeFrag), scans.representatives.val[j]? = some r ∧ place id = place r ∧ id ∈ dd.frag_table_sections.val ∧ bytes = bytesIn names.merge_data.deref (place id) ∧ second = hash2 (place id) ∧
      CutOf (τ := τ) names shape hash2 id st ∧ (∀ f ∈ st, g f < SHARDS.val) ∧ Kept scans names dd g stands kept table id sec st al ni ∧ osec[ni.val]? = some o ∧ a.1 = o ∧ a.2.1 = some new' ∧ Based (bases ni.val) old.val new'.val ∧
      old.val.map (fun r => (r.in_off,r.out_off,r.len,r.owned,r.shard)) = table.val.map (fun r => (r.in_off,r.out_off,r.len,r.owned,r.shard))
  have of_ (j : Nat) (a : FragMap) (ha : maps[j]? = some a) : ∃ bytes st second, Of j a bytes st second := by
    obtain ⟨n1,o,t,table,si,k,n2,new',h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := whole.rows j a ha
    obtain ⟨t',g1,g2⟩ := mapped_at same.own h4
    obtain ⟨table',g3,g4⟩ := mapped_at same.tables h5
    have lt : t.val < dd.deferred.val.length := by have := (List.getElem?_eq_some_iff.mp g3).1; omega
    obtain ⟨id,sec,st,al,ni,g5,cut_,small_,kept_⟩ := rest t.val table' g3 (by rw [List.getElem?_eq_getElem lt,now _ (List.getElem_mem lt)])
    obtain ⟨r,hr⟩ : ∃ r, scans.representatives.val[j]? = some r := ⟨_,List.getElem?_eq_getElem (by rw [← made.numbered.size]; exact (List.getElem?_eq_some_iff.mp g1).1)⟩
    obtain ⟨owner,g6,g7⟩ := made.numbered.each j r t' hr g1
    rw [← g2,g5] at g6
    cases g6
    -- The names of the input and of its owner are the same.
    obtain ⟨n1',e1,e2⟩ := mapped_at same.sec_ni h1
    have name_ := routes j r hr
    rw [← g7,kept_.name_,← made.sec_ni,e1] at name_
    cases name_
    -- `n2` is the name of the section with number `k`, which is the owner.
    obtain ⟨si',e3,e4⟩ := mapped_at same.sections h6
    rw [g5] at e3
    cases e3
    have k_ : k.val = place id := by
      obtain ⟨k',run,is⟩ : ∃ k', bald_layout_bin_merge_core.MergeInputId.index si = ok k' ∧ k'.val = place id := by
        have here := _root_.bald_layout_bin_merge_dedup.index_place si
        have eq : place si = place id := by unfold place; rw [e4]
        rw [← eq]; exact here
      rw [run] at h7
      cases Result.ok_injective h7
      exact is
    rw [k_] at h8
    obtain ⟨n2',e5,e6⟩ := mapped_at same.sec_ni h8
    rw [made.sec_ni,kept_.name_] at e5
    cases e5
    refine ⟨_,st,_,r,id,sec,al,ni,table',o,table,new',hr,g7,List.mem_of_getElem? g5,rfl,rfl,cut_,small_,kept_,by rw [← e2]; exact h2,h3,h9,?_,g4⟩
    rw [← e6]
    exact h10
  let Has (id j : Nat) (a : FragMap) : Prop := ∃ x : InputSectionId, inputs[j]? = some x ∧ maps[j]? = some a ∧ x.file.val < m.slots.length ∧ id = m.section x.file.val x.section.val
  have pick (id : Nat) : ∃ (bytes : Slice Std.U8) (st : List FragStage) (second : Bool), ∀ j a, Has id j a → Of j a bytes st second := by
    by_cases some_ : ∃ j a, Has id j a
    · obtain ⟨j,a,x,hx,ha,lt,eq⟩ := some_
      obtain ⟨bytes,st,second,of_⟩ := of_ j a ha
      refine ⟨bytes,st,second,fun j' a' ⟨x',hx',ha',lt',eq'⟩ => ?_⟩
      obtain rfl := once j j' x x' hx hx' lt lt' (eq.symm.trans eq')
      rw [ha] at ha'
      cases ha'
      exact of_
    · exact ⟨Slice.new _,[],false,fun j a no => absurd ⟨j,a,no⟩ some_⟩
  choose data scan seconds picked using pick
  refine merged_of_delivery (τ := τ) selects scanned tidy h accepted apart named data scan seconds (fun j x a hx ha lt p mp id => ?_) b mixes joined place_
  obtain ⟨r,owner,sec,al,ni,table,o,old_,new',hr,eq,mo,bytes,second,cut_,small_,kept_,ho,ao,an,based,like⟩ := picked _ j a ⟨x,hx,ha,lt,id⟩
  obtain ⟨⟨plain,⟨r',al',hr',hal,al_,sites,sized,shaped⟩,loaded⟩,shown⟩ := parts j x hx lt p mp id
  rw [hr] at hr'
  cases hr'
  rw [← eq] at hal sites sized shaped
  rw [kept_.align_] at hal
  cases hal
  have cut' := cut_
  unfold CutOf at cut_
  rw [shaped,← bytes,← second] at cut_
  rw [← bytes] at sites sized
  have entries : (deliveredMap a).entries = new'.val.map fun r => ⟨r.in_off,r.out_off,r.len,r.owned,r.shard⟩ := by simp [deliveredMap,an]
  -- Row `k` as `dedup_named` made it, and as it is now.
  have row (k : Nat) (f : FragStage) (hf : (scan p.block.id)[k]? = some f) : ∃ (row : _root_.bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag) (now : bald_layout_merge_types.MergeFrag) (out : Nat) (base : Std.U64),
      new'.val[k]? = some now ∧ _root_.bald_layout_bin_merge_dedup.RowAt (scan p.block.id) g k f row 0 out ∧ now.in_off = row.in_off ∧ now.len = row.len ∧ (bases ni.val).val[g f]? = some base ∧
      now.out_off.val = out + base.val ∧ Rests stands (kept (g f) ni.val) al.val (fragment (data p.block.id) (scan p.block.id) k f) out := by
    obtain ⟨row,out,h1,h2,h3⟩ := kept_.rows k f hf
    obtain ⟨row',h4,h5⟩ := mapped_at like.symm h1
    simp only [Prod.mk.injEq] at h5
    obtain ⟨now,base,h6,h7,h8,h9,h10⟩ := based.2 k row' h4
    rw [← h5.2.2.2.2,h2.shard] at h7
    refine ⟨row,now,out,base,h6,h2,by rw [h8,h5.1],by rw [h9,h5.2.2.1],h7,?_,by rw [bytes]; exact h3⟩
    have := h2.place
    rw [h10,← h5.2.1]
    omega
  refine ⟨⟨plain,sites,sized,cut_,?_,fun k f hf => ?_⟩,ni.val,o,?_⟩
  · rw [entries,List.length_map,based.1]
    have := congrArg List.length like
    simp only [List.length_map] at this
    rw [this,kept_.size]
  · obtain ⟨row,now,out,base,h1,h2,h3,h4,_⟩ := row k f hf
    refine ⟨⟨now.in_off,now.out_off,now.len,now.owned,now.shard⟩,by rw [entries,List.getElem?_map,h1]; rfl,?_,?_⟩
    · show now.in_off.val = _
      rw [h3]; exact h2.start
    · show now.len.val = _
      rw [h4,h2.length]
  · have lt : ni.val < osec.length := (List.getElem?_eq_some_iff.mp ho).1
    obtain ⟨o',sec',mt,most,e1,e2,_,e4,e5,e6,e7,_⟩ := whole.found ni.val _ (List.getElem?_eq_getElem (by rw [← whole.count]; exact lt))
    rw [ho] at e1
    cases e1
    obtain ⟨out,f1,_,f3,_,f5,_⟩ := final _ o sec' ho e2
    obtain ⟨mt',n1,n2⟩ := mapped_at same.meta_ e4
    rw [made.meta_] at n1
    simp only [Prod.mk.injEq] at n2
    have on := f5 (e7 (by rw [n2.1]; exact loaded ni mt' (by rw [← routes j r hr,← eq]; exact kept_.name_) n1))
    obtain ⟨_,_,al2,ni2,most2,_,_,_,_,m1,_,m2,_,m3,m4⟩ := fit.each owner mo
    rw [kept_.align_] at m1
    cases m1
    rw [kept_.name_] at m2
    cases m2
    rw [same.name_align,made.aligns,m3] at e5
    cases e5
    refine ⟨out,ho,by rw [← ao]; rfl,f1,on,shown a out ha (by rw [ao]; exact f1),?_,?_,fun k f row_ hf here => ?_⟩
    · obtain ⟨k,pow⟩ := powers al (List.mem_of_getElem? kept_.align_)
      exact ⟨k,by rw [← al_,pow]⟩
    · rw [← al_,f3]; omega
    · obtain ⟨row,now,place_,base,h1,h2,h3,h4,h5,h6,key,me,has,len,at__,even⟩ := row k f hf
      rw [entries,List.getElem?_map,h1] at here
      cases here
      have mf := List.mem_of_getElem? hf
      have small := small_ f mf
      obtain ⟨x,most',q1,q2,q3⟩ := kept_.aligned f mf
      obtain ⟨x',sz,al2,r1,r2,r3,r4⟩ := (whole.laid ni.val lt).1 (g f) small
      obtain ⟨y,s1,_,s3⟩ := shard r1
      rw [q1] at s1
      cases s1
      rw [s3,q2] at r3
      cases r3
      rw [al_] at q3 even
      refine ⟨g f,_,base,place_,r4,q3,⟨key,by simp only [kept',small,ite_true]; exact me,⟨has,?_⟩,len,at__,even⟩,h5,h6⟩
      exact ⟨owner,mo,_,k,f,cut',hf,by rw [← bytes]⟩

#print axioms merged_of_results
end bald_layout_bin_merge_finish
