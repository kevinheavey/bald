import FinishWhole
import MergeHandedRows
import MergeGroupedNames
import MergeNamesJoin

/-! What `merge_names` and `dedup_named` return is what `finish_merge_dedup` needs (`Handed`). -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop

namespace bald_layout_bin_merge_names
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- Without GNU MBIND sections, no two names are the same. -/
theorem Named.differ {inp : NameInputs} {hs : List Header} {rows : List Row} {n : MergeNames} (h : Named inp hs rows n) (flat : ∀ m ∈ n.name_meta.val, m.mbind = 0#u32) :
    n.names.val.length = n.name_meta.val.length ∧ n.names.val.length = n.name_align.val.length ∧ n.names.val.Nodup := by
  have a := congrArg List.length h.names
  have b := congrArg List.length h.meta_
  have c := congrArg List.length h.name_align
  simp only [List.length_map] at a b c
  refine ⟨by omega,by omega,?_⟩
  rw [h.names]
  have zero : ∀ r ∈ rows, r.1.1 = 0#u32 := fun r mr => by
    have : r.1.1 ∈ n.name_meta.val.map (·.mbind) := by rw [h.meta_]; exact List.mem_map.mpr ⟨r,mr,rfl⟩
    obtain ⟨m,mm,eq⟩ := List.mem_map.mp this
    rw [← eq]; exact flat m mm
  have keys := h.apart
  refine List.Nodup.of_map (f := fun x => (0#u32,x)) ?_
  rw [List.map_map]
  convert keys using 1
  exact List.map_congr_left fun r mr => Prod.ext (zero r mr).symm rfl

#print axioms Named.differ
end bald_layout_bin_merge_names

namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_merge_types (OutputSectionId OutputSection MergeFrag)
open bald_layout_script_types (OutSecs)
open _root_.bald_layout_bin_merge_dedup (Deduped NamesFit SlotStarts slotsOf GoodScan Cut bytesIn place rows_inside)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans FragStage)

/-- Both translations have a `PreDedupN`. These two are the same, as far as `finish_merge_dedup` reads them. -/
structure SameHanded {n : Std.Usize} (d : _root_.bald_layout_bin_merge_dedup.PreDedupN n) (pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n) : Prop where
  names : pd.names.val = d.names.val
  meta_ : pd.name_meta.val.map (fun m => (m.flags,m.kind,m.mbind)) = d.name_meta.val.map (fun m => (m.flags,m.kind,m.mbind))
  name_align : pd.name_align.val = d.name_align.val
  sec_ni : pd.sec_ni.val.map (·.val) = d.sec_ni.val.map (·.val)
  tables : pd.frag_tables.val.map (fun t => t.val.map fun r => (r.in_off,r.out_off,r.len,r.owned,r.shard)) =
    d.frag_tables.val.map (fun t => t.val.map fun r => (r.in_off,r.out_off,r.len,r.owned,r.shard))
  sections : pd.frag_table_sections.val.map (·.inner.val) = d.frag_table_sections.val.map (·.inner.val)
  deferred : pd.deferred.val = d.deferred.val
  own : pd.frag_table_of.val.map (·.val) = d.frag_table_of.val.map (·.val)
  representatives : pd.representatives.val.map (·.inner.val) = d.representatives.val.map (·.inner.val)
  shards : pd.shards.val.map (fun s => (s.sizes.val,s.aligns.val)) = d.shards.val.map (fun s => (s.sizes.val,s.aligns.val))

private theorem mapped_at {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β} (same : xs.map f = ys.map g) {i : Nat} {x : α}
    (at_ : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ f x = g y := by
  have := congrArg (·[i]?) same
  simp only [List.getElem?_map,at_,Option.map_some] at this
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨y,hy,eq.symm⟩

/-- What both routes have in common. -/
theorem handed_of {T : OutSecs → Prop} {SHARDS n : Std.Usize} {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames}
    {d : _root_.bald_layout_bin_merge_dedup.PreDedupN n} {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} {out : OutSecs} {most : Nat}
    (same : SameHanded d pd) (names_ : d.names = names.names) (meta_ : d.name_meta = names.name_meta) (aligns_ : d.name_align = names.name_align) (sec_ni : d.sec_ni = names.sec_ni)
    (many : d.shards.val.length = SHARDS.val)
    (left : ∀ s ∈ d.shards.val, s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧ ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val)
    (fits : ∃ budget : Nat → Nat, ((List.range SHARDS.val).map budget).sum < 3 * 2^62 ∧ ∀ (sh : Nat) (s : _root_.bald_layout_bin_merge_dedup.ShardDedup), d.shards.val[sh]? = some s →
      ∀ (v : Nat) (top a : Std.U64), s.sizes.val[v]? = some top → s.aligns.val[v]? = some a → 0 < top.val → top.val + max a.val 1 ≤ budget sh)
    (tables : d.frag_tables.val.length = d.frag_table_sections.val.length)
    (inside : (∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) → ∀ (t : Nat) table, d.frag_tables.val[t]? = some table → ∃ id ni, d.frag_table_sections.val[t]? = some id ∧
      names.sec_ni.val[place id]? = some ni ∧ ni.val < names.names.val.length ∧ table.val ≠ [] ∧
      ∀ row ∈ table.val, row.shard.val < SHARDS.val ∧ ∀ s z, d.shards.val[row.shard.val]? = some s → s.sizes.val[ni.val]? = some z → row.out_off.val < z.val)
    -- `Named.differ`
    (metadata : names.names.val.length = names.name_meta.val.length) (aligns : names.names.val.length = names.name_align.val.length) (differ : names.names.val.Nodup)
    (nodes : ∀ m ∈ names.name_meta.val, m.mbind = 0#u32) (pow : ∀ a ∈ names.name_align.val, ∃ k, max 1 a.val = 2^k)
    -- No table is left for later.
    (now : ∀ x ∈ d.deferred.val, x = false) (covered : d.frag_tables.val.length ≤ d.deferred.val.length)
    -- The sections so far.
    (table : T out) (room : out.secs.val.length + names.names.val.length + 1 < 2^32) (fine : Aligned out.secs.val)
    (small : ∀ s ∈ out.secs.val, s.size.val ≤ most) (bound : most < 2^62)
    -- `read_header_ends`
    (powers : ∀ a ∈ names.sec_align.val, ∃ k, a.val = 2^k) :
    Handed T SHARDS pd out most := by
  have flat : ∀ m ∈ pd.name_meta.val, m.mbind = 0#u32 := fun m mm => by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mm
    obtain ⟨m',h1,h2⟩ := mapped_at same.meta_ hi
    rw [meta_] at h1
    simp only [Prod.mk.injEq] at h2
    rw [h2.2.2]; exact nodes m' (List.mem_of_getElem? h1)
  have shard {s} (ms : s ∈ pd.shards.val) : ∃ s' ∈ d.shards.val, s.sizes.val = s'.sizes.val ∧ s.aligns.val = s'.aligns.val := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ms
    obtain ⟨s',h1,h2⟩ := mapped_at same.shards hi
    exact ⟨s',List.mem_of_getElem? h1,congrArg Prod.fst h2,congrArg Prod.snd h2⟩
  have many_ : pd.shards.val.length = SHARDS.val := by rw [← many]; simpa using congrArg List.length same.shards
  have ln : pd.names.val.length = names.names.val.length := by rw [same.names,names_]
  refine { metadata := ?_, aligns := ?_, nodes := flat, pow := ?_, differ := ?_, table, room := by rw [ln]; exact room, fine, enough := Nat.le_of_eq many_.symm,
           wide := ?_, powers := ?_, small, bound := by omega, fits := ?_, now := by rw [same.deferred]; exact now, covered := ?_, tabled := ?_, rows := ?_ }
  · rw [ln,metadata,← meta_]; simpa using (congrArg List.length same.meta_).symm
  · rw [ln,aligns,← aligns_,same.name_align]
  · rw [same.name_align,aligns_]; exact pow
  · rw [same.names,names_]; exact differ
  · intro s ms
    obtain ⟨s',ms',h1,h2⟩ := shard ms
    rw [h1,h2,ln]; exact ⟨(left s' ms').1,(left s' ms').2.1⟩
  · intro s ms a ma
    obtain ⟨s',ms',_,h2⟩ := shard ms
    rw [h2] at ma
    rcases (left s' ms').2.2 a ma with rfl | ma
    · exact ⟨0,rfl⟩
    · obtain ⟨k,eq⟩ := powers a ma
      have := Nat.two_pow_pos k
      exact ⟨k,by rw [eq]; exact Nat.max_eq_left (by omega)⟩
  · intro i lt regions of_
    obtain ⟨budget,spare,each⟩ := fits
    have go (k : Nat) (le : k ≤ SHARDS.val) : ((regions.val.take k).map fun r => if r.1.val = 0 then 0 else r.1.val + max r.2.val 1).sum ≤ ((List.range k).map budget).sum := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨s,sz,al,h1,h2,h3,h4⟩ := of_ k (by omega)
        have ih := ih (by omega)
        obtain ⟨s',g1,g2⟩ := mapped_at same.shards h1
        have e1 : s.sizes.val = s'.sizes.val := congrArg Prod.fst g2
        have e2 : s.aligns.val = s'.aligns.val := congrArg Prod.snd g2
        have one := each k s' g1 i sz al (by rw [← e1]; exact h2) (by rw [← e2]; exact h3)
        rw [List.take_add_one,h4,List.range_succ]
        simp only [Option.toList,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        split <;> omega
    have all := go SHARDS.val (Nat.le_refl _)
    rw [List.take_of_length_le (Nat.le_of_eq regions.property)] at all
    unfold need
    rw [List.drop_zero]
    omega
  · rw [same.deferred]; have := congrArg List.length same.tables; simp only [List.length_map] at this; omega
  · have a := congrArg List.length same.tables; have b := congrArg List.length same.sections; simp only [List.length_map] at a b; rw [a,b,tables]
  · intro tops t rows ht
    obtain ⟨rows',h1,h2⟩ := mapped_at same.tables ht
    have lt := (List.getElem?_eq_some_iff.mp h1).1
    obtain ⟨id,ni,e1,e2,e3,_,e4⟩ := inside (fun s ms z mz => by
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ms
      obtain ⟨s',g1,g2⟩ := mapped_at same.shards.symm hi
      refine tops i (by rw [← many]; exact (List.getElem?_eq_some_iff.mp hi).1) s' g1 z ?_
      have eq : s.sizes.val = s'.sizes.val := congrArg Prod.fst g2
      rw [← eq]; exact mz) t rows' h1
    obtain ⟨si,s1,s2⟩ := mapped_at same.sections.symm e1
    have e2 : d.sec_ni.val[place id]? = some ni := by rw [sec_ni]; exact e2
    obtain ⟨ni',n1,n2⟩ := mapped_at same.sec_ni.symm e2
    obtain ⟨k,k1,k2⟩ : ∃ k, bald_layout_bin_merge_core.MergeInputId.index si = ok k ∧ k.val = place id := by
      have here := _root_.bald_layout_bin_merge_dedup.index_place si
      have eq : place si = place id := by unfold place; rw [s2]
      rw [← eq]; exact here
    refine ⟨si,k,ni',s1,k1,by rw [k2]; exact n1,by rw [ln,← n2]; exact e3,fun row mr => ?_⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mr
    obtain ⟨row',r1,r2⟩ := mapped_at h2 hj
    simp only [Prod.mk.injEq] at r2
    obtain ⟨a,b⟩ := e4 row' (List.mem_of_getElem? r1)
    rw [r2.2.2.2.2,r2.2.1]
    refine ⟨a,fun s z hs hz => ?_⟩
    obtain ⟨s',q1,q2⟩ := mapped_at same.shards hs
    refine b s' z q1 ?_
    have eq : s.sizes.val = s'.sizes.val := congrArg Prod.fst q2
    rw [← eq,n2]; exact hz

theorem handed_of_deduped {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ] {T : OutSecs → Prop} {SHARDS n : Std.Usize}
    {storage : _root_.bald_layout_bin_merge_dedup.bald_input_storage.LinkStorage} {scans : DedupScans n}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} {d : _root_.bald_layout_bin_merge_dedup.PreDedupN n}
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat} {out : OutSecs} {most : Nat}
    (same : SameHanded d pd) (wide : n.val = SHARDS.val + 1)
    -- `named_sound`
    (made : Deduped (SHARDS := SHARDS) storage scans names d starts) (slots : SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val)
    (fit : NamesFit scans names g d.frag_table_sections.val)
    -- The scans
    (shards : ∀ id ∈ d.frag_table_sections.val, ∀ sec st, scans.sections.val[place id]? = some sec → GoodScan sec st g → ∀ f ∈ st, g f < SHARDS.val)
    (cut : ∀ id ∈ d.frag_table_sections.val, ∀ sec st, scans.sections.val[place id]? = some sec → GoodScan sec st g → ∃ strings hash2 u,
      Cut (σ := τ) (bytesIn names.merge_data.deref (place id)).val strings u hash2 st (bytesIn names.merge_data.deref (place id)).val.length ∧ (scans.hashed2 = true → hash2 = true))
    (bytes : ∀ id ∈ d.frag_table_sections.val, (bytesIn names.merge_data.deref (place id)).val ≠ [])
    -- `Named.differ`
    (metadata : names.names.val.length = names.name_meta.val.length) (aligns : names.names.val.length = names.name_align.val.length) (differ : names.names.val.Nodup)
    (nodes : ∀ m ∈ names.name_meta.val, m.mbind = 0#u32) (pow : ∀ a ∈ names.name_align.val, ∃ k, max 1 a.val = 2^k)
    -- No table is left for later.
    (now : ∀ x ∈ d.deferred.val, x = false) (covered : d.frag_tables.val.length ≤ d.deferred.val.length)
    -- The sections so far.
    (table : T out) (room : out.secs.val.length + names.names.val.length + 1 < 2^32) (fine : Aligned out.secs.val)
    (small : ∀ s ∈ out.secs.val, s.size.val ≤ most) (bound : most < 2^62)
    -- `read_header_ends`
    (powers : ∀ a ∈ names.sec_align.val, ∃ k, a.val = 2^k) :
    Handed T SHARDS pd out most := by
  have left : d.shards.val.length = SHARDS.val ∧ ∀ s ∈ d.shards.val, s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
      ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val := by
    have go {K : Type} {words limit} {Place : _ → _root_.bald_layout_bin_merge_dedup.Owned K → _ → Nat → Bool → Prop}
        (l : _root_.bald_layout_bin_merge_dedup.Left d.shards.val (_root_.bald_layout_bin_merge_dedup.inputsOf scans names d.frag_table_sections starts) words limit Place SHARDS.val names.names.val.length) :
        d.shards.val.length = SHARDS.val ∧ ∀ s ∈ d.shards.val, s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
          ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val := by
      refine ⟨l.1,fun s ms => ?_⟩
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ms
      have lt : i < SHARDS.val := by rw [← l.1]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨u,eq⟩ : ∃ u : Std.Usize, u.val = i := ⟨Usize.ofNatCore i (by scalar_tac),by simp⟩
      obtain ⟨s',_,h1,h2,h3,h4⟩ := l.2 u (by rw [eq]; exact lt)
      rw [eq,hi] at h1
      cases h1
      refine ⟨h2,h3,fun a ma => (h4.given a ma).imp_right fun ⟨j,_,x,t,eq⟩ => ?_⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t⟩ := t
      rw [eq] at t
      simpa only [_root_.bald_layout_bin_merge_dedup.inputsOf,_root_.bald_layout_bin_merge_dedup.read_vec] using List.mem_of_getElem? t
    rcases made.route with ⟨_,l,_⟩ | ⟨l,_⟩
    · exact go l
    · exact go l
  exact handed_of same made.names_ made.meta_ made.aligns made.sec_ni left.1 left.2 made.fits made.tables
    (fun tops t rows ht => rows_inside wide made slots fit shards cut bytes tops t rows ht (by
      have := List.getElem?_eq_getElem (show t < d.deferred.val.length by have := (List.getElem?_eq_some_iff.mp ht).1; omega)
      rw [this,now _ (List.getElem_mem _)]))
    metadata aligns differ nodes pow now covered table room fine small bound powers

/-- The grouped route. It has 32 shards, and its inputs are the merged sections of the link. -/
theorem handed_of_grouped {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ] {T : OutSecs → Prop} {SHARDS : Std.Usize} (thirty : SHARDS.val = 32)
    {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {ids : Slice _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} {index : Slice Std.U32} {scans : Nat → List FragStage} {size : Nat → Nat}
    (m : _root_.bald_layout_bin_merge_dedup.Merging files ids ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans size)
    {d : _root_.bald_layout_bin_merge_dedup.PreDedupN 33#usize} {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN 33#usize}
    {representatives : List _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core.MergeInputId} {out : OutSecs} {most : Nat} (same : SameHanded d pd)
    -- `dedup_grouped_sound`
    (groups : _root_.bald_layout_bin_merge_dedup.OfGroups ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans names representatives d)
    (every : representatives.length = ids.val.length) (self : ∀ (i : Nat) r, representatives[i]? = some r → place r = i)
    (indexed : index.val.map (·.val) = names.sec_ni.val.map (·.val)) (known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length)
    (low : ∀ al ∈ names.sec_align.val, al.val < 2^32)
    (bytes : ∀ data ∈ names.merge_data.val, data.val ≠ [])
    -- `Named.differ`
    (metadata : names.names.val.length = names.name_meta.val.length) (aligns : names.names.val.length = names.name_align.val.length) (differ : names.names.val.Nodup)
    (nodes : ∀ m ∈ names.name_meta.val, m.mbind = 0#u32) (pow : ∀ a ∈ names.name_align.val, ∃ k, max 1 a.val = 2^k)
    -- The sections so far.
    (table : T out) (room : out.secs.val.length + names.names.val.length + 1 < 2^32) (fine : Aligned out.secs.val)
    (small : ∀ s ∈ out.secs.val, s.size.val ≤ most) (bound : most < 2^62) :
    Handed T SHARDS pd out most := by
  obtain ⟨outs,routed,like⟩ := groups.rows
  have many : d.shards.val.length = 32 := by rw [← routed.count]; simpa using congrArg List.length like
  have of_ {sh : Nat} {s} (hs : d.shards.val[sh]? = some s) : ∃ o, outs[sh]? = some o ∧ s.sizes.val = o.sizes.val ∧ s.aligns.val = o.aligns.val := by
    obtain ⟨o,ho,eq⟩ := mapped_at like hs
    exact ⟨o,ho,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have left : ∀ s ∈ d.shards.val, s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧ ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val := by
    intro s ms
    obtain ⟨sh,hs⟩ := List.mem_iff_getElem?.mp ms
    obtain ⟨o,ho,e1,e2⟩ := of_ hs
    have steady := routed.steady o (List.mem_of_getElem? ho)
    rw [e1,e2]
    exact ⟨steady.sizes_,steady.aligns_,by simpa only [_root_.bald_layout_bin_merge_dedup.read_vec] using steady.known⟩
  refine handed_of same groups.names_ groups.meta_ groups.aligns groups.sec_ni (by rw [many,thirty]) left ?_ (by rw [routed.many,groups.sections]) ?_
    metadata aligns differ nodes pow (fun x mx => by rw [groups.now] at mx; exact (List.mem_replicate.mp mx).2) (by rw [routed.many,groups.now,List.length_replicate])
    table room fine small bound (by simpa only [_root_.bald_layout_bin_merge_dedup.read_vec] using m.even)
  · obtain ⟨budget,sum_,below⟩ := routed.budget
    refine ⟨fun sh => budget sh + 2^32,?_,fun sh s hs v top a h1 h2 _ => ?_⟩
    · have add : ∀ l : List Nat, (l.map fun sh => budget sh + 2^32).sum = (l.map budget).sum + l.length * 2^32 := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
      rw [add,List.length_range,thirty]
      omega
    · obtain ⟨o,ho,e1,_⟩ := of_ hs
      have := below sh o ho top (by rw [← e1]; exact List.mem_of_getElem? h1)
      have : a.val < 2^32 := by
        rcases (left s (List.mem_of_getElem? hs)).2.2 a (List.mem_of_getElem? h2) with rfl | ma
        · decide
        · exact low a ma
      show _ ≤ budget sh + 2^32
      omega
  · intro tops
    rw [thirty]
    exact _root_.bald_layout_bin_merge_dedup.group_rows_inside m groups every self indexed known (by simpa only [_root_.bald_layout_bin_merge_dedup.read_vec] using bytes) tops

/-- The fields of `Ready` about the inputs and their tables. -/
theorem routes_of {SHARDS n : Std.Usize} {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames}
    {d : _root_.bald_layout_bin_merge_dedup.PreDedupN n} {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} {inputs : Nat} (same : SameHanded d pd)
    (names_ : d.names = names.names) (sec_ni : d.sec_ni = names.sec_ni) (many : d.shards.val.length = SHARDS.val)
    (each : names.sec_ni.val.length = inputs) (known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length) (count : d.representatives.val.length = inputs)
    (share : ∀ (i : Nat) r, d.representatives.val[i]? = some r → names.sec_ni.val[place r]? = names.sec_ni.val[i]?)
    (full : (∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) → ∀ i < inputs, ∃ t table, d.frag_table_of.val[i]? = some t ∧ d.frag_tables.val[t.val]? = some table ∧ table.val ≠ []) :
    Routes SHARDS pd inputs := by
  have ln : pd.names.val.length = names.names.val.length := by rw [same.names,names_]
  have ni {i : Nat} {x} (h : names.sec_ni.val[i]? = some x) : ∃ y, pd.sec_ni.val[i]? = some y ∧ y.val = x.val := by
    rw [← sec_ni] at h
    obtain ⟨y,h1,h2⟩ := mapped_at same.sec_ni.symm h
    exact ⟨y,h1,h2.symm⟩
  refine ⟨?_,fun x mx => ?_,by rw [← count]; simpa using congrArg List.length same.representatives,fun i r hr => ?_,fun tops i lt => ?_⟩
  · rw [← each,← sec_ni]; simpa using congrArg List.length same.sec_ni
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mx
    obtain ⟨y,h1,h2⟩ := mapped_at same.sec_ni hi
    rw [sec_ni] at h1
    rw [h2,ln]; exact known y (List.mem_of_getElem? h1)
  · obtain ⟨r',h1,h2⟩ := mapped_at same.representatives hr
    have lt : i < names.sec_ni.val.length := by rw [each,← count]; exact (List.getElem?_eq_some_iff.mp h1).1
    obtain ⟨x,hx⟩ : ∃ x, names.sec_ni.val[i]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
    have hy := (share i r' h1).trans hx
    obtain ⟨a,ha,ea⟩ := ni hx
    obtain ⟨b,hb,eb⟩ := ni hy
    obtain ⟨k,k1,k2⟩ : ∃ k, bald_layout_bin_merge_core.MergeInputId.index r = ok k ∧ k.val = place r' := by
      have here := _root_.bald_layout_bin_merge_dedup.index_place r
      have eq : place r = place r' := by unfold place; rw [h2]
      rw [← eq]; exact here
    have : a = b := UScalar.eq_of_val_eq (ea.trans eb.symm)
    exact ⟨k,a,k1,ha,by rw [k2,this]; exact hb⟩
  · obtain ⟨t,table,h1,h2,h3⟩ := full (fun s ms z mz => by
      obtain ⟨sh,hs⟩ := List.mem_iff_getElem?.mp ms
      obtain ⟨s',g1,g2⟩ := mapped_at same.shards.symm hs
      refine tops sh (by rw [← many]; exact (List.getElem?_eq_some_iff.mp hs).1) s' g1 z ?_
      have eq : s.sizes.val = s'.sizes.val := congrArg Prod.fst g2
      rw [← eq]; exact mz) i lt
    obtain ⟨t',g1,g2⟩ := mapped_at same.own.symm h1
    rw [g2] at h2
    obtain ⟨table',g3,g4⟩ := mapped_at same.tables.symm h2
    refine ⟨t',table',g1,g3,fun none_ => h3 ?_⟩
    rw [none_] at g4
    exact List.map_eq_nil_iff.mp g4

/-- On the grouped route, every input is its own representative. -/
theorem routes_of_grouped {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ] {SHARDS : Std.Usize} (thirty : SHARDS.val = 32)
    {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))} {ids : Slice _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} {index : Slice Std.U32} {scans : Nat → List FragStage} {size : Nat → Nat}
    (m : _root_.bald_layout_bin_merge_dedup.Merging files ids ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans size)
    {d : _root_.bald_layout_bin_merge_dedup.PreDedupN 33#usize} {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN 33#usize}
    {representatives : List _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core.MergeInputId} (same : SameHanded d pd)
    (groups : _root_.bald_layout_bin_merge_dedup.OfGroups ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans names representatives d)
    (every : representatives.length = ids.val.length) (self : ∀ (i : Nat) r, representatives[i]? = some r → place r = i)
    (indexed : index.val.map (·.val) = names.sec_ni.val.map (·.val)) (known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length)
    (bytes : ∀ data ∈ names.merge_data.val, data.val ≠ []) : Routes SHARDS pd ids.val.length := by
  obtain ⟨outs,routed,like⟩ := groups.rows
  have size_ := congrArg List.length indexed
  simp only [List.length_map] at size_
  refine routes_of same groups.names_ groups.sec_ni (by rw [thirty,← routed.count]; simpa using congrArg List.length like) (by rw [← size_]; exact m.names) known
    (by rw [groups.representatives_]; exact every) (fun i r hr => by rw [groups.representatives_] at hr; rw [self i r hr]) fun tops i lt => ?_
  have own := congrArg (·[i]?) groups.own
  simp only [List.getElem?_map,List.getElem?_range (show i < representatives.length by omega)] at own
  obtain ⟨t,h1,h2⟩ := Option.map_eq_some_iff.mp own
  obtain ⟨table,h3⟩ : ∃ table, d.frag_tables.val[i]? = some table := ⟨_,List.getElem?_eq_getElem (by rw [routed.many]; omega)⟩
  obtain ⟨_,_,_,_,_,h4,_⟩ := _root_.bald_layout_bin_merge_dedup.group_rows_inside m groups every self indexed known (by simpa only [_root_.bald_layout_bin_merge_dedup.read_vec] using bytes) tops i table h3
  exact ⟨t,table,h1,by rw [h2]; exact h3,h4⟩

/-- On the ordinary route, the representatives must have the names of their inputs. -/
theorem routes_of_deduped {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ] {SHARDS n : Std.Usize}
    {storage : _root_.bald_layout_bin_merge_dedup.bald_input_storage.LinkStorage} {scans : DedupScans n}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} {d : _root_.bald_layout_bin_merge_dedup.PreDedupN n}
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat}
    (same : SameHanded d pd) (wide : n.val = SHARDS.val + 1)
    (made : Deduped (SHARDS := SHARDS) storage scans names d starts) (slots : SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val)
    (fit : NamesFit scans names g d.frag_table_sections.val)
    (shards : ∀ id ∈ d.frag_table_sections.val, ∀ sec st, scans.sections.val[place id]? = some sec → GoodScan sec st g → ∀ f ∈ st, g f < SHARDS.val)
    (cut : ∀ id ∈ d.frag_table_sections.val, ∀ sec st, scans.sections.val[place id]? = some sec → GoodScan sec st g → ∃ strings hash2 u,
      Cut (σ := τ) (bytesIn names.merge_data.deref (place id)).val strings u hash2 st (bytesIn names.merge_data.deref (place id)).val.length ∧ (scans.hashed2 = true → hash2 = true))
    (bytes : ∀ id ∈ d.frag_table_sections.val, (bytesIn names.merge_data.deref (place id)).val ≠ [])
    (now : ∀ x ∈ d.deferred.val, x = false) (covered : d.frag_tables.val.length ≤ d.deferred.val.length)
    (each : names.sec_ni.val.length = scans.representatives.val.length) (known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length)
    (share : ∀ (i : Nat) r, scans.representatives.val[i]? = some r → names.sec_ni.val[place r]? = names.sec_ni.val[i]?) :
    Routes SHARDS pd scans.representatives.val.length := by
  refine routes_of same made.names_ made.sec_ni (by rcases made.route with ⟨_,l,_⟩ | ⟨l,_⟩ <;> exact l.1) each known (by rw [made.representatives]) (by rw [made.representatives]; exact share) fun tops i lt => ?_
  obtain ⟨t,h1⟩ : ∃ t, d.frag_table_of.val[i]? = some t := ⟨_,List.getElem?_eq_getElem (by rw [made.numbered.size]; exact lt)⟩
  obtain ⟨o,h2,_⟩ := made.numbered.each i _ t (List.getElem?_eq_getElem lt) h1
  have inside : t.val < d.frag_tables.val.length := by rw [made.tables]; exact (List.getElem?_eq_some_iff.mp h2).1
  have here := List.getElem?_eq_getElem inside
  obtain ⟨_,_,_,_,_,h4,_⟩ := rows_inside wide made slots fit shards cut bytes tops t.val _ here (by
    have := List.getElem?_eq_getElem (show t.val < d.deferred.val.length by omega)
    rw [this,now _ (List.getElem_mem _)])
  exact ⟨t,_,h1,here,h4⟩

#print axioms routes_of_deduped
#print axioms routes_of_grouped
#print axioms handed_of_deduped
#print axioms handed_of_grouped
end bald_layout_bin_merge_finish
