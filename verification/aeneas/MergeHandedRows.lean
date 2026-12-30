import MergeNamedRows
import MergeGrouped

/-! Every row that `dedup_named` returns lies inside its shard's region for the name of its table. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard bald_layout_merge_types
variable {σ : Type} [Foreign σ]

theorem fragment_long {data : Slice Std.U8} {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f)
    (inside : startOf st st.length ≤ data.val.length) : (fragment data st k f).length = f.len.val := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have le := start_mono st (show k+1 ≤ st.length by omega)
  have step : startOf st (k+1) = startOf st k + f.len.val := by simp [startOf,at_]
  simp only [fragment,List.length_take,List.length_drop]
  omega

/-- Each shard has a size and an alignment for every name. The alignments are those of sections. -/
theorem Deduped.steady {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} (made : Deduped (SHARDS := SHARDS) storage scans names d starts) :
    d.shards.val.length = SHARDS.val ∧ ∀ s ∈ d.shards.val, s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
      ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val := by
  have go {K : Type} {words limit} {Place : _ → Owned K → _ → Nat → Bool → Prop}
      (l : Left d.shards.val (inputsOf scans names d.frag_table_sections starts) words limit Place SHARDS.val names.names.val.length) :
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
    simpa only [inputsOf,read_vec] using List.mem_of_getElem? t
  rcases made.route with ⟨_,l,_⟩ | ⟨l,_⟩
  · exact go l
  · exact go l

/-- Each table says whether it is left for later. -/
theorem Deduped.covered {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} (made : Deduped (SHARDS := SHARDS) storage scans names d starts) : d.frag_tables.val.length ≤ d.deferred.val.length := by
  rw [made.tables]
  rcases made.route with ⟨_,_,now,_⟩ | ⟨_,_,_,each⟩
  · rw [now,List.length_replicate]
  · refine Nat.le_of_not_lt fun less => ?_
    obtain ⟨_,_,_,_,_,_,marked,_⟩ := each _ _ (List.getElem?_eq_getElem less)
    exact absurd (List.getElem?_eq_some_iff.mp marked).1 (Nat.lt_irrefl _)

/-- Only tables of names that are not loaded are left for later. -/
theorem Deduped.ready {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} (made : Deduped (SHARDS := SHARDS) storage scans names d starts) {t : Nat} {id : MergeInputId} {ni : MergeNameId}
    (own : d.frag_table_sections.val[t]? = some id) (named : names.sec_ni.val[place id]? = some ni) (loaded : names.name_alloc.val[ni.val]? = some true) :
    d.deferred.val[t]? = some false := by
  rcases made.route with ⟨_,_,now,_⟩ | ⟨_,_,_,each⟩
  · rw [now,List.getElem?_replicate,ite_eq_left (List.getElem?_eq_some_iff.mp own).1]
  · obtain ⟨_,ni',kept,_,name_,alloc,marked,_⟩ := each t id own
    rw [named] at name_
    cases name_
    rw [loaded] at alloc
    cases alloc
    exact marked

/-- The scan `st` of each owner of a table. Several lists of fragments fit the records of one section, since these drop some bits of the second hash,
so the scan has to be told: `P` says what it is. -/
def Cuts_ {n : Std.Usize} (scans : DedupScans n) (g : FragStage → Nat) (owners : List MergeInputId) (shards : Nat) (P : MergeInputId → List FragStage → Prop) : Prop :=
  ∀ id ∈ owners, ∃ sec st, scans.sections.val[place id]? = some sec ∧ GoodScan sec st g ∧ (∀ f ∈ st, g f < shards) ∧ P id st

/-- The fragments of an owner of a table, whether it has strings or constants. -/
def Fragments_ {n : Std.Usize} (scans : DedupScans n) (names : MergeNames) (id : MergeInputId) (st : List FragStage) : Prop := ∃ strings hash2 u,
  Cut (σ := σ) (bytesIn names.merge_data.deref (place id)).val strings u hash2 st (bytesIn names.merge_data.deref (place id)).val.length ∧ (scans.hashed2 = true → hash2 = true)

/-- Table `t` belongs to this owner, with its scan, alignment and name. Fragment `k` has row `k`, which leads to a place where its shard keeps the same bytes. -/
structure Kept {n : Std.Usize} (names : MergeNames) (d : PreDedupN n) (g : FragStage → Nat) {K : Type} (stands : K → Bytes → Prop)
    (kept : Nat → Nat → List (Owned K)) (table : Slice MergeFrag) (id : MergeInputId) (st : List FragStage) (align : Std.U64) (ni : MergeNameId) : Prop where
  align_ : names.sec_align.val[place id]? = some align
  name_ : names.sec_ni.val[place id]? = some ni
  known : ni.val < names.names.val.length
  size : table.val.length = st.length
  aligned : ∀ f ∈ st, ∃ s most, d.shards.val[g f]? = some s ∧ s.aligns.val[ni.val]? = some most ∧ align.val ≤ most.val
  rows : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row out, table.val[k]? = some row ∧ RowAt st g k f row 0 out ∧
    Rests stands (kept (g f) ni.val) align.val (fragment (bytesIn names.merge_data.deref (place id)) st k f) out

/-- **What a route leaves**: the names of `merge_names`, the same for all shards, a table for every input that represents others, and rows that lead to the bytes.
`P` says what the scan of an owner is, `used` which strings the link has. -/
structure RouteLeaves (SHARDS : Nat) {n : Std.Usize} (representatives : List MergeInputId) (names : MergeNames) (d : PreDedupN n) (g : FragStage → Nat)
    (P : MergeInputId → List FragStage → Prop) (used : Bytes → Prop) : Prop where
  names_ : d.names = names.names
  meta_ : d.name_meta = names.name_meta
  aligns : d.name_align = names.name_align
  sec_ni : d.sec_ni = names.sec_ni
  steady : d.shards.val.length = SHARDS ∧ ∀ s ∈ d.shards.val, s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
    ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val
  size : d.frag_table_of.val.length = representatives.length
  owner : ∀ (i : Nat) (r : MergeInputId) (t : FragTableId), representatives[i]? = some r → d.frag_table_of.val[i]? = some t →
    ∃ id, d.frag_table_sections.val[t.val]? = some id ∧ place id = place r
  /-- A name has the largest alignment of its inputs. -/
  most : ∀ id ∈ d.frag_table_sections.val, ∃ align ni most, names.sec_align.val[place id]? = some align ∧ names.sec_ni.val[place id]? = some ni ∧
    names.name_align.val[ni.val]? = some most ∧ align.val ≤ most.val
  /-- Only tables of names that are not loaded are left for later. -/
  covered : d.frag_tables.val.length ≤ d.deferred.val.length
  ready : ∀ (t : Nat) (id : MergeInputId) (ni : MergeNameId), d.frag_table_sections.val[t]? = some id → names.sec_ni.val[place id]? = some ni →
    names.name_alloc.val[ni.val]? = some true → d.deferred.val[t]? = some false
  /-- If no shard is too large, no two strings share a key, and the shards have a place for each fragment. -/
  rows : (∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) → ∃ (K : Type) (stands : K → Bytes → Prop) (kept : Nat → Nat → List (Owned K)),
    (Distinct fun k b => stands k b ∧ used b) ∧
    (∀ sh < SHARDS, ∃ s, d.shards.val[sh]? = some s ∧ s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
      ∀ (v : Nat) (top : Std.U64), s.sizes.val[v]? = some top → Book (kept sh v) top.val) ∧
    ∀ (t : Nat) (table : Slice MergeFrag), d.frag_tables.val[t]? = some table → d.deferred.val[t]? = some false → ∃ id st align ni,
      d.frag_table_sections.val[t]? = some id ∧ P id st ∧ (∀ f ∈ st, g f < SHARDS) ∧ Kept names d g stands kept table id st align ni

/-- These are the hashes of the bytes and their length. -/
def Hashed_ (k : Hashes × Nat) (b : Bytes) : Prop := HashOf (σ := σ) k.1 b ∧ b.length = k.2

/-- **What the shards keep of each name, and where the rows of every finished table lead**, on both routes. Keys are the bytes or their hashes.
If the shards compared hashes, no two strings of the link (`used`) may share them. -/
theorem rows_rest {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat} (wide : n.val = SHARDS.val + 1)
    (made : Deduped (SHARDS := SHARDS) storage scans names d starts)
    (slots : SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val) (fit : NamesFit scans names g d.frag_table_sections.val)
    {P : MergeInputId → List FragStage → Prop} (cut : Cuts_ scans g d.frag_table_sections.val SHARDS.val P) (whole : ∀ id st, P id st → Fragments_ (σ := σ) scans names id st)
    (tops : ∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) :
    ∃ (K : Type) (stands : K → Bytes → Prop) (kept : Nat → Nat → List (Owned K)),
      (∀ used : Bytes → Prop, (¬ Bytewise SHARDS storage scans names d starts → NoCollision (σ := σ) used) → Distinct fun k b => stands k b ∧ used b) ∧
      (∀ sh < SHARDS.val, ∃ s, d.shards.val[sh]? = some s ∧ s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
        ∀ (v : Nat) (top : Std.U64), s.sizes.val[v]? = some top → Book (kept sh v) top.val) ∧
      ∀ (t : Nat) (table : Slice MergeFrag), d.frag_tables.val[t]? = some table → d.deferred.val[t]? = some false → ∃ id st align ni,
        d.frag_table_sections.val[t]? = some id ∧ P id st ∧ (∀ f ∈ st, g f < SHARDS.val) ∧ Kept names d g stands kept table id st align ni := by
  have few : SHARDS.val ≤ Std.Usize.max := by scalar_tac
  have tabled : Tabled (inputsOf scans names d.frag_table_sections starts) SHARDS.val (d.frag_table_sections.val.map (slotsOf scans.sections.val)).sum := by
    have := tabled_of_starts (i := inputsOf scans names d.frag_table_sections starts) (shards := SHARDS.val) (starts := starts.val) (fun o mo => by
      simp only [inputsOf,read_vec] at mo ⊢
      obtain ⟨sec,st,align,ni,_,g1,g2,_,_,g3,_,g4,_⟩ := fit.each o mo
      exact ⟨sec,ni,align,g1,g4,g3,ordered_of_scan g2 wide⟩) (by simpa only [inputsOf,read_vec] using slots) (by simp only [inputsOf,read_vec])
    simpa only [inputsOf,read_vec] using this
  -- Which section a table belongs to.
  have owner (t : Nat) (table : Slice MergeFrag) (ht : d.frag_tables.val[t]? = some table) : ∃ id sec st align ni first, d.frag_table_sections.val[t]? = some id ∧
      id ∈ d.frag_table_sections.val ∧ scans.sections.val[place id]? = some sec ∧ GoodScan sec st g ∧ P id st ∧ (∀ f ∈ st, g f < SHARDS.val) ∧ names.sec_align.val[place id]? = some align ∧
      names.sec_ni.val[place id]? = some ni ∧ ni.val < names.names.val.length ∧
      TableAt (inputsOf scans names d.frag_table_sections starts) names.names.val.length t id sec first ni align := by
    have lt : t < d.frag_table_sections.val.length := by rw [← made.tables]; exact (List.getElem?_eq_some_iff.mp ht).1
    obtain ⟨id,hid⟩ : ∃ id, d.frag_table_sections.val[t]? = some id := ⟨_,List.getElem?_eq_getElem lt⟩
    have mem := List.mem_of_getElem? hid
    obtain ⟨_,_,align,ni,_,_,_,_,_,h2,_,h3,known,_,_⟩ := fit.each id mem
    obtain ⟨sec,st,h1,good,own,p⟩ := cut id mem
    obtain ⟨first,hf⟩ : ∃ first, starts.val[t]? = some first := ⟨_,List.getElem?_eq_getElem (by rw [slots.1,List.length_map]; omega)⟩
    refine ⟨id,sec,st,align,ni,first,hid,mem,h1,good,p,own,h2,h3,known,?_⟩
    exact ⟨by simpa only [inputsOf,read_vec] using hid,by simpa only [inputsOf,read_vec] using h1,by simpa only [inputsOf,read_vec] using hf,
      by simpa only [inputsOf,read_vec] using h3,known,by simpa only [inputsOf,read_vec] using h2⟩
  by_cases bytewise : Bytewise SHARDS storage scans names d starts
  · obtain ⟨exact_,left,_,each⟩ := bytewise
    obtain ⟨kept,books,all⟩ := exact_named left few tops tabled
    refine ⟨Bytes,fun k b => k = b,kept,fun _ _ k a b x y => x.1.symm.trans y.1,books,fun t table ht _ => ?_⟩
    obtain ⟨id,sec,st,align,ni,first,hid,mem,h1,good,p,own,h2,h3,known,at_⟩ := owner t table ht
    obtain ⟨strings,hash2,u,c1,c2⟩ := whole id st p
    obtain ⟨t',e1,e2⟩ := each t id hid
    rw [ht] at e1
    cases e1
    obtain ⟨aligned,rest⟩ := all t id sec first ni align at_ st g good own fun f mf => by obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mf; exact (c1.pieces k f hk).1.some_
    obtain ⟨size,rows⟩ := rest storage table (by simpa only [inputsOf,read_vec] using e2)
    exact ⟨id,st,align,ni,hid,p,own,h2,h3,known,size,aligned,rows⟩
  · obtain ⟨left,_,tops',each⟩ := made.route.resolve_left bytewise
    obtain ⟨kept,books,all⟩ := hashed_named left few tops' tabled
    refine ⟨Hashes × Nat,Hashed_ (σ := σ),fun sh v => sized (kept sh v),fun used free k a b x y => ?_,fun sh lt => ?_,fun t table ht now => ?_⟩
    · exact free bytewise k.1 a b x.2 y.2 x.1.1 y.1.1 (x.1.2.trans y.1.2.symm)
    · obtain ⟨s,b1,b2,b3,book⟩ := books sh lt
      exact ⟨s,b1,b2,b3,fun v top here => (book v top here).sized⟩
    obtain ⟨id,sec,st,align,ni,first,hid,mem,h1,good,p,own,h2,h3,known,at_⟩ := owner t table ht
    obtain ⟨strings,hash2,u,c1,c2⟩ := whole id st p
    obtain ⟨t',ni',done_,e1,_,_,e3,_,e4⟩ := each t id hid
    rw [ht] at e1
    cases e1
    rw [now] at e3
    have yes : done_ = true := by
      have := Option.some.inj e3
      revert this
      cases done_ <;> decide
    obtain ⟨aligned,rest⟩ := all t id sec first ni align at_ st g good own strings hash2 u c1 c2
    have zero {sh : Nat} {base : Std.U32} (h : (Array.repeat SHARDS 0#u32).val[sh]? = some base) : base = 0#u32 := by
      have := List.mem_of_getElem? h
      rw [show (Array.repeat SHARDS 0#u32).val = List.replicate SHARDS.val 0#u32 by simp [Array.repeat]] at this
      exact (List.mem_replicate.mp this).2
    obtain ⟨size,rows⟩ := rest SHARDS (Array.repeat SHARDS 0#u32) storage table (by simpa only [inputsOf,read_vec] using e4 yes) (fun sh s top base a b c => by
      have := tops' s (List.mem_of_getElem? a) top (List.mem_of_getElem? b)
      rw [zero c]
      show top.val + 0 < _
      omega)
    refine ⟨id,st,align,ni,hid,p,own,h2,h3,known,size,aligned,fun k f hf => ?_⟩
    obtain ⟨row,base,out,q1,q2,q3,e,me,key,len,place_,even⟩ := rows k f hf
    rw [zero q2] at q3
    exact ⟨row,out,q1,q3,_,List.mem_map.mpr ⟨e,me,rfl⟩,⟨key,len.symm⟩,len,place_,even⟩

/-- The ordinary route. -/
theorem leaves_of_deduped {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat} (wide : n.val = SHARDS.val + 1)
    (made : Deduped (SHARDS := SHARDS) storage scans names d starts)
    (slots : SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val) (fit : NamesFit scans names g d.frag_table_sections.val)
    {P : MergeInputId → List FragStage → Prop} (cut : Cuts_ scans g d.frag_table_sections.val SHARDS.val P) (whole : ∀ id st, P id st → Fragments_ (σ := σ) scans names id st)
    {used : Bytes → Prop} (free : ¬ Bytewise SHARDS storage scans names d starts → NoCollision (σ := σ) used) :
    RouteLeaves SHARDS.val scans.representatives.val names d g P used := by
  refine ⟨made.names_,made.meta_,made.aligns,made.sec_ni,made.steady,made.numbered.size,made.numbered.each,fun id mo => ?_,made.covered,fun _ _ _ => made.ready,fun tops => ?_⟩
  · obtain ⟨_,_,al,ni,most,_,_,_,_,h1,_,h2,_,h3,h4⟩ := fit.each id mo
    exact ⟨al,ni,most,h1,h2,h3,h4⟩
  · obtain ⟨K,stands,kept,distinct,rest⟩ := rows_rest wide made slots fit cut whole tops
    exact ⟨K,stands,kept,distinct _ free,rest⟩

/-- What `finish_merge_dedup` needs of the rows, if no shard is too large. -/
theorem rows_inside {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat} (wide : n.val = SHARDS.val + 1)
    (made : Deduped (SHARDS := SHARDS) storage scans names d starts)
    (slots : SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val) (fit : NamesFit scans names g d.frag_table_sections.val)
    {P : MergeInputId → List FragStage → Prop} (cut : Cuts_ scans g d.frag_table_sections.val SHARDS.val P) (whole : ∀ id st, P id st → Fragments_ (σ := σ) scans names id st)
    (bytes : ∀ id ∈ d.frag_table_sections.val, (bytesIn names.merge_data.deref (place id)).val ≠ [])
    (tops : ∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) :
    ∀ (t : Nat) (table : Slice MergeFrag), d.frag_tables.val[t]? = some table → d.deferred.val[t]? = some false → ∃ (id : MergeInputId) (ni : MergeNameId),
      d.frag_table_sections.val[t]? = some id ∧ names.sec_ni.val[place id]? = some ni ∧ ni.val < names.names.val.length ∧ table.val ≠ [] ∧
      ∀ row ∈ table.val, row.shard.val < SHARDS.val ∧ ∀ s z, d.shards.val[row.shard.val]? = some s → s.sizes.val[ni.val]? = some z → row.out_off.val < z.val := by
  obtain ⟨K,stands,kept,_,books,each⟩ := rows_rest wide made slots fit cut whole tops
  intro t table ht now
  obtain ⟨id,st,align,ni,hid,p,own,h⟩ := each t table ht now
  have mem := List.mem_of_getElem? hid
  obtain ⟨_,_,_,cut_,_⟩ := whole id st p
  -- Something was cut into fragments, so there is one.
  have full : st ≠ [] := fun none_ => by
    have := cut_.total
    rw [none_] at this
    exact bytes id mem (List.eq_nil_of_length_eq_zero this.symm)
  refine ⟨id,ni,hid,h.name_,h.known,fun none_ => full (List.eq_nil_of_length_eq_zero (by rw [← h.size,none_]; rfl)),fun row mr => ?_⟩
  -- The row of fragment `k` ends where the shard still has room.
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mr
  obtain ⟨f,hf⟩ : ∃ f, st[k]? = some f := ⟨_,List.getElem?_eq_getElem (by rw [← h.size]; exact (List.getElem?_eq_some_iff.mp hk).1)⟩
  obtain ⟨row',out,r1,r2,r3⟩ := h.rows k f hf
  rw [hk] at r1
  cases r1
  have mf := List.mem_of_getElem? hf
  have own := own f mf
  refine ⟨by rw [r2.shard]; exact own,fun s z hs hz => ?_⟩
  obtain ⟨s',b1,_,_,book⟩ := books (g f) own
  rw [r2.shard,b1] at hs
  cases hs
  have := r3.below (book _ _ hz)
  rw [fragment_long hf (Nat.le_of_eq cut_.total)] at this
  have := (cut_.pieces k f hf).1.some_
  rw [r2.place]
  omega

#print axioms rows_rest
#print axioms leaves_of_deduped
#print axioms rows_inside
end bald_layout_bin_merge_dedup
