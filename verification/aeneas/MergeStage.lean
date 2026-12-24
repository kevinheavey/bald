import BaldStageEntries
import MergeRows
import MergeWide
import BaldStageSited

/-! From the merge passes to stage 84. `Computed` says how the caller has to use
the proved functions. It then follows that the tables are as `merged_of_tables`
needs them. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference LinkResolve
open bald_layout_bin_merge_dedup (Bytes startOf before Rests Distinct Laid fragment zeroAt rows_apart start_step)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_layout_bin_merge_dedup.Foreign τ]

/-- A scan cut the bytes of this part, and its table has a row for each fragment. -/
structure CutUp (p : Part) (fr : Fragments) (data : Aeneas.Std.Slice Aeneas.Std.U8) (st : List FragStage) (hash2 : Bool) : Prop where
  plain : Sharing.eligible p = true
  bytes : p.block.sites.map Site.addend = data.val.map fun b => (b.val : Int)
  size : data.val.length = p.size
  cut : bald_layout_bin_merge_dedup.Cut data.val (p.flags &&& 32 != 0) p.stride hash2 st data.val.length
  count : fr.entries.length = st.length
  rows : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row, fr.entries[k]? = some row ∧
    row.in_off.val = startOf st k ∧ row.len.val = f.len.val

theorem CutUp.tiles {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) :
    Entities.Tiles 0 (fr.entries.map rowSpan) p.size := by
  have go (n : Nat) : ∀ k, k + n = st.length → Entities.Tiles (startOf st k) ((fr.entries.drop k).map rowSpan) (startOf st st.length) := by
    induction n with
    | zero =>
      intro k eq
      rw [List.drop_of_length_le (by rw [h.count]; omega)]
      show startOf st k = _
      rw [show k = st.length by omega]
    | succ n ih =>
      intro k eq
      have lt : k < st.length := by omega
      have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem lt
      obtain ⟨row,here,begins,length⟩ := h.rows k _ at_
      obtain ⟨lt',eq'⟩ := List.getElem?_eq_some_iff.mp here
      have piece := (h.cut.pieces k _ at_).1
      rw [List.drop_eq_getElem_cons lt',eq',List.map_cons]
      refine ⟨begins,?_,?_⟩
      · have := piece.some_
        show row.in_off.val < row.in_off.val + row.len.val
        omega
      · have next := ih (k+1) (by omega)
        rw [start_step at_] at next
        show Entities.Tiles (row.in_off.val + row.len.val) _ _
        rw [begins,length]
        exact next
  have := go st.length 0 (by omega)
  rw [h.cut.total,h.size] at this
  exact this

theorem CutUp.zero {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) {pos : Nat} (room : pos + p.stride ≤ p.size) :
    Entities.zeroUnit p pos = true ↔ zeroAt data.val p.stride pos := by
  have most : pos + p.stride ≤ data.val.length := by rw [h.size]; exact room
  unfold Entities.zeroUnit
  have moved : ((p.block.sites.drop pos).take p.stride).map Site.addend = ((data.val.drop pos).take p.stride).map fun b => (b.val : Int) := by
    rw [List.map_take,List.map_drop,h.bytes,← List.map_drop,← List.map_take]
  rw [← bald_layout_bin_merge_dedup.unit_zero most]
  have : ((p.block.sites.drop pos).take p.stride).all (·.addend == 0) = (((p.block.sites.drop pos).take p.stride).map Site.addend).all (· == 0) := by
    rw [List.all_map]; rfl
  rw [this,moved,List.all_map,List.all_eq_true]
  refine forall₂_congr fun b _ => ?_
  simp [Aeneas.Std.UScalar.eq_equiv]

theorem CutUp.units {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) :
    ∀ row ∈ fr.entries, Entities.UnitSpan p (rowSpan row) := by
  intro row mr
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mr
  have lt : k < st.length := by rw [← h.count]; exact (List.getElem?_eq_some_iff.mp here).1
  have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem lt
  generalize st[k] = f at at_
  obtain ⟨row',here',begins,length⟩ := h.rows k f at_
  rw [here] at here'
  cases here'
  have piece := (h.cut.pieces k f at_).1
  have plain := h.plain
  have some_ : 0 < p.stride := by
    unfold Sharing.eligible at plain
    simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
    exact plain.1.1.1.1.1.2
  have inside := piece.inside
  rw [h.size] at inside
  have stop : (rowSpan row).stop = startOf st k + f.len.val := by show row.in_off.val + row.len.val = _; rw [begins,length]
  have start : (rowSpan row).start = startOf st k := begins
  have len : (rowSpan row).length = f.len.val := by unfold Entities.Span.length; rw [stop,start]; omega
  have shape := piece.shape
  refine ⟨plain,some_,by rw [start,stop]; have := piece.some_; omega,by rw [stop]; exact inside,by rw [start]; exact piece.start,
    by rw [len]; exact piece.length,?_⟩
  by_cases strings : p.flags &&& 32 = 0
  · rw [ite_eq_left (by simpa using strings),len]
    rw [ite_eq_right (by simpa using strings)] at shape
    exact shape
  · rw [ite_eq_right (by simpa using strings),start,stop,len]
    rw [ite_eq_left (by simpa using strings)] at shape
    obtain ⟨ends,open_⟩ := shape
    have big : p.stride ≤ f.len.val := Nat.le_of_dvd piece.some_ (Nat.dvd_of_mod_eq_zero piece.length)
    refine ⟨?_,(h.zero (by omega)).mpr ends,fun i mi => ?_⟩
    · cases k with
      | zero => exact .inl rfl
      | succ k =>
        have at' : st[k]? = some st[k] := List.getElem?_eq_getElem (by omega)
        generalize st[k] = g at at'
        have before_ := (h.cut.pieces k g at').1
        have shape' := before_.shape
        rw [ite_eq_left (by simpa using strings)] at shape'
        have big' : p.stride ≤ g.len.val := Nat.le_of_dvd before_.some_ (Nat.dvd_of_mod_eq_zero before_.length)
        rw [start_step at']
        exact .inr ((h.zero (by have := start_step at'; omega)).mpr shape'.1)
    · have lt := List.mem_range.mp mi
      rw [← Bool.not_eq_true]
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero piece.length
      have div : f.len.val / p.stride = q := by rw [hq,Nat.mul_div_cancel_left _ some_]
      rw [div] at lt
      have : (i + 1) * p.stride < q * p.stride := Nat.mul_lt_mul_of_pos_right (by omega) some_
      have eq : q * p.stride = f.len.val := by rw [hq,Nat.mul_comm]
      rw [Nat.add_mul,Nat.one_mul] at this
      rw [h.zero (by omega)]
      refine open_ _ (Nat.le_add_right _ _) (by omega) ?_
      rw [Nat.add_mod,piece.start,Nat.mul_mod_left]
      simp

/-- The bytes that a row covers. -/
theorem CutUp.content {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) {k : Nat} {f : FragStage}
    (at_ : st[k]? = some f) {row : Row} (here : fr.entries[k]? = some row) :
    content p (rowSpan row) = (fragment data st k f).map fun b => (b.val : Int) := by
  obtain ⟨row',here',begins,length⟩ := h.rows k f at_
  rw [here] at here'
  cases here'
  have len : (rowSpan row).length = f.len.val := by
    show row.in_off.val + row.len.val - row.in_off.val = _
    rw [length]; omega
  unfold BaldStage.content fragment
  rw [len,show (rowSpan row).start = startOf st k from begins,List.map_take,List.map_drop,h.bytes,← List.map_drop,← List.map_take]

/-- How one output name was merged: what each shard keeps, and where it starts. -/
structure Pool where
  Key : Type
  stands : Key → Bytes → Prop
  kept : Nat → List (bald_layout_bin_merge_dedup.Owned Key)
  tops : Nat → Nat
  bases : Nat → Nat
  /-- No two strings of the link share a key. -/
  distinct : Distinct stands
  books : ∀ s, bald_layout_bin_merge_dedup.Book (kept s) (tops s)
  laid : Laid tops bases

/-- What the callers of the proved functions still have to do right. -/
structure Computed (τ : Type) [bald_layout_bin_merge_dedup.Foreign τ] (s : Sections) (m : Match) (t : Target) where
  data : Nat → Aeneas.Std.Slice Aeneas.Std.U8
  scan : Nat → List FragStage
  hash2 : Bool
  pool : Nat → Pool
  /-- Only sections that `is_mergeable` accepts have a table, so no thread-local ones. -/
  tables : ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
    s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) → p ∈ t.job.parts ∧ ∃ fr, HasTable s m p.block.id fr
  /-- The table comes from a scan of the section's own bytes. -/
  cut : ∀ p ∈ t.job.parts, ∀ fr, HasTable s m p.block.id fr → CutUp (τ := τ) p fr (data p.block.id) (scan p.block.id) hash2
  /-- Each row is the result of its fragment, moved by the base of its shard. The shard has
  its room in the output section. -/
  rests : ∀ p ∈ t.job.parts, ∀ fr, HasTable s m p.block.id fr → ∀ (k : Nat) (f : FragStage) (row : Row), (scan p.block.id)[k]? = some f →
    fr.entries[k]? = some row → let q := pool fr.output.val; ∃ sh out, row.out_off.val = q.bases sh + out ∧
      Rests q.stands (q.kept sh) (max 1 p.alignment) (fragment (data p.block.id) (scan p.block.id) k f) out ∧
      q.bases sh % max 1 p.alignment = 0 ∧
      (∃ o, s.outputs[fr.output.val]? = some o ∧ q.bases sh + q.tops sh ≤ o.size.val ∧ max 1 p.alignment ∣ max 1 o.align.val ∧
        Shown t.job.parts p o.flags.val ∧ o.sh_type.val ≠ 8) ∧
      ∃ r ∈ s.pools fr.output.val, r.1 ≤ q.bases sh ∧ q.bases sh + q.tops sh ≤ r.1 + r.2
  /-- No address points past the end of a merged section. -/
  inside : ∀ q ∈ t.job.parts ++ t.tls, ∀ a ∈ q.block.sites, ∀ d, a.key.bind (oracle t.job.source.input) = some d →
    a.kind.isSize = false → ∀ p ∈ t.job.parts, p.block.id = d.sectionId → (∃ fr, HasTable s m p.block.id fr) →
      ∃ n ≤ p.size, Entities.offset a d = some n

theorem CutUp.length {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) {k : Nat} {f : FragStage}
    (at_ : st[k]? = some f) : (fragment data st k f).length = f.len.val := by
  have := (h.cut.pieces k f at_).1.inside
  simp [fragment]
  omega

theorem CutUp.some_ {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) : fr.entries ≠ [] := by
  intro none_
  have tiles := h.tiles
  rw [none_] at tiles
  have zero : 0 = p.size := tiles
  have plain := h.plain
  unfold Sharing.eligible at plain
  simp only [Bool.and_eq_true,decide_eq_true_eq] at plain
  have := plain.1.1.1.1.2
  omega

/-- Rows of any table, with their fragments. -/
theorem CutUp.row {p : Part} {fr : Fragments} {data st hash2} (h : CutUp p fr data st hash2) {row : Row} (mr : row ∈ fr.entries) :
    ∃ (k : Nat) (f : FragStage), st[k]? = some f ∧ fr.entries[k]? = some row ∧ row.len.val = f.len.val := by
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mr
  have lt : k < st.length := by rw [← h.count]; exact (List.getElem?_eq_some_iff.mp here).1
  have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem lt
  obtain ⟨row',here',_,length⟩ := h.rows k _ at_
  rw [here] at here'
  cases here'
  exact ⟨k,_,at_,here,length⟩

theorem tables_of_computed {s : Sections} {m : Match} {t : Target} (c : Computed τ s m t) : MergeTables s m t := by
  have table (p : Part) (mp : p ∈ t.job.parts) (fr : Fragments) (has : HasTable s m p.block.id fr) : MergeTable s m p fr :=
    ⟨has,(c.cut p mp fr has).some_,(c.cut p mp fr has).tiles,(c.cut p mp fr has).units⟩
  refine ⟨fun p mp file sec pl n lt id_ pl_ map_ => ?_,fun p mp fr mt row mr => ?_,fun p mp q mq fr fr' mt mt' same row mr row' mr' => ?_,
    fun q mq a ma d def_ size_ p mp id_ has => ?_⟩
  · obtain ⟨here,fr,has⟩ := c.tables p mp file sec pl n lt id_ pl_ map_
    exact ⟨here,fr,table p here fr has⟩
  · have cut := c.cut p mp fr mt.here
    obtain ⟨k,f,at_,here,length⟩ := cut.row mr
    obtain ⟨sh,out,place,rests,even,⟨o,ho,fits,aligned,perms,data_⟩,r,hr,lo,hi⟩ := c.rests p mp fr mt.here k f row at_ here
    have low := rests.below ((c.pool fr.output.val).books sh)
    rw [cut.length at_,← length] at low
    obtain ⟨_,_,_,_,_,evens⟩ := rests
    exact ⟨⟨o,ho,by omega,aligned,perms,data_⟩,by rw [place,Nat.add_mod,even,evens]; simp,r,hr,by omega,by omega⟩
  · have cut := c.cut p mp fr mt.here
    have cut' := c.cut q mq fr' mt'.here
    obtain ⟨k,f,at_,here,length⟩ := cut.row mr
    obtain ⟨k',f',at',here',length'⟩ := cut'.row mr'
    obtain ⟨sh,out,place,rests,_⟩ := c.rests p mp fr mt.here k f row at_ here
    obtain ⟨sh',out',place',rests',_⟩ := c.rests q mq fr' mt'.here k' f' row' at' here'
    rw [← same] at place' rests'
    have := rows_apart (c.pool fr.output.val).distinct (c.pool fr.output.val).books (c.pool fr.output.val).laid rests rests'
      (by rw [cut.length at_]; exact (cut.cut.pieces k f at_).1.some_) (by rw [cut'.length at']; exact (cut'.cut.pieces k' f' at').1.some_)
    rw [cut.length at_,cut'.length at',← length,← length',← place,← place'] at this
    rcases this with h | h | ⟨h,bytes⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,by rw [cut.content at_ here,cut'.content at' here',bytes]⟩)
  · obtain ⟨fr,mt⟩ := has
    exact c.inside q mq a ma d def_ size_ p mp id_ ⟨fr,mt.here⟩

/-- Stage 84 for every target, from how the proved functions are used. -/
theorem merged_of_computed {d : Demand} {s : Sections} {m : Match} {t : Target} {ids : List Nat} (selects : Selects d t)
    (scanned : Scanned t) (c : Computed τ s m t) (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat)
    (place : Nat → Nat × Nat) : ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g :=
  have ⟨g,store,same,merged,_⟩ := merged_of_tables (sited selects) (tables_of_computed c) scanned b mixes joined place
  ⟨g,store,same,merged⟩

#print axioms tables_of_computed
#print axioms merged_of_computed
end BaldStage
