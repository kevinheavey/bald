import ShardNames
import MergeStageGrouped
import MergeStageSections

/-! `rests` of `Computed` for a whole link. `finish_merge_dedup` lays out the shards of one
output name after the other, and gives each table the bases of the name in its output section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (Bytes startOf fragment Rests Distinct Owned Book RowAt Hashes PairOf Batch shardOf Cut grouped_rests)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)
open bald_layout_merge_types (OutputSectionId OutputSection)
open LinkReference BaldStage

/-- What `finish_merge_dedup` computes for the output names. Name `i` goes to the output section `osec[i]`. -/
structure Names (s : Sections) {shards : Std.Usize} {K : Type} (osec : List OutputSectionId) (kept : Nat → Nat → List (Owned K))
    (regions : Nat → Array Region shards) (bases : Nat → Array Std.U64 shards) (first size : Nat → Nat) : Prop where
  /-- `names_apart` -/
  apart : ∀ (i j : Nat) (a b : OutputSectionId), osec[i]? = some a → osec[j]? = some b → a.val = b.val → i = j
  /-- `name_regions_ends`, with what the shards keep -/
  books : ∀ i < osec.length, ∀ sh, Book (kept i sh) (at_ (·.1.val) (regions i).val sh)
  pow : ∀ i < osec.length, ∀ r ∈ (regions i).val, ∃ k, r.2.val = 2^k
  /-- `place_name_ends` -/
  laid : ∀ i < osec.length, Laid (regions i).val (first i) (bases i).val shards.val (size i)
  /-- The size and the range that `place_name` returns are those of the layout. Later contents only make the section larger. -/
  output : ∀ i o, osec[i]? = some o → ∃ out, s.outputs[o.val]? = some out ∧ size i ≤ out.size.val ∧ (∃ k, max 1 out.align.val = 2^k) ∧ out.sh_type.val ≠ 8 ∧ LinkObjects.isTls out.flags.val = false
  range : ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2

/-- `names_ends` and `place_names_ends` give the layout of every name. What `Names` asks for besides is what the shards keep,
and that the output section does not get smaller. -/
theorem names_of_placed {s : Sections} {shards : Std.Usize} {K : Type} {kept : Nat → Nat → List (Owned K)}
    {all : List bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.ShardDedup} {names : List (Option bald_layout_bin_merge_names.MergeNameId)}
    {osec : List OutputSectionId} {old new : List OutputSection} {tables : List (Array Std.U64 shards)}
    (apart : ∀ (i j : Nat) (a b : OutputSectionId), osec[i]? = some a → osec[j]? = some b → a.val = b.val → i = j)
    (named : ∀ (i : Nat) (o : OutputSectionId), osec[i]? = some o → ∃ id : bald_layout_bin_merge_names.MergeNameId, id.val = i ∧ names[o.val]? = some (some id))
    (inside : ∀ o ∈ osec, o.val < old.length)
    (placed : ∀ (x : Nat) (id : bald_layout_bin_merge_names.MergeNameId) (sec : OutputSection), names[x]? = some (some id) → old[x]? = some sec →
      PlacedName all id.val sec new[x]? tables[id.val]?)
    (pow : ∀ d ∈ all, ∀ a ∈ d.aligns.val, ∃ k, a.val = 2^k)
    (books : ∀ i < osec.length, ∀ regions : Array Region shards, OfShards all i regions → ∀ sh, Book (kept i sh) (at_ (·.1.val) regions.val sh)) :
    ∃ (regions : Nat → Array Region shards) (bases : Nat → Array Std.U64 shards) (first size : Nat → Nat),
      (∀ i o, osec[i]? = some o → ∃ before after, old[o.val]? = some before ∧ new[o.val]? = some after ∧ after.size.val = size i ∧
        (first i = before.size.val ∨ first i = 0) ∧ OfShards all i (regions i) ∧ tables[i]? = some (bases i)) ∧
      ((∀ i o, osec[i]? = some o → ∃ out, s.outputs[o.val]? = some out ∧ size i ≤ out.size.val ∧ (∃ k, max 1 out.align.val = 2^k) ∧ out.sh_type.val ≠ 8 ∧ LinkObjects.isTls out.flags.val = false) →
        (∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2) → Names s osec kept regions bases first size) := by
  classical
  have each (i : Nat) : ∃ (regions : Array Region shards) (bases : Array Std.U64 shards) (first size : Nat), ∀ o, osec[i]? = some o →
      ∃ before after, old[o.val]? = some before ∧ new[o.val]? = some after ∧ after.size.val = size ∧ (first = before.size.val ∨ first = 0) ∧
        OfShards all i regions ∧ tables[i]? = some bases ∧ Laid regions.val first bases.val shards.val size := by
    cases io : osec[i]? with
    | none => exact ⟨Array.repeat shards (0#u64,0#u64),Array.repeat shards 0#u64,0,0,fun _ no => by cases no⟩
    | some o =>
      have lt := inside o (List.mem_of_getElem? io)
      obtain ⟨id,eq,at_⟩ := named i o io
      obtain ⟨regions,first,size,b,made,start,new_,b_,_,laid⟩ := placed o.val id _ at_ (List.getElem?_eq_getElem lt)
      refine ⟨regions,b,first,size.val,fun o' same => ?_⟩
      cases same
      exact ⟨_,_,List.getElem?_eq_getElem lt,new_,rfl,start,eq ▸ made,eq ▸ b_,laid⟩
  choose regions bases first size each using each
  have at_ (i : Nat) (lt : i < osec.length) := each i _ (List.getElem?_eq_getElem lt)
  refine ⟨regions,bases,first,size,fun i o io => ?_,fun output range => ⟨apart,fun i lt sh => ?_,fun i lt r mr => ?_,fun i lt => ?_,output,range⟩⟩
  · obtain ⟨a,b,h1,h2,h3,h4,h5,h6,_⟩ := each i o io
    exact ⟨a,b,h1,h2,h3,h4,h5,h6⟩
  · obtain ⟨_,_,_,_,_,_,made,_⟩ := at_ i lt
    exact books i lt _ made sh
  · obtain ⟨_,_,_,_,_,_,made,_⟩ := at_ i lt
    obtain ⟨sh,h⟩ := List.mem_iff_getElem?.mp mr
    have small := (List.getElem?_eq_some_iff.mp h).1
    rw [(regions i).property] at small
    obtain ⟨d,sz,al,h1,_,h3,h4⟩ := made sh small
    rw [h] at h4
    cases h4
    exact pow d (List.mem_of_getElem? h1) al (List.mem_of_getElem? h3)
  · obtain ⟨_,_,_,_,_,_,_,_,laid⟩ := at_ i lt
    exact laid

/-- One row of a finished table: the fragment rests in its shard, and the row has the base of this shard in its name. -/
def Rested {K : Type} (stands : K → Bytes → Prop) {shards : Std.Usize} (kept : Nat → List (Owned K)) (regions : Array Region shards)
    (bases : Array Std.U64 shards) (al : Nat) (bytes : Bytes) (row : BaldStage.Row) : Prop :=
  ∃ (sh : Nat) (r : Region) (base : Std.U64) (out : Nat), regions.val[sh]? = some r ∧ al ≤ r.2.val ∧ Rests stands (kept sh) al bytes out ∧
    bases.val[sh]? = some base ∧ row.out_off.val = out + base.val

/-- The route with one table for each section. -/
theorem rested_of_section {K : Type} {stands : K → Bytes → Prop} {shards : Std.Usize} {kept : Nat → List (Owned K)} {regions : Array Region shards}
    {bases : Array Std.U64 shards} {st : List FragStage} {g : FragStage → Nat} {k : Nat} {f : FragStage}
    {row : bald_layout_bin_merge_dedup.bald_layout_merge_types.MergeFrag} {made out al : Nat} {bytes : Bytes} {r : Region}
    (region : regions.val[g f]? = some r) (rests : Rests stands (kept (g f)) al bytes out) (le : al ≤ r.2.val)
    (here : RowAt st g k f row made out) {e : BaldStage.Row} (finished : Finished bases.val row made e) : Rested stands kept regions bases al bytes e := by
  obtain ⟨_,_,base,is,place⟩ := finished
  rw [here.shard] at is
  exact ⟨g f,r,base,out,region,le,rests,is,by have := here.place; omega⟩

/-- The regions of name `n` are the sizes and alignments that the 32 shards have for it (`name_regions_ends`). -/
def NamedRegions (sizes aligns : Nat → List Std.U64) (n : Nat) (regions : Array Region 32#usize) : Prop :=
  ∀ sh < 32, ∃ sz a, (sizes sh)[n]? = some sz ∧ (aligns sh)[n]? = some a ∧ regions.val[sh]? = some (sz,a)

/-- The route with one table for many sections. -/
theorem rested_of_shelves {σ : Type} [bald_layout_bin_merge_dedup.Foreign σ] {batches : List Batch} (shelves : Shelves batches) :
    ∃ kept : Nat → Nat → List (Owned (Hashes × Nat)), ∀ (n : Nat) (regions : Array Region 32#usize), NamedRegions shelves.sizes shelves.aligns n regions →
      (∀ sh, Book (kept n sh) (at_ (·.1.val) regions.val sh)) ∧ ∀ (bases : Array Std.U64 32#usize), ∀ b ∈ batches,
        ∀ (i : Nat) (c : Std.U32) (data : Slice Std.U8) (strings : Bool) (u : Nat) (al : Std.U64) (nm : Std.U32), b.counts[i]? = some c →
          Cut (σ := σ) data.val strings u true (b.scans i) data.val.length → b.inputs.name.val[i]? = some nm → nm.val = n → b.inputs.align.val[i]? = some al →
          ∀ fr, MovedRows b.starts b.final bases.val i fr → ∀ (k : Nat) (f : FragStage) (e : BaldStage.Row), (b.scans i)[k]? = some f → fr.entries[k]? = some e →
            Rested (PairOf (σ := σ)) (kept n) regions bases al.val (fragment data (b.scans i) k f) e := by
  have rests (sh : Nat) (lt : sh < 32) := grouped_rests (σ := σ) (shelves.each sh lt) (shelves.fits sh lt)
  choose kept rests using rests
  refine ⟨fun n sh => if h : sh < 32 then kept sh h n else [],fun n regions is => ⟨fun sh => ?_,
    fun bases b mb i c data strings u al nm hc cut hn vn ha fr moved k f e hf here => ?_⟩⟩
  · dsimp only
    split
    · rename_i lt
      obtain ⟨sz,a,hs,_,hr⟩ := is sh lt
      simpa [bald_layout_bin_merge_finish.at_,hr] using (rests sh lt).1 n sz hs
    · rename_i big
      have : regions.val[sh]? = none := List.getElem?_eq_none (by rw [regions.property]; exact Nat.not_lt.mp big)
      simp [bald_layout_bin_merge_finish.at_,this,Book]
  · have lt : shardOf 32 f < 32 := bald_layout_bin_merge_dedup.shard_small 32 f (by decide)
    obtain ⟨sz,a,hs,hal,hr⟩ := is _ lt
    obtain ⟨⟨le,_⟩,s,row,out,h1,h2,h3,h4,h5,h6,h7⟩ := (rests _ lt).2 b mb i c data strings u n sz a al nm hc cut hn vn ha hs hal k f hf rfl
    obtain ⟨s',row',base,m1,m2,m3,m4,m5,m6⟩ := moved k e here
    rw [h1] at m1; cases m1
    rw [h2] at m2; cases m2
    rw [h5] at m3
    exact ⟨_,_,base,out,hr,le,by dsimp only; rw [dite_eq_left lt]; exact h7,m3,by rw [m6,h6]⟩

/-- `rebase` finishes a row of a table that was made without bases. -/
theorem finished_of_rebase {shards : Std.Usize} {names : Slice (Option bald_layout_bin_merge_names.MergeNameId)} {all : Slice (Array Std.U64 shards)}
    {o : OutputSectionId} {i : Nat} (named : ∃ id : bald_layout_bin_merge_names.MergeNameId, id.val = i ∧ names.val[o.val]? = some (some id))
    {bases : Array Std.U64 shards} (mine : all.val[i]? = some bases) (small : ∀ b ∈ bases.val, b.val < 2^32)
    {row : bald_layout_merge_types.MergeFrag} {base : Std.U64} (is : bases.val[row.shard.val]? = some base) (room : row.out_off.val + base.val < 2^32) :
    Ends (do let b ← bases_in names all o; rebase row b) fun r => r.in_off = row.in_off ∧ r.len = row.len ∧ r.out_off.val = row.out_off.val + base.val := by
  refine (bases_ends names all o i named bases mine small).step fun b same => ?_
  have here := congrArg (·[row.shard.val]?) same
  simp only [List.getElem?_map,is,Option.map_some] at here
  cases hb : b.val[row.shard.val]? with
  | none => simp [hb] at here
  | some c =>
    simp only [hb,Option.map_some,Option.some.injEq] at here
    exact (rebase_ends row b c hb (by omega)).imp fun r h => ⟨h.1,h.2.1,by rw [h.2.2.2,here]⟩

/-- An output section without merged contents. -/
def noPool : Pool := ⟨Empty,fun _ _ => False,fun _ => [],fun _ => 0,fun _ => 0,fun a => a.elim,fun _ => trivial,⟨fun _ _ _ p => absurd p (by simp)⟩⟩

variable {τ : Type} [bald_layout_bin_merge_dedup.Foreign τ]

/-- Bald and the reference merge no thread-local data. -/
theorem unthreaded {p : LinkObjects.Part} (h : Sharing.eligible p = true) : LinkObjects.isTls p.flags = false := by
  unfold Sharing.eligible at h
  have none_ : p.flags &&& 0x480 = 0 := by simp only [Bool.and_eq_true,beq_iff_eq] at h; tauto
  have low : (p.flags &&& 0x480) &&& 0x400 = p.flags &&& 0x400 := by rw [Nat.and_assoc]; congr 1
  rw [none_] at low
  simp only [LinkObjects.isTls,← low]; rfl

/-- The field `rests`, from the results of `finish_merge_dedup` and the rows of each table. Only a section that the reference has must be loaded,
so names such as `.debug_str` don't matter. -/
theorem rests_of_names {s : Sections} {m : Match} {t : Target} {K : Type} {stands : K → Bytes → Prop} (distinct : Distinct stands)
    {shards : Std.Usize} {osec : List OutputSectionId} {kept : Nat → Nat → List (Owned K)} {regions : Nat → Array Region shards}
    {bases : Nat → Array Std.U64 shards} {first size : Nat → Nat} (n : Names s osec kept regions bases first size)
    (data : Nat → Slice Std.U8) (scan : Nat → List FragStage) (hash2 : Nat → Bool)
    (cut : ∀ p ∈ t.job.parts, ∀ fr, HasTable s m p.block.id fr → CutUp (τ := τ) p fr (data p.block.id) (scan p.block.id) (hash2 p.block.id))
    (rows : ∀ p ∈ t.job.parts, ∀ fr, HasTable s m p.block.id fr → ∃ i o out, osec[i]? = some o ∧ o.val = fr.output.val ∧ s.outputs[o.val]? = some out ∧
      out.flags.val.testBit 1 = true ∧ Shown t.job.parts p out.flags.val ∧ (∃ k, max 1 p.alignment = 2^k) ∧ max 1 p.alignment ≤ max 1 out.align.val ∧
      ∀ (k : Nat) (f : FragStage) (row : BaldStage.Row), (scan p.block.id)[k]? = some f → fr.entries[k]? = some row →
        Rested stands (kept i) (regions i) (bases i) (max 1 p.alignment) (fragment (data p.block.id) (scan p.block.id) k f) row) :
    ∃ pool : Nat → Pool, ∀ p ∈ t.job.parts, ∀ fr, HasTable s m p.block.id fr → ∀ (k : Nat) (f : FragStage) (row : BaldStage.Row), (scan p.block.id)[k]? = some f →
      fr.entries[k]? = some row → let q := pool fr.output.val; ∃ sh out, row.out_off.val = q.bases sh + out ∧
        Rests q.stands (q.kept sh) (max 1 p.alignment) (fragment (data p.block.id) (scan p.block.id) k f) out ∧
        q.bases sh % max 1 p.alignment = 0 ∧
        (∃ o, s.outputs[fr.output.val]? = some o ∧ q.bases sh + q.tops sh ≤ o.size.val ∧ max 1 p.alignment ∣ max 1 o.align.val ∧
          Shown t.job.parts p o.flags.val ∧ o.sh_type.val ≠ 8 ∧ Lodges o p) ∧
        ∃ r ∈ s.pools fr.output.val, r.1 ≤ q.bases sh ∧ q.bases sh + q.tops sh ≤ r.1 + r.2 := by
  classical
  let mine (i : Nat) (lt : i < osec.length) : Pool :=
    poolOf stands distinct (kept i) (regions := (regions i).val) (bases := (bases i).val) (regions i).property (n.books i lt) (n.laid i lt)
  let pool (a : Nat) : Pool := if h : ∃ (i : Nat) (o : OutputSectionId), osec[i]? = some o ∧ o.val = a
    then mine h.choose (List.getElem?_eq_some_iff.mp h.choose_spec.choose_spec.1).1 else noPool
  have is (i : Nat) (o : OutputSectionId) (at_ : osec[i]? = some o) : pool o.val = mine i (List.getElem?_eq_some_iff.mp at_).1 := by
    have h : ∃ (i : Nat) (o' : OutputSectionId), osec[i]? = some o' ∧ o'.val = o.val := ⟨i,o,at_,rfl⟩
    dsimp only [pool]
    rw [dite_eq_left h]
    have same : h.choose = i := n.apart _ _ _ _ h.choose_spec.choose_spec.1 at_ h.choose_spec.choose_spec.2
    have go : ∀ (j : Nat) (lt : j < osec.length) (e : j = i), mine j lt = mine i (List.getElem?_eq_some_iff.mp at_).1 := by rintro _ _ rfl; rfl
    exact go _ (List.getElem?_eq_some_iff.mp h.choose_spec.choose_spec.1).1 same
  refine ⟨pool,fun p mp fr has k f row at_ here => ?_⟩
  obtain ⟨i,o,out,io,eq,oo,on,shown,pow,le,each⟩ := rows p mp fr has
  obtain ⟨sh,r,base,place,region,le',rests,is_base,row_⟩ := each k f row at_ here
  have lt := (List.getElem?_eq_some_iff.mp io).1
  have small : sh < shards.val := by rw [← (regions i).property]; exact (List.getElem?_eq_some_iff.mp region).1
  have some_ : 0 < (fragment (data p.block.id) (scan p.block.id) k f).length := by
    rw [(cut p mp fr has).length at_]
    exact ((cut p mp fr has).cut.pieces k f at_).1.some_
  obtain ⟨base',is',same,even,from_,upto,_⟩ := pool_room (distinct := distinct) (length := (regions i).property) (books := n.books i lt) (laid := n.laid i lt)
    small region rests some_ pow (n.pow i lt r (List.mem_of_getElem? region)) le'
  rw [is_base] at is'
  cases is'
  obtain ⟨out',oo',fits,wide,bits,other⟩ := n.output i o io
  rw [oo] at oo'
  cases oo'
  obtain ⟨range,mr,lo,hi⟩ := n.range i o io
  rw [← eq]
  dsimp only
  rw [is i o io]
  refine ⟨sh,place,by rw [same,row_]; omega,rests,even,⟨out,oo,Nat.le_trans upto fits,?_,shown,bits,on,other.trans (unthreaded (cut p mp fr has).plain).symm⟩,range,mr,Nat.le_trans lo from_,Nat.le_trans upto hi⟩
  exact power_divides pow wide le

#print axioms names_of_placed
#print axioms rested_of_section
#print axioms rested_of_shelves
#print axioms finished_of_rebase
#print axioms rests_of_names
end bald_layout_bin_merge_finish
