import MergeGroupedNames
import MergeHandedRows

/-! What the grouped route leaves (`RouteLeaves`). Each input has a table of its own, and strings are compared by both hashes and their length. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_grouped bald_layout_merge_types
variable {σ : Type} [Foreign σ]

/-- The grouped route. `free`: no two strings of the link have the same two hashes and the same length. -/
theorem leaves_of_groups {files : Slice (bald_input_types.ObjectFile (σ := σ))} {ids : Slice bald_input_types.InputSectionId} {names : MergeNames} {index : Slice Std.U32}
    {scans : Nat → List FragStage} {size : Nat → Nat} (m : Merging files ids ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans size)
    {representatives : List MergeInputId} {d : PreDedupN 33#usize} (groups : OfGroups ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans names representatives d)
    (every : representatives.length = ids.val.length) (self : ∀ (i : Nat) (r : MergeInputId), representatives[i]? = some r → place r = i)
    (indexed : index.val.map (·.val) = names.sec_ni.val.map (·.val)) (known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length)
    (most : ∀ i < ids.val.length, ∃ align ni most, names.sec_align.val[i]? = some align ∧ names.sec_ni.val[i]? = some ni ∧ names.name_align.val[ni.val]? = some most ∧ align.val ≤ most.val)
    {P : MergeInputId → List FragStage → Prop} (cut : ∀ (i : Nat) (r : MergeInputId), representatives[i]? = some r → P r (scans i))
    {used : Bytes → Prop} (free : Distinct fun k b => PairOf k b ∧ used b) :
    RouteLeaves 32 representatives names d (shardOf 32) P used := by
  classical
  obtain ⟨outs,routed,same⟩ := groups.rows
  have many : d.shards.val.length = 32 := by rw [← routed.count]; simpa using congrArg List.length same
  have of_ {sh : Nat} {s} (hs : d.shards.val[sh]? = some s) : ∃ o, outs[sh]? = some o ∧ s.sizes.val = o.sizes.val ∧ s.aligns.val = o.aligns.val := by
    have here := congrArg (·[sh]?) same
    simp only [List.getElem?_map,hs,Option.map_some] at here
    obtain ⟨o,ho,eq⟩ := Option.map_eq_some_iff.mp here.symm
    exact ⟨o,ho,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  have steady (s) (ms : s ∈ d.shards.val) : s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧ ∀ a ∈ s.aligns.val, a = 1#u64 ∨ a ∈ names.sec_align.val := by
    obtain ⟨sh,hs⟩ := List.mem_iff_getElem?.mp ms
    obtain ⟨o,ho,h1,h2⟩ := of_ hs
    obtain ⟨g1,g2,g3⟩ := routed.steady o (List.mem_of_getElem? ho)
    exact ⟨by rw [h1]; exact g1,by rw [h2]; exact g2,by rw [h2]; simpa only [read_vec] using g3⟩
  have own (i : Nat) (t : FragTableId) (ht : d.frag_table_of.val[i]? = some t) : t.val = i ∧ i < representatives.length := by
    have here := congrArg (·[i]?) groups.own
    simp only [List.getElem?_map,ht,Option.map_some] at here
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here.symm
    rw [List.getElem_range] at eq
    exact ⟨eq.symm,by simpa using lt⟩
  refine ⟨groups.names_,groups.meta_,groups.aligns,groups.sec_ni,⟨many,steady⟩,by simpa using congrArg List.length groups.own,fun i r t hr ht => ?_,fun id mo => ?_,by rw [groups.now,routed.many,List.length_replicate],fun t id ni own _ _ => ?_,fun tops => ?_⟩
  · refine ⟨r,?_,rfl⟩
    rw [groups.sections,(own i t ht).1]; exact hr
  · rw [groups.sections] at mo
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mo
    rw [self i id hi]
    exact most i (by rw [← every]; exact (List.getElem?_eq_some_iff.mp hi).1)
  · rw [groups.sections] at own
    rw [groups.now,List.getElem?_replicate,ite_eq_left (List.getElem?_eq_some_iff.mp own).1]
  obtain ⟨batches,each,rows⟩ := routed.batches
  -- What shard `sh` keeps
  have shelf (sh : Nat) : ∃ kept : Nat → List (Owned (Hashes × Nat)), ∀ out, outs[sh]? = some out → (∀ (v : Nat) (sz : Std.U64), out.sizes.val[v]? = some sz → Book (kept v) sz.val) ∧ ∀ b ∈ batches,
      ∀ (i : Nat) (c : Std.U32) (data : Slice Std.U8) (strings : Bool) (u n : Nat) (sz a al : Std.U64) (nm : Std.U32), b.counts[i]? = some c →
        Cut data.val strings u true (b.scans i) data.val.length → b.inputs.name.val[i]? = some nm → nm.val = n → b.inputs.align.val[i]? = some al →
        out.sizes.val[n]? = some sz → out.aligns.val[n]? = some a → ∀ (k : Nat) (f : FragStage), (b.scans i)[k]? = some f → shardOf 32 f = sh →
          (al.val ≤ a.val ∧ ∃ m, a.val = 2^m) ∧ ∃ (s : Std.Usize) (row : bald_layout_merge_types.MergeFrag) (out : Nat), b.starts[i]? = some s ∧
            b.final[s.val + k]? = some row ∧ row.in_off.val = startOf (b.scans i) k ∧ row.len = f.len ∧ row.shard.val = sh ∧ row.out_off.val = out ∧
            Rests PairOf (kept n) al.val (fragment data (b.scans i) k f) out := by
    by_cases lt : sh < outs.length
    · obtain ⟨out,ho⟩ : ∃ out, outs[sh]? = some out := ⟨_,List.getElem?_eq_getElem lt⟩
      obtain ⟨s,hs⟩ : ∃ s, d.shards.val[sh]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [many,← routed.count]; exact lt)⟩
      obtain ⟨o,ho',h1,_⟩ := of_ hs
      rw [ho] at ho'
      cases ho'
      obtain ⟨_,_,stocked⟩ := each sh out ho
      obtain ⟨kept,h⟩ := grouped_rests stocked fun z mz => Nat.le_of_lt (tops s (List.mem_of_getElem? hs) z (by rw [h1]; exact mz))
      exact ⟨kept,fun out' ho' => by rw [ho] at ho'; cases ho'; exact h⟩
    · exact ⟨fun _ => [],fun out ho => absurd (List.getElem?_eq_some_iff.mp ho).1 lt⟩
  choose kept holds using shelf
  refine ⟨Hashes × Nat,PairOf,kept,free,fun sh lt => ?_,fun t table ht _ => ?_⟩
  · obtain ⟨s,hs⟩ : ∃ s, d.shards.val[sh]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [many]; exact lt)⟩
    obtain ⟨o,ho,h1,_⟩ := of_ hs
    obtain ⟨g1,g2,_⟩ := steady s (List.mem_of_getElem? hs)
    exact ⟨s,hs,g1,g2,by rw [h1]; exact (holds sh o ho).1⟩
  have lt : t < representatives.length := by rw [← routed.many]; exact (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨id,hid⟩ : ∃ id, representatives[t]? = some id := ⟨_,List.getElem?_eq_getElem lt⟩
  have at_ := self t id hid
  obtain ⟨al,ni,_,hal,hni,_⟩ := most t (by omega)
  have low := known ni (List.mem_of_getElem? hni)
  obtain ⟨nm,hnm⟩ : ∃ nm, index.val[t]? = some nm := ⟨_,List.getElem?_eq_getElem (by rw [m.names]; omega)⟩
  have named : nm.val = ni.val := by
    have here := congrArg (·[t]?) indexed
    simpa only [List.getElem?_map,hnm,hni,Option.map_some,Option.some.injEq] using here
  obtain ⟨b,mb,j,c,table',s,hc,scan_,name_,align_,ht',size_,hs,final_⟩ := rows t lt
  rw [ht] at ht'
  cases ht'
  have count := (b.recorded.each j c hc).1
  obtain ⟨_,data,strings,unit,_,hdata,_,_,cut_⟩ := m.known t (by omega)
  have bytes : bytesIn names.merge_data.deref (place id) = data := by unfold bytesIn; rw [at_,hdata]; rfl
  rw [← scan_] at cut_
  have small (f : FragStage) : shardOf 32 f < 32 := shard_small 32 f (by decide)
  -- Fragment `k` in its shard
  have row_ (k : Nat) (f : FragStage) (hf : (b.scans j)[k]? = some f) := (show _ from by
    obtain ⟨s0,h0⟩ : ∃ s0, d.shards.val[shardOf 32 f]? = some s0 := ⟨_,List.getElem?_eq_getElem (by rw [many]; exact small f)⟩
    obtain ⟨o,ho,h1,h2⟩ := of_ h0
    obtain ⟨g1,g2,_⟩ := steady s0 (List.mem_of_getElem? h0)
    obtain ⟨sz,hsz⟩ : ∃ sz, s0.sizes.val[ni.val]? = some sz := ⟨_,List.getElem?_eq_getElem (by rw [g1]; exact low)⟩
    obtain ⟨a,ha⟩ : ∃ a, s0.aligns.val[ni.val]? = some a := ⟨_,List.getElem?_eq_getElem (by rw [g2]; exact low)⟩
    exact ⟨s0,a,h0,ha,(holds _ o ho).2 b mb j c data strings unit.val ni.val sz a al nm hc cut_ (by rw [name_]; exact hnm) named (by rw [align_]; simpa only [read_vec] using hal)
      (by rw [← h1]; exact hsz) (by rw [← h2]; exact ha) k f hf rfl⟩ : ∃ s0 a, d.shards.val[shardOf 32 f]? = some s0 ∧ s0.aligns.val[ni.val]? = some a ∧ (al.val ≤ a.val ∧ ∃ m, a.val = 2^m) ∧
      ∃ (s : Std.Usize) (row : bald_layout_merge_types.MergeFrag) (out : Nat), b.starts[j]? = some s ∧
        b.final[s.val + k]? = some row ∧ row.in_off.val = startOf (b.scans j) k ∧ row.len = f.len ∧ row.shard.val = shardOf 32 f ∧ row.out_off.val = out ∧
        Rests PairOf (kept (shardOf 32 f) ni.val) al.val (fragment data (b.scans j) k f) out)
  rw [scan_] at count row_
  refine ⟨id,scans t,al,ni,by rw [groups.sections]; exact hid,cut t id hid,fun f _ => small f,by rw [at_]; exact hal,by rw [at_]; exact hni,low,by rw [size_,count],fun f mf => ?_,fun k f hf => ?_⟩
  · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mf
    obtain ⟨s0,a,h1,h2,h3,_⟩ := row_ k f hk
    exact ⟨s0,a,h1,h2,h3.1⟩
  · obtain ⟨_,_,_,_,_,s',row,out,h1,h2,h3,h4,h5,h6,rests⟩ := row_ k f hf
    rw [hs] at h1
    cases h1
    obtain ⟨row',here⟩ : ∃ row', table.val[k]? = some row' := ⟨_,List.getElem?_eq_getElem (by rw [size_,count]; exact (List.getElem?_eq_some_iff.mp hf).1)⟩
    have := final_ k row' here
    rw [h2] at this
    cases this
    exact ⟨row,out,here,⟨h3,h4,h5,h6⟩,by rw [bytes]; exact rests⟩

#print axioms leaves_of_groups
end bald_layout_bin_merge_dedup
