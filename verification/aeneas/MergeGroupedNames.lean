import MergeAll

/-! `dedup_grouped`: what `prescan_grouped` makes of the scanned groups once the inputs have their names. The result has the rows that
`dedup` wrote (`Routed`), and a table of its own for each input. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_grouped bald_layout_merge_types
variable {σ : Type} [Foreign σ]

/-- The result of the grouped route for these inputs. No input is an alias of another, and no table is left for later. -/
structure OfGroups (inputs : Inputs) (scans : Nat → List FragStage) (names : MergeNames) (representatives : List MergeInputId) (d : PreDedupN 33#usize) : Prop where
  names_ : d.names = names.names
  meta_ : d.name_meta = names.name_meta
  aligns : d.name_align = names.name_align
  sec_ni : d.sec_ni = names.sec_ni
  representatives_ : d.representatives.val = representatives
  own : d.frag_table_of.val.map (·.val) = List.range representatives.length
  sections : d.frag_table_sections.val = representatives
  now : d.deferred.val = List.replicate representatives.length false
  rows : ∃ outs : List ShardOut, Routed inputs scans representatives.length (2^27 * (1 + 2^32)) names.names.val.length d.frag_tables.val outs ∧
    d.shards.val.map (fun s => (s.sizes.val,s.aligns.val)) = outs.map fun s => (s.sizes.val,s.aligns.val)

private theorem cloned {α : Type} {c : core.clone.Clone α} (same : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec α) : Gives (alloc.vec.CloneVec.clone c v) fun w => w.val = v.val := by
  obtain ⟨s,run,e⟩ := Straight.result (Slice.clone_spec (clone := c.clone) (s := v.slice) fun x _ => same x)
  intro w ran
  simp only [alloc.vec.CloneVec.clone,run,← e,bind_ok,bind_tc_ok] at ran
  rw [← result_same ran]

/-- For the inputs that `scan` took. -/
theorem dedup_grouped_sound (hashable : Hashable (σ := σ)) (par1 par2 : bald_par.Par) (storage : bald_input_storage.LinkStorage)
    (files : Slice (bald_input_types.ObjectFile (σ := σ))) (ids : Slice bald_input_types.InputSectionId) (names : MergeNames) (representatives : alloc.vec.Vec MergeInputId)
    (index : Slice Std.U32) (same : index.val.map (·.val) = names.sec_ni.val.map (·.val)) (every : representatives.val.length = ids.val.length)
    (scans : Nat → List FragStage) (size : Nat → Nat) (m : Merging files ids ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans size) (few : bytesFrom size 0 ids.val.length < 2^27)
    (low : ∀ al ∈ names.sec_align.val, al.val < 2^32)
    (counts : names.representative_frags_by_name.val.length = names.names.val.length) :
    Gives (scan par1 files ids) fun r => ∀ grouped, r = .Ok (some grouped) → Gives (dedup_grouped par2 storage grouped names representatives) fun r => ∀ d, r = some d →
      OfGroups ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans names representatives.val d := by
  intro r scanned grouped eq
  have made (capacity) (keep) := dedup_sound hashable par1 par2 storage files ids _ capacity keep scans size m few (by simpa only [read_vec] using low) r scanned grouped eq
  have short := m.short
  unfold dedup_grouped
  refine Gives.step fun _ _ => Gives.step fun total _ => Gives.step fun _ _ => Gives.step fun policy _ => Gives.step fun b _ => ?_
  cases b with
  | false => exact Gives.ret fun _ no => by cases no
  | true =>
    simp only [ite_true]
    refine Gives.step fun it0 it0_ => Gives.step fun mp0 mp0_ => Gives.step fun capacity capacity_ => Gives.step fun it it_ => Gives.step fun mp mp_ => Gives.step fun name_index index_ => ?_
    obtain rfl := result_same it_
    obtain rfl := result_same mp_
    obtain rfl := result_same it0_
    obtain rfl := result_same mp0_
    have wide : capacity.deref.val.length = names.names.val.length := by
      obtain ⟨_,turned,made_⟩ := bound capacity_
      obtain rfl := result_same turned
      obtain ⟨l,ran,rest⟩ := bound made_
      obtain ⟨size,_⟩ := collected_each (post := fun _ => True) (fun _ _ _ _ => trivial) _ [] (core.iter.traits.iterator.Iterator.Yields.ofSlice names.representative_frags_by_name.deref 0) (by simp) l ran
      split at rest
      · obtain rfl := result_same rest
        rw [read_vec,← counts]
        simpa [read_vec] using size
      · simp at rest
    have index_ : name_index.deref = index := by
      obtain ⟨v,ran,is⟩ := ((core.iter.traits.iterator.Iterator.Yields.ofSlice names.sec_ni.deref 0).map dedup_grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2MergeNameIdU32 ()
        (fun x => (UScalar.cast .U32 (UScalar.cast .Usize x : Std.Usize) : Std.U32)) (fun x _ => by
          show dedup_grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2MergeNameIdU32.call_mut () x = _
          simp [dedup_grouped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2MergeNameIdU32.call_mut,MergeNameId.index,lift])).collect (by
          rw [List.length_map,List.length_drop]
          have := names.sec_ni.property
          rw [read_vec]; omega)
      rw [index_] at ran
      obtain rfl := result_same ran
      refine Slice.ext _ _ ?_
      rw [read_vec,is,List.drop_zero,read_vec]
      refine List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) ?_
      rw [same,List.map_map]
      refine List.map_congr_left fun x _ => ?_
      show (UScalar.cast .U32 (UScalar.cast .Usize x : Std.Usize) : Std.U32).val = x.val
      rw [UScalar.cast_val_eq,small_size x]
      exact Nat.mod_eq_of_lt x.hBounds
    refine Gives.step fun w merged => ?_
    rw [index_] at merged
    have routed := made _ _ w merged
    obtain ⟨tables,outs⟩ := w
    dsimp only at routed ⊢
    obtain ⟨_,plus,wraps,_⟩ := Straight.plusSize (alloc.vec.Vec.len representatives) 1#usize (by
      have : (1#usize : Std.Usize).val = 1 := rfl
      have : (alloc.vec.Vec.len representatives).val = representatives.val.length := by simp
      have : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
      omega)
    simp only [lift,bind_ok,plus,wraps]
    refine Gives.step fun _ _ => Gives.step fun mp mp_ => Gives.step fun own own_ => Gives.step fun reps reps_ => Gives.step fun _ _ => Gives.step fun late late_ =>
      Gives.step fun it it_ => Gives.step fun mp' mp'_ => Gives.step fun shards shards_ => Gives.step fun _ _ => Gives.ret fun d is => ?_
    obtain rfl := result_same mp_
    obtain rfl := result_same it_
    obtain rfl := result_same mp'_
    obtain rfl := Option.some.inj is
    have len : (alloc.vec.Vec.len representatives).val = representatives.val.length := by simp
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,cloned (fun _ => rfl) _ _ reps_,?_,outs.val,by rw [every,← wide]; exact routed,?_⟩
    · obtain ⟨xs,yields,values⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len representatives)
      have zero : (0#usize : Std.Usize).val = 0 := rfl
      have count := congrArg List.length values
      simp only [List.length_map,List.length_range'] at count
      obtain ⟨v,ran,made_⟩ := (yields.map dedup_grouped.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeFragTableId () (fun x => (UScalar.cast .U32 x : Std.U32)) (fun x _ => by
        show dedup_grouped.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeFragTableId.call_mut () x = _
        simp [dedup_grouped.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeFragTableId.call_mut,lift])).collect (by
        rw [List.length_map]; have := representatives.property; omega)
      rw [own_] at ran
      obtain rfl := result_same ran
      dsimp only
      rw [made_,List.map_map]
      have : xs.map ((fun x : Std.U32 => x.val) ∘ fun x : Std.Usize => (UScalar.cast .U32 x : Std.U32)) = xs.map UScalar.val := by
        refine List.map_congr_left fun x mx => ?_
        have : x.val ∈ List.range' (0#usize : Std.Usize).val ((alloc.vec.Vec.len representatives).val - (0#usize : Std.Usize).val) := by rw [← values]; exact List.mem_map_of_mem mx
        rw [List.mem_range'_1] at this
        show (UScalar.cast .U32 x : Std.U32).val = _
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by show x.val < 2^32; omega)
      rw [this,values,zero,len,Nat.sub_zero,List.range_eq_range']
    · obtain ⟨v,ran,is,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (alloc.vec.Vec.len representatives) rfl)
      rw [late_] at ran
      obtain rfl := result_same ran
      dsimp only
      rw [is,len]
    · obtain ⟨v,ran,made_⟩ := ((core.iter.traits.iterator.Iterator.Yields.ofVec outs).map dedup_grouped.closure_3.Insts.CoreOpsFunctionFnMutTupleShardOutShardDedup ()
        (fun out => ⟨out.sizes,out.aligns,out.writes⟩) (fun _ _ => rfl)).collect (by rw [List.length_map]; exact outs.property)
      rw [shards_] at ran
      obtain rfl := result_same ran
      dsimp only
      rw [made_,List.map_map]
      rfl

/-- What `finish_merge_dedup` needs of the rows, if no shard is too large. -/
theorem group_rows_inside {files : Slice (bald_input_types.ObjectFile (σ := σ))} {ids : Slice bald_input_types.InputSectionId} {inputs : Inputs}
    {scans : Nat → List FragStage} {size : Nat → Nat} (m : Merging files ids inputs scans size) {names : MergeNames} {representatives : List MergeInputId} {d : PreDedupN 33#usize}
    (groups : OfGroups inputs scans names representatives d) (every : representatives.length = ids.val.length)
    (self : ∀ (i : Nat) (r : MergeInputId), representatives[i]? = some r → place r = i) (indexed : inputs.name.val.map (·.val) = names.sec_ni.val.map (·.val))
    (known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length) (bytes : ∀ data ∈ inputs.data.val, data.val ≠ []) (tops : ∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) :
    ∀ (t : Nat) (table : Slice MergeFrag), d.frag_tables.val[t]? = some table → ∃ (id : MergeInputId) (ni : MergeNameId), d.frag_table_sections.val[t]? = some id ∧
      names.sec_ni.val[place id]? = some ni ∧ ni.val < names.names.val.length ∧ table.val ≠ [] ∧
      ∀ row ∈ table.val, row.shard.val < 32 ∧ ∀ s z, d.shards.val[row.shard.val]? = some s → s.sizes.val[ni.val]? = some z → row.out_off.val < z.val := by
  intro t table ht
  obtain ⟨outs,routed,same⟩ := groups.rows
  have lt : t < representatives.length := by rw [← routed.many]; exact (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨id,hid⟩ : ∃ id, representatives[t]? = some id := ⟨_,List.getElem?_eq_getElem lt⟩
  have at_ := self t id hid
  have many := congrArg List.length indexed
  simp only [List.length_map] at many
  have inside : t < names.sec_ni.val.length := by rw [← many,m.names]; omega
  obtain ⟨ni,hni⟩ : ∃ ni, names.sec_ni.val[t]? = some ni := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨batches,each,rows⟩ := routed.batches
  obtain ⟨b,mb,j,c,table',s,hc,scan_,name_,align_,ht',size_,hs,final_⟩ := rows t lt
  rw [ht] at ht'
  cases ht'
  have count := (b.recorded.each j c hc).1
  have full : table.val ≠ [] := fun none_ => by
    obtain ⟨_,data,_,_,_,h2,_,_,cut⟩ := m.known t (by omega)
    have total := cut.total
    rw [← scan_,List.eq_nil_of_length_eq_zero (show (b.scans j).length = 0 by rw [← count,← size_,none_]; rfl)] at total
    exact bytes data (List.mem_of_getElem? h2) (List.eq_nil_of_length_eq_zero total.symm)
  refine ⟨id,ni,by rw [groups.sections]; exact hid,by rw [at_]; exact hni,known ni (List.mem_of_getElem? hni),full,fun row mr => ?_⟩
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mr
  obtain ⟨f,hf⟩ : ∃ f, (b.scans j)[k]? = some f := ⟨_,List.getElem?_eq_getElem (by rw [← count,← size_]; exact (List.getElem?_eq_some_iff.mp hk).1)⟩
  obtain ⟨_,data,strings,unit,_,_,_,_,cut⟩ := m.known t (by omega)
  rw [← scan_] at cut
  have own := shard_small 32 f (by decide)
  obtain ⟨out,hout⟩ : ∃ out, outs[shardOf 32 f]? = some out := ⟨_,List.getElem?_eq_getElem (by rw [routed.count]; exact own)⟩
  obtain ⟨s0,hs0,sizes_⟩ : ∃ s0, d.shards.val[shardOf 32 f]? = some s0 ∧ s0.sizes.val = out.sizes.val := by
    have here := congrArg (·[shardOf 32 f]?) same
    simp only [List.getElem?_map,hout,Option.map_some] at here
    obtain ⟨s0,hs0,eq⟩ := Option.map_eq_some_iff.mp here
    exact ⟨s0,hs0,congrArg Prod.fst eq⟩
  obtain ⟨nm,hnm⟩ : ∃ nm, inputs.name.val[t]? = some nm := ⟨_,List.getElem?_eq_getElem (by rw [m.names]; omega)⟩
  obtain ⟨al,hal⟩ : ∃ al, inputs.align.val[t]? = some al := ⟨_,List.getElem?_eq_getElem (by rw [m.aligns]; omega)⟩
  have named : nm.val = ni.val := by
    have here := congrArg (·[t]?) indexed
    simpa only [List.getElem?_map,hnm,hni,Option.map_some,Option.some.injEq] using here
  have steady := routed.steady out (List.mem_of_getElem? hout)
  have low := known ni (List.mem_of_getElem? hni)
  obtain ⟨sz,hsz⟩ : ∃ sz, out.sizes.val[ni.val]? = some sz := ⟨_,List.getElem?_eq_getElem (by rw [steady.sizes_]; exact low)⟩
  obtain ⟨a,ha⟩ : ∃ a, out.aligns.val[ni.val]? = some a := ⟨_,List.getElem?_eq_getElem (by rw [steady.aligns_]; exact low)⟩
  obtain ⟨kept,tabs,stocked⟩ := each _ out hout
  obtain ⟨books,book,all_⟩ := grouped_rests stocked fun z mz => by
    have := tops s0 (List.mem_of_getElem? hs0) z (by rw [sizes_]; exact mz)
    omega
  obtain ⟨_,s',row',o,h1,h2,_,_,h3,h4,rests⟩ := all_ b mb j c data strings unit.val ni.val sz a al nm hc cut (by rw [name_]; exact hnm) named (by rw [align_]; exact hal) hsz ha k f hf rfl
  rw [hs] at h1
  cases h1
  rw [final_ k row hk] at h2
  cases h2
  refine ⟨by rw [h3]; exact own,fun s z hz1 hz2 => ?_⟩
  rw [h3,hs0] at hz1
  cases hz1
  rw [sizes_,hsz] at hz2
  cases hz2
  have below := rests.below (book _ _ hsz)
  have piece := (cut.pieces k f hf).1
  have : (fragment data (b.scans j) k f).length = f.len.val := by
    have := piece.inside
    simp [fragment]
    omega
  have := piece.some_
  omega

#print axioms group_rows_inside
#print axioms dedup_grouped_sound
end bald_layout_bin_merge_dedup
