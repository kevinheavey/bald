import MergeNamedRows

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

/-- What `finish_merge_dedup` needs of the rows, if no shard is too large. -/
theorem rows_inside {SHARDS n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : DedupScans n} {names : MergeNames} {d : PreDedupN n}
    {starts : alloc.vec.Vec Std.Usize} {g : FragStage → Nat} (wide : n.val = SHARDS.val + 1)
    (made : Deduped (SHARDS := SHARDS) storage scans names d starts)
    (slots : SlotStarts (d.frag_table_sections.val.map (slotsOf scans.sections.val)) starts.val) (fit : NamesFit scans names g d.frag_table_sections.val)
    (shards : ∀ id ∈ d.frag_table_sections.val, ∀ sec st, scans.sections.val[place id]? = some sec → GoodScan sec st g → ∀ f ∈ st, g f < SHARDS.val)
    (cut : ∀ id ∈ d.frag_table_sections.val, ∀ sec st, scans.sections.val[place id]? = some sec → GoodScan sec st g → ∃ strings hash2 u,
      Cut (σ := σ) (bytesIn names.merge_data.deref (place id)).val strings u hash2 st (bytesIn names.merge_data.deref (place id)).val.length ∧ (scans.hashed2 = true → hash2 = true))
    (bytes : ∀ id ∈ d.frag_table_sections.val, (bytesIn names.merge_data.deref (place id)).val ≠ [])
    (tops : ∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32) :
    ∀ (t : Nat) (table : Slice MergeFrag), d.frag_tables.val[t]? = some table → d.deferred.val[t]? = some false → ∃ (id : MergeInputId) (ni : MergeNameId),
      d.frag_table_sections.val[t]? = some id ∧ names.sec_ni.val[place id]? = some ni ∧ ni.val < names.names.val.length ∧ table.val ≠ [] ∧
      ∀ row ∈ table.val, row.shard.val < SHARDS.val ∧ ∀ s z, d.shards.val[row.shard.val]? = some s → s.sizes.val[ni.val]? = some z → row.out_off.val < z.val := by
  intro t table ht now
  have few : SHARDS.val ≤ Std.Usize.max := by scalar_tac
  have lt : t < d.frag_table_sections.val.length := by rw [← made.tables]; exact (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨id,hid⟩ : ∃ id, d.frag_table_sections.val[t]? = some id := ⟨_,List.getElem?_eq_getElem lt⟩
  have mem := List.mem_of_getElem? hid
  obtain ⟨sec,st,align,ni,most,h1,good,filled,inside,h2,pow,h3,known,h4,le⟩ := fit.each id mem
  have tabled : Tabled (inputsOf scans names d.frag_table_sections starts) SHARDS.val (d.frag_table_sections.val.map (slotsOf scans.sections.val)).sum := by
    have := tabled_of_starts (i := inputsOf scans names d.frag_table_sections starts) (shards := SHARDS.val) (starts := starts.val) (fun o mo => by
      simp only [inputsOf,read_vec] at mo ⊢
      obtain ⟨sec,st,align,ni,_,g1,g2,_,_,g3,_,g4,_⟩ := fit.each o mo
      exact ⟨sec,ni,align,g1,g4,g3,ordered_of_scan g2 wide⟩) (by simpa only [inputsOf,read_vec] using slots) (by simp only [inputsOf,read_vec])
    simpa only [inputsOf,read_vec] using this
  obtain ⟨first,hf⟩ : ∃ first, starts.val[t]? = some first := ⟨_,List.getElem?_eq_getElem (by rw [slots.1,List.length_map]; omega)⟩
  have at_ : TableAt (inputsOf scans names d.frag_table_sections starts) names.names.val.length t id sec first ni align := by
    exact ⟨by simpa only [inputsOf,read_vec] using hid,by simpa only [inputsOf,read_vec] using h1,by simpa only [inputsOf,read_vec] using hf,
      by simpa only [inputsOf,read_vec] using h3,known,by simpa only [inputsOf,read_vec] using h2⟩
  have own := shards id mem sec st h1 good
  -- Something was cut into fragments, so there is one.
  have full : st ≠ [] := fun none_ => by
    obtain ⟨_,_,_,cut_,_⟩ := cut id mem sec st h1 good
    have := cut_.total
    rw [none_] at this
    exact bytes id mem (List.eq_nil_of_length_eq_zero this.symm)
  -- The row of fragment `k` ends where the shard still has room.
  have close {K : Type} {stands : K → Bytes → Prop} {kept : Nat → Nat → List (Owned K)}
      (books : ∀ sh < SHARDS.val, ∃ s, d.shards.val[sh]? = some s ∧ s.sizes.val.length = names.names.val.length ∧ s.aligns.val.length = names.names.val.length ∧
        ∀ (v : Nat) (top : Std.U64), s.sizes.val[v]? = some top → Book (kept sh v) top.val) (size : table.val.length = st.length)
      (rows : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row out, table.val[k]? = some row ∧ RowAt st g k f row 0 out ∧
        Rests stands (kept (g f) ni.val) align.val (fragment (bytesIn names.merge_data.deref (place id)) st k f) out) :
      table.val ≠ [] ∧ ∀ row ∈ table.val, row.shard.val < SHARDS.val ∧ ∀ s z, d.shards.val[row.shard.val]? = some s → s.sizes.val[ni.val]? = some z → row.out_off.val < z.val := by
    refine ⟨fun none_ => full (List.eq_nil_of_length_eq_zero (by rw [← size,none_]; rfl)),fun row mr => ?_⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mr
    obtain ⟨f,hf⟩ : ∃ f, st[k]? = some f := ⟨_,List.getElem?_eq_getElem (by rw [← size]; exact (List.getElem?_eq_some_iff.mp hk).1)⟩
    obtain ⟨row',out,r1,r2,r3⟩ := rows k f hf
    rw [hk] at r1
    cases r1
    have mf := List.mem_of_getElem? hf
    refine ⟨by rw [r2.shard]; exact own f mf,fun s z hs hz => ?_⟩
    obtain ⟨s',b1,_,_,book⟩ := books (g f) (own f mf)
    rw [r2.shard,b1] at hs
    cases hs
    have := r3.below (book _ _ hz)
    rw [fragment_long hf inside] at this
    have := filled f mf
    rw [r2.place]
    omega
  refine ⟨id,ni,hid,h3,known,?_⟩
  rcases made.route with ⟨exact_,left,_,each⟩ | ⟨left,_,tops',each⟩
  · obtain ⟨kept,books,all⟩ := exact_named left few tops tabled
    obtain ⟨t',e1,e2⟩ := each t id hid
    rw [ht] at e1
    cases e1
    obtain ⟨_,rest⟩ := all t id sec first ni align at_ st g good own filled
    obtain ⟨size,rows⟩ := rest storage table (by simpa only [inputsOf,read_vec] using e2)
    exact close books size rows
  · obtain ⟨kept,books,all⟩ := hashed_named left few tops' tabled
    obtain ⟨t',ni',whole,e1,_,_,e3,_,e4⟩ := each t id hid
    rw [ht] at e1
    cases e1
    rw [now] at e3
    have yes : whole = true := by
      have := Option.some.inj e3
      revert this
      cases whole <;> decide
    obtain ⟨strings,hash2,u,c1,c2⟩ := cut id mem sec st h1 good
    obtain ⟨_,rest⟩ := all t id sec first ni align at_ st g good own strings hash2 u c1 c2
    obtain ⟨size,rows⟩ := rest SHARDS (Array.repeat SHARDS 0#u32) storage table (by simpa only [inputsOf,read_vec] using e4 yes) (fun sh s top base a b c => by
      have := tops' s (List.mem_of_getElem? a) top (List.mem_of_getElem? b)
      have zero := List.mem_of_getElem? c
      rw [show (Array.repeat SHARDS 0#u32).val = List.replicate SHARDS.val 0#u32 by simp [Array.repeat]] at zero
      have zero : base = 0#u32 := (List.mem_replicate.mp zero).2
      rw [zero]
      show top.val + 0 < _
      omega)
    refine close (stands := HashOf) books size fun k f hf => ?_
    obtain ⟨row,base,out,q1,q2,q3,q4⟩ := rows k f hf
    have zero := List.mem_of_getElem? q2
    rw [show (Array.repeat SHARDS 0#u32).val = List.replicate SHARDS.val 0#u32 by simp [Array.repeat]] at zero
    have zero : base = 0#u32 := (List.mem_replicate.mp zero).2
    rw [zero] at q3
    exact ⟨row,out,q1,q3,q4⟩

#print axioms rows_inside
end bald_layout_bin_merge_dedup
