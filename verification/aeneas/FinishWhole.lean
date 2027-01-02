import FinishReturns

/-! `finish_merge_dedup` as a whole: where the shards of every name are in the end, and which rows every merged input gets.
A table can be left for later (the debug strings of a large link). What it has then is not covered,
nor are the recorded writes and the places of ordinary contents that go behind the shards. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (small_size got_returns Returns Returns.step Returns.of)
open bald_layout_merge_types (OutputSectionId OutputSection MergeFrag)
open bald_layout_bin_merge_core (MergeInputId)
open bald_layout_script_types (OutSecs)

variable {σ : Type} [Foreign σ] [Calls σ]

theorem gives_of_ends {α : Type} {m : Result α} {p : α → Prop} (h : Ends m p) : Gives m p := by
  obtain ⟨x,run,px⟩ := h
  intro y ran
  rw [run] at ran
  exact returned ran ▸ px

/-- What `dedup_frags` hands over, and the output sections so far. No section has more than `most` bytes. -/
structure Handed (T : OutSecs → Prop) {offsets : Std.Usize} (shards : Std.Usize) (pd : bald_layout_bin_merge_dedup.PreDedupN offsets) (out : OutSecs) (most : Nat) : Prop where
  metadata : pd.names.val.length = pd.name_meta.val.length
  aligns : pd.names.val.length = pd.name_align.val.length
  /-- Without GNU MBIND sections. -/
  nodes : ∀ m ∈ pd.name_meta.val, m.mbind = 0#u32
  pow : ∀ a ∈ pd.name_align.val, ∃ k, max 1 a.val = 2^k
  differ : pd.names.val.Nodup
  table : T out
  room : out.secs.val.length + pd.names.val.length + 1 < 2^32
  fine : Aligned out.secs.val
  enough : shards.val ≤ pd.shards.val.length
  wide : ∀ s ∈ pd.shards.val, s.sizes.val.length = pd.names.val.length ∧ s.aligns.val.length = pd.names.val.length
  powers : ∀ s ∈ pd.shards.val, ∀ a ∈ s.aligns.val, ∃ k, max a.val 1 = 2^k
  small : ∀ s ∈ out.secs.val, s.size.val ≤ most
  bound : most < 2^63
  fits : ∀ i < pd.names.val.length, ∀ regions : Array Region shards, OfShards pd.shards.val i regions → most + need regions.val 0 < 2^64
  covered : pd.frag_tables.val.length ≤ pd.deferred.val.length
  tabled : pd.frag_table_sections.val.length = pd.frag_tables.val.length
  /-- Every row of a table that is not left for later is inside its shard's region for the name of the table, unless a shard is too large. The function refuses that link. -/
  rows : (∀ sh < shards.val, ∀ s, pd.shards.val[sh]? = some s → ∀ z ∈ s.sizes.val, z.val < 2^32) → ∀ (t : Nat) (table : Slice MergeFrag), pd.frag_tables.val[t]? = some table → pd.deferred.val[t]? = some false → ∃ si k n, pd.frag_table_sections.val[t]? = some si ∧ MergeInputId.index si = ok k ∧
    pd.sec_ni.val[k.val]? = some n ∧ n.val < pd.names.val.length ∧ ∀ row ∈ table.val, row.shard.val < shards.val ∧ ∀ s z, pd.shards.val[row.shard.val]? = some s →
      s.sizes.val[n.val]? = some z → row.out_off.val < z.val

/-- The rows of a table with the bases of its shards. -/
def Based {shards : Std.Usize} (bases : Array Std.U64 shards) (old new : List MergeFrag) : Prop :=
  new.length = old.length ∧ ∀ (k : Nat) (row : MergeFrag), old[k]? = some row → ∃ row' b, new[k]? = some row' ∧ bases.val[row.shard.val]? = some b ∧
    row'.in_off = row.in_off ∧ row'.len = row.len ∧ row'.out_off.val = row.out_off.val + b.val

/-- What `finish_merge_dedup` leaves: name `n` is in section `osec[n]`, where its shards have these regions from `first n` to `size n`. -/
structure Whole {offsets shards : Std.Usize} (pd : bald_layout_bin_merge_dedup.PreDedupN offsets) (old new : List OutputSection) (maps : List bald_layout_merge_types.FragMap)
    (osec : List OutputSectionId) (regions : Nat → Array Region shards) (bases : Nat → Array Std.U64 shards) (first size : Nat → Nat) : Prop where
  count : osec.length = pd.names.val.length
  apart : ∀ (i j : Nat) (a b : OutputSectionId), osec[i]? = some a → osec[j]? = some b → a.val = b.val → i = j
  /-- The section has the name, at least the alignment, and is loaded if an input is. -/
  found : ∀ (i : Nat) (n : Slice Std.U8), pd.names.val[i]? = some n → ∃ o s m a, osec[i]? = some o ∧ new[o.val]? = some s ∧ s.name = n ∧ pd.name_meta.val[i]? = some m ∧
    pd.name_align.val[i]? = some a ∧ a.val ≤ s.align.val ∧ (m.flags.val.testBit 1 = true → s.flags.val.testBit 1 = true) ∧ size i ≤ s.size.val
  fine : Aligned new
  laid : ∀ i < osec.length, OfShards pd.shards.val i (regions i) ∧ Laid (regions i).val (first i) (bases i).val shards.val (size i) ∧ size i < 2^32
  /-- The sections that were there keep their place, name and type. -/
  kept : ∀ (x : Nat) (s : OutputSection), old[x]? = some s → ∃ t, new[x]? = some t ∧ t.name = s.name ∧ t.sh_type = s.sh_type ∧ s.align.val ≤ t.align.val
  /-- Every merged input is in the section of its name, with the rows of its table unless that is left for later. -/
  rows : ∀ (i : Nat) (m : bald_layout_merge_types.FragMap), maps[i]? = some m → ∃ n o t late, pd.sec_ni.val[i]? = some n ∧ osec[n.val]? = some o ∧ m.1 = o ∧
    pd.frag_table_of.val[i]? = some t ∧ pd.deferred.val[t.val]? = some late ∧ (late = false → ∃ table si k n' new', pd.frag_tables.val[t.val]? = some table ∧ pd.frag_table_sections.val[t.val]? = some si ∧ MergeInputId.index si = ok k ∧
    pd.sec_ni.val[k.val]? = some n' ∧ m.2.1 = some new' ∧ Based (bases n'.val) table.val new'.val)

/-- Every merged input has a name, a representative with the same name, and a table with rows, unless a shard is too large. The function refuses that link. -/
structure Routes {offsets : Std.Usize} (shards : Std.Usize) (pd : bald_layout_bin_merge_dedup.PreDedupN offsets) (inputs : Nat) : Prop where
  each : pd.sec_ni.val.length = inputs
  known : ∀ n ∈ pd.sec_ni.val, n.val < pd.names.val.length
  /-- An input and its representative have the same name, and the table of the input has rows, or is left for later. -/
  count : pd.representatives.val.length = inputs
  same : ∀ (i : Nat) (r : MergeInputId), pd.representatives.val[i]? = some r → ∃ k n, MergeInputId.index r = ok k ∧ pd.sec_ni.val[i]? = some n ∧ pd.sec_ni.val[k.val]? = some n
  table : (∀ sh < shards.val, ∀ s, pd.shards.val[sh]? = some s → ∀ z ∈ s.sizes.val, z.val < 2^32) → ∀ i < inputs, ∃ t table, pd.frag_table_of.val[i]? = some t ∧ pd.frag_tables.val[t.val]? = some table ∧ (pd.deferred.val[t.val]? = some false → table.val ≠ [])

/-- What it needs to return. The parts that are not translated return too. -/
structure Ready {offsets : Std.Usize} (shards : Std.Usize) (par : bald_par.Par) (pd : bald_layout_bin_merge_dedup.PreDedupN offsets) (context : MergeDedupContext (σ := σ))
    (placements : Slice (Slice bald_layout_placement.Placement)) : Prop where
  parts : offsets.val = shards.val + 1
  large : Ends (oversized (alloc.vec.Vec.deref pd.shards)) fun r => ∀ n, r = some n → n.val < pd.names.val.length
  refuse : ∀ what n, Returns (too_large what n)
  script : Returns (follows_default context.script)
  entry : ∀ s ∈ context.merge_inputs.val, Returns (entry_size context.files s)
  writes : ∀ (osec : Slice OutputSectionId) (places : ShardPlaces shards) (sections : Slice OutputSection), osec.val.length = pd.names.val.length → (∀ o ∈ osec.val, o.val < sections.val.length ∧ Returns (places.bases o)) →
    Returns (plan_writes par pd.shards osec places sections)
  routes : Routes shards pd context.merge_inputs.val.length
  listed : Listed context.merge_inputs.val placements.val
  offsets_ : ∀ file ∈ placements.val, ∀ p ∈ file.val, p.offset.val < 2^63

theorem finish_ends {T : OutSecs → Prop} {shards offsets : Std.Usize} (par : bald_par.Par) (pd : bald_layout_bin_merge_dedup.PreDedupN offsets)
    (context : MergeDedupContext (σ := σ)) (out : OutSecs) (placements : Slice (Slice bald_layout_placement.Placement)) {most : Nat}
    (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := σ))) (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := σ)))
    -- Only RISC-V has contents to take out of `.sdata`.
    (still : ∀ osec sections, Ends (take_small_data context.files context.naming osec sections) fun r => r = (none,sections))
    (handed : Handed T shards pd out most) (ready : Ready shards par pd context placements) :
    Ends (finish_merge_dedup shards par pd context out placements) fun r => ∀ merge many plan, r.1 = .Ok (merge,many,plan) →
      merge.inputs = context.merge_inputs ∧ merge.maps.val.length = context.merge_inputs.val.length ∧
      ∃ osec regions bases first size, Whole pd out.secs.val r.2.2.1.secs.val merge.maps.val osec (shards := shards) regions bases first size := by
  have each := ready.routes.each
  unfold finish_merge_dedup
  obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize shards 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; have := ready.parts; have := offsets.hBounds; scalar_tac)
  have sure : massert (offsets = z) = ok () := by
    have : offsets = z := UScalar.eq_of_val_eq (by rw [sum]; exact ready.parts)
    simp [massert,this]
  simp only [run,wraps,lift,bind_ok,sure]
  refine Ends.step (mid := fun r => ∀ n, r = some n → n.val < pd.names.val.length) ?_ fun large low => ?_
  · split
    · exact ready.large
    · exact Ends.ret fun _ no => by cases no
  cases large with
  | some n => exact (got_returns (low n rfl)).step fun _ _ => (ready.refuse _ _).step fun _ _ => Ends.ret fun _ _ _ no => by cases no
  | none =>
  dsimp only
  refine ready.script.step fun by_default _ => ?_
  have named_ := name_sections_ends pd.names.deref pd.name_meta.deref pd.name_align.deref by_default out plain default_
    (by simpa only [bare] using handed.metadata) (by simpa only [bare] using handed.aligns) handed.table (by have := handed.room; rw [bare]; omega)
    (by simpa only [bare] using handed.nodes) (by simpa only [bare] using handed.pow) handed.fine
  refine Ends.step named_ fun w ⟨count,grown,fine,few,named_⟩ => ?_
  obtain ⟨osec,out1⟩ := w
  dsimp only [uncurry] at count grown fine few named_ ⊢
  simp only [bare] at count few named_
  -- The sections of the names, before the shards get their room.
  have osec_ (i : Nat) (o : OutputSectionId) (io : osec.val[i]? = some o) : ∃ n s, pd.names.val[i]? = some n ∧ out1.secs.val[o.val]? = some s ∧ s.name = n := by
    have lt : i < pd.names.val.length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp io).1
    obtain ⟨o',s,_,_,h1,h2,h3,_⟩ := named_ i _ (List.getElem?_eq_getElem lt)
    rw [io] at h1
    cases h1
    exact ⟨_,s,List.getElem?_eq_getElem lt,h2,h3⟩
  have within : ∀ o ∈ osec.val, o.val < out1.secs.val.length := fun o mo => by
    obtain ⟨i,io⟩ := List.mem_iff_getElem?.mp mo
    obtain ⟨_,_,_,h,_⟩ := osec_ i o io
    exact (List.getElem?_eq_some_iff.mp h).1
  refine Ends.step (mid := fun v => v.val.length = pd.names.val.length) ?_ fun sizes sizes_ => ?_
  · obtain ⟨v,run,_,size⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption (core.clone.CloneTuple2 core.clone.CloneU64 core.clone.CloneU64)) none (alloc.vec.Vec.len pd.names) rfl)
    exact ⟨v,run,by simpa using size⟩
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry]
  have fills := input_sections_returns context.files (alloc.vec.Vec.deref context.merge_inputs) (alloc.vec.Vec.deref pd.sec_ni) (alloc.vec.Vec.deref osec) sizes.slice
    (by rw [bare,bare,each]) (by rw [bare,bare,count]; exact ready.routes.known) (by rw [bare,count]; exact sizes_) (by rw [bare]; exact ready.entry)
  refine (Returns.of fills).step fun w routed => ?_
  have filled := gives_of_ends fills w routed
  obtain ⟨many_,routed⟩ := input_sections_gives _ _ _ _ _ w routed
  obtain ⟨sec_out,sizes1⟩ := w
  dsimp only at many_ routed filled ⊢
  refine (store_entry_sizes_returns _ _ _ (by rw [bare] at filled; rw [bare,bare]; show osec.val.length ≤ sizes1.val.length; exact Nat.le_of_eq filled.symm) (by rw [bare]; exact within)).step fun s1 sized => ?_
  have sized : Sized out1.secs.val s1.val := store_entry_sizes_gives _ _ _ s1 sized
  refine Ends.step (still _ _) fun w small => ?_
  subst small
  dsimp only [uncurry]
  have apart : ∀ (i j : Nat) (a b : OutputSectionId), osec.val[i]? = some a → osec.val[j]? = some b → a.val = b.val → i = j := fun i j a b ia jb eq => by
    obtain ⟨n,s,h1,h2,h3⟩ := osec_ i a ia
    obtain ⟨m,t,g1,g2,g3⟩ := osec_ j b jb
    rw [← eq,h2] at g2
    cases g2
    refine (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h1).1 handed.differ).mp ?_
    rw [h1,g1,← h3,← g3]
  have len1 : s1.val.length = out1.secs.val.length := sized.length
  have few1 : s1.val.length < 2^32 := by have := handed.room; omega
  have inside : ∀ o ∈ osec.val, o.val < s1.val.length := fun o mo => by
    obtain ⟨i,io⟩ := List.mem_iff_getElem?.mp mo
    obtain ⟨_,_,_,h,_⟩ := osec_ i o io
    rw [len1]
    exact (List.getElem?_eq_some_iff.mp h).1
  have low (x : Nat) (s : OutputSection) (hx : s1.val[x]? = some s) : s.size.val ≤ most := by
    obtain ⟨u,hu,later,_⟩ := sized.kept x _ (List.getElem?_eq_getElem (by rw [← len1]; exact (List.getElem?_eq_some_iff.mp hx).1))
    rw [hx] at hu
    cases hu
    by_cases old : x < out.secs.val.length
    · obtain ⟨v,hv,l⟩ := grown.kept x _ (List.getElem?_eq_getElem old)
      have hu := List.getElem?_eq_getElem (l := out1.secs.val) (i := x) (by rw [← len1]; exact (List.getElem?_eq_some_iff.mp hx).1)
      rw [hu] at hv
      cases hv
      rw [later.size,l.size]
      exact handed.small _ (List.getElem_mem old)
    · have hu := List.getElem?_eq_getElem (l := out1.secs.val) (i := x) (by rw [← len1]; exact (List.getElem?_eq_some_iff.mp hx).1)
      rw [later.size,grown.empty x _ (Nat.not_lt.mp old) hu]
      exact Nat.zero_le _
  have placed := place_shards_sound pd.shards.deref osec.deref s1 (alloc.vec.Vec.new Tail) (by rw [bare]; exact handed.enough)
    (by have := handed.room; simp [alloc.vec.Vec.new]; scalar_tac) (by simpa using few1) (by rw [bare,count]; have := handed.room; omega)
    (by simpa [bare] using inside) (by simpa only [bare] using apart) (by simpa only [bare,count] using handed.wide) (by simpa only [bare] using handed.powers)
    (fun i o sec regions io hs of_ => by
      simp only [bare] at io of_
      have := handed.fits i (by rw [← count]; exact (List.getElem?_eq_some_iff.mp io).1) regions of_
      have := low o.val sec hs
      omega)
  refine (Returns.of placed).step fun w ran => ?_
  have placed := gives_of_ends placed w ran
  have refused := place_shards_refuses _ _ _ _ (by simpa using few1) (by rw [bare,count]; have := handed.room; omega)
    (by simpa [bare] using inside) (by simpa only [bare] using apart) w ran
  have behind_ := place_shards_behind pd.shards.deref osec.deref _ (by simpa using few1) (by rw [bare,count]; have := handed.room; omega)
    (by simpa [bare] using inside) (by simpa only [bare] using apart) w ran
  obtain ⟨answer,s2,behind⟩ := w
  cases answer with
  | Err e => exact (got_returns (refused e rfl)).step fun _ _ => (ready.refuse _ _).step fun _ _ => Ends.ret fun _ _ _ no => by cases no
  | Ok places =>
  obtain ⟨resized,tails⟩ := behind_ places rfl
  obtain ⟨named,placed⟩ := placed places rfl
  simp only [bare] at named placed tails
  have places_ (i : Nat) : ∃ (regions : Array Region shards) (bases : Array Std.U64 shards) (first size : Nat), ∀ o, osec.val[i]? = some o → ∃ (before : OutputSection) (z : Std.U64),
      s1.val[o.val]? = some before ∧ s2.val[o.val]? = some {before with size := z} ∧ z.val = size ∧ size < 2^32 ∧ OfShards pd.shards.val i regions ∧
        places.shard_base.val[i]? = some bases ∧ Laid regions.val first bases.val shards.val size := by
    cases io : osec.val[i]? with
    | none => exact ⟨Array.repeat shards (0#u64,0#u64),Array.repeat shards 0#u64,0,0,fun _ no => by cases no⟩
    | some o =>
      have lt := inside o (List.mem_of_getElem? io)
      obtain ⟨id,eq,at_⟩ := named i o io
      obtain ⟨regions,first,z,b,made,_,new_,b_,below,laid⟩ := placed o.val id _ at_ (List.getElem?_eq_getElem lt)
      refine ⟨regions,b,first,z.val,fun o' same => ?_⟩
      cases same
      exact ⟨_,z,List.getElem?_eq_getElem lt,new_,rfl,below,eq ▸ made,eq ▸ b_,laid⟩
  choose regions bases first size placed_ using places_
  dsimp only [uncurry]
  have small_ : ∀ s ∈ s1.val, s.size.val < 2^63 := fun s ms => by
      obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp ms
      have := low x s hx
      have := handed.bound
      omega
  have low_ : ∀ e ∈ (alloc.vec.Vec.deref behind).val, ∀ s, s2.val[e.1.val]? = some s → s.size.val < 2^32 := fun e me s hs => by
      rw [bare] at me
      obtain ⟨_,_,_,i,o,io,eq⟩ := tails.each e me
      obtain ⟨_,z,_,h2,h3,h4,_⟩ := placed_ i o io
      rw [← eq] at hs
      rw [show s2.val[o.val]? = _ from hs] at h2
      cases h2
      show z.val < _
      omega
  have moves := append_tails_moves behind.deref s2 placements (by simpa only [bare] using tails) (sized.aligned fine) small_ low_ resized.1 ready.offsets_
  refine (Returns.of moves).step fun w ran1 => ?_
  have moves := gives_of_ends moves w ran1
  have raised := append_tails_gives behind.deref s2 placements (by simpa only [bare] using tails) (sized.aligned fine) small_ low_ resized.1 w ran1
  obtain ⟨secs,places1⟩ := w
  dsimp only at raised moves ⊢
  -- Every table has the bases of the name of its section.
  have small (n : Nat) (o : OutputSectionId) (no : osec.val[n]? = some o) : ∀ b ∈ (bases n).val, b.val < 2^32 := by
    intro b mb
    obtain ⟨_,_,_,_,_,below,_,_,laid⟩ := placed_ n o no
    obtain ⟨sh,hsh⟩ := List.mem_iff_getElem?.mp mb
    have lt : sh < shards.val := by rw [← (bases n).property]; exact (List.getElem?_eq_some_iff.mp hsh).1
    obtain ⟨r,hr⟩ : ∃ r, (regions n).val[sh]? = some r := ⟨_,List.getElem?_eq_getElem (by rw [(regions n).property]; exact lt)⟩
    obtain ⟨b',h1,h2,h3⟩ := laid.each sh r lt hr
    rw [hsh] at h1
    cases h1
    rcases Nat.eq_zero_or_pos r.1.val with zero | some_
    · rw [h2 zero]; decide
    · have := (h3 some_).2.2
      omega
  have based (n : Nat) (o : OutputSectionId) (no : osec.val[n]? = some o) : ∃ bs, places.bases o = ok bs ∧ bs.val.map (·.val) = (bases n).val.map (·.val) := by
    obtain ⟨_,_,_,_,_,_,_,mine,_⟩ := placed_ n o no
    exact bases_ends places.name_of_output.deref places.shard_base.deref o n (by simpa only [bare] using named n o no) (bases n) (by simpa only [bare] using mine) (small n o no)
  refine (ready.writes _ _ _ (by rw [bare]; exact count) fun o mo => ?_).step fun r1 _ => ?_
  · rw [bare] at mo
    obtain ⟨n,no⟩ := List.mem_iff_getElem?.mp mo
    obtain ⟨bs,run,_⟩ := based n o no
    refine ⟨?_,bs,run⟩
    have a : secs.val.length = s2.val.length := raised.1
    have b : s2.val.length = s1.val.length := resized.1
    have := inside o mo
    rw [bare]
    show o.val < secs.val.length
    omega
  refine Returns.step (m := core.result.Result.Insts.CoreOpsTry.branch r1) (by cases r1 <;> exact ⟨_,rfl⟩) fun cf _ => ?_
  cases cf with
  | Break why =>
    refine Returns.step (by
        cases why with
        | Ok no => cases no
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
          exact Returns.of (p := fun _ => True) (Ends.step (mid := fun _ => True) ⟨_,rfl,trivial⟩ fun _ _ => Ends.ret trivial)) fun r2 back => Ends.ret fun merge many plan is => ?_
    obtain rfl : r2 = _ := is
    cases why with
    | Ok no => cases no
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at back
  | Continue val =>
  dsimp only
  have reads {n : Nat} {bs : Array Std.U32 shards} (same : bs.val.map (·.val) = (bases n).val.map (·.val)) {sh : Nat} (lt : sh < shards.val) :
      ∃ (b : Std.U32) (c : Std.U64), bs.val[sh]? = some b ∧ (bases n).val[sh]? = some c ∧ b.val = c.val := by
    have here := congrArg (·[sh]?) same
    simp only [List.getElem?_map,List.getElem?_eq_getElem (show sh < bs.val.length by rw [bs.property]; exact lt),
      List.getElem?_eq_getElem (show sh < (bases n).val.length by rw [(bases n).property]; exact lt),Option.map_some,Option.some.injEq] at here
    exact ⟨_,_,List.getElem?_eq_getElem _,List.getElem?_eq_getElem _,here⟩
  have where_ {k : Nat} {n : bald_layout_bin_merge_names.MergeNameId} (kn : pd.sec_ni.val[k]? = some n) : ∃ o, osec.val[n.val]? = some o ∧ sec_out.val[k]? = some o := by
    obtain ⟨n',o,h1,h2,h3⟩ := routed k (by rw [bare,← each]; exact (List.getElem?_eq_some_iff.mp kn).1)
    simp only [bare] at h1 h2
    rw [kn] at h1
    cases h1
    exact ⟨o,h2,h3⟩
  have tops : ∀ sh < shards.val, ∀ s, pd.shards.val[sh]? = some s → ∀ z ∈ s.sizes.val, z.val < 2^32 := by
    intro sh lt s hs z mz
    obtain ⟨n,hz⟩ := List.mem_iff_getElem?.mp mz
    have ln : n < osec.val.length := by
      rw [count,← (handed.wide s (List.mem_of_getElem? hs)).1]
      exact (List.getElem?_eq_some_iff.mp hz).1
    obtain ⟨_,_,_,_,_,below,of_,_,laid⟩ := placed_ n _ (List.getElem?_eq_getElem ln)
    obtain ⟨s',sz,al,h1,h2,_,h4⟩ := of_ sh lt
    rw [hs] at h1
    cases h1
    rw [hz] at h2
    cases h2
    rcases Nat.eq_zero_or_pos z.val with zero | some_
    · omega
    · obtain ⟨_,_,_,h⟩ := laid.each sh _ lt h4
      have := (h some_).2.2
      dsimp only at this
      omega
  have rows_ := handed.rows tops
  have table_sound := rebase_tables_sound par pd.frag_tables.slice pd.frag_table_sections.deref pd.deferred.deref sec_out.deref places
    (by rw [bare]; exact handed.tabled) (fun t table ht => by
      have inside_ := (List.getElem?_eq_some_iff.mp ht).1
      have low : t < pd.deferred.val.length := Nat.lt_of_lt_of_le inside_ handed.covered
      refine ⟨pd.deferred.val[t],by rw [bare]; exact List.getElem?_eq_getElem low,fun now => ?_⟩
      obtain ⟨si,k,n,h1,h2,h3,h4,h5⟩ := rows_ t table ht (by rw [← now]; exact List.getElem?_eq_getElem low)
      obtain ⟨o,h6,h7⟩ := where_ h3
      obtain ⟨bs,h8,h9⟩ := based n.val o h6
      refine ⟨si,k,o,bs,by rw [bare]; exact h1,h2,by rw [bare]; exact h7,h8,fun row mr => ?_⟩
      obtain ⟨lt,inside_⟩ := h5 row mr
      obtain ⟨b,c,hb,hc,eq⟩ := reads h9 lt
      refine ⟨b,hb,?_⟩
      obtain ⟨_,_,_,_,_,below,of_,_,laid⟩ := placed_ n.val o h6
      obtain ⟨s,sz,al,g1,g2,g3,g4⟩ := of_ row.shard.val lt
      have room := inside_ s sz g1 g2
      obtain ⟨c',e1,_,e2⟩ := laid.each row.shard.val _ lt g4
      rw [hc] at e1
      cases e1
      have := (e2 (by dsimp only; omega)).2.2
      dsimp only at this
      omega)
  obtain ⟨done_,ran2,len2,moved⟩ := table_sound
  refine Returns.step (by unfold rebased_tables; rw [ran2]; simp only [bind_ok]; exact ⟨_,rfl⟩) fun w moved_ => ?_
  have made : w.1.val = done_.val := by
    unfold rebased_tables at moved_
    rw [ran2,bind_ok] at moved_
    rw [← returned moved_]
    simp
  obtain ⟨tables1,back1⟩ := w
  dsimp only at made ⊢
  refine (finish_tables_returns _ _ _ _ _ _ (by rw [made,len2,bare]; exact handed.tabled) (by rw [made,len2,bare]; exact handed.covered)).step fun w wrapped => ?_
  have wrapped := finish_tables_gives _ _ _ _ _ _ (by rw [made,len2,bare]; exact handed.covered) w wrapped
  obtain ⟨all,tables2⟩ := w
  dsimp only at wrapped ⊢
  refine Returns.step (⟨(),by
    have : alloc.vec.Vec.len context.merge_inputs = alloc.vec.Vec.len pd.representatives := UScalar.eq_of_val_eq (by simpa using ready.routes.count.symm)
    simp [massert,this]⟩ : Returns _) fun _ _ => ?_
  refine (from_assigned_returns _ _ _ (ready.listed.moved moves) fun i lt => ?_).step fun merge assigned => Ends.ret fun merge' many plan is => ?_
  · obtain ⟨rep,hrep⟩ : ∃ rep, pd.representatives.val[i]? = some rep := ⟨_,List.getElem?_eq_getElem (by rw [ready.routes.count]; exact lt)⟩
    obtain ⟨k,n,h1,h2,h3⟩ := ready.routes.same i rep hrep
    obtain ⟨o,h4,h5⟩ := where_ h2
    obtain ⟨o',h6,h7⟩ := where_ h3
    rw [h4] at h6
    cases h6
    obtain ⟨t,table,g1,g2,g3⟩ := ready.routes.table tops i lt
    obtain ⟨new_,g4,late,marked,g5,g6⟩ := moved t.val table g2
    refine ⟨⟨rep,k,o,hrep,h1,h5,h7⟩,t,finished late new_,g1,by show all.val[t.val]? = _; rw [wrapped,made]; exact List.getElem?_zipWith_eq_some.mpr ⟨_,_,marked,g4,rfl⟩,fun rows is none_ => ?_⟩
    cases late with
    | true => cases is
    | false =>
      cases is
      refine g3 (by rw [← marked,bare]) ?_
      obtain ⟨_,_,_,_,_,_,_,_,len_,_⟩ := g6 rfl
      exact List.eq_nil_of_length_eq_zero (by rw [← len_,none_]; rfl)
  obtain ⟨inputs_,count_,maps_⟩ := from_assigned_gives _ _ _ merge assigned
  simp only [core.result.Result.Ok.injEq,Prod.mk.injEq] at is
  obtain ⟨rfl,-,-⟩ := is
  refine ⟨inputs_,count_,osec.val,regions,bases,first,size,count,apart,fun i n hn => ?_,fun t mt => ?_,fun i lt => ?_,fun x s hs => ?_,fun i m hm => ?_⟩
  · obtain ⟨o,s,m,a,h1,h2,h3,h4,h5,h6,h7⟩ := named_ i n hn
    obtain ⟨u,g1,g2,g3⟩ := sized.kept _ _ h2
    obtain ⟨before,z,e1,e2,e3,_⟩ := placed_ i o h1
    rw [g1] at e1
    cases e1
    obtain ⟨y,f1,f2⟩ := raised.2 _ _ e2
    exact ⟨o,_,m,a,h1,f1,g2.called.trans h3,h4,h5,by dsimp only; rw [g3]; exact h6,fun h => g2.loaded (h7 h),by rw [← e3]; exact f2⟩
  · obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp mt
    have hx : secs.val[x]? = some t := hx
    have lt : x < s2.val.length := by
      have : secs.val.length = s2.val.length := raised.1
      rw [← this]; exact (List.getElem?_eq_some_iff.mp hx).1
    have lt1 : x < s1.val.length := by have : s2.val.length = s1.val.length := resized.1; omega
    obtain ⟨z,h1⟩ := resized.2 x _ (List.getElem?_eq_getElem lt1)
    obtain ⟨y,h2,_⟩ := raised.2 x _ h1
    rw [hx] at h2
    cases h2
    show ∃ k, s1.val[x].align.val = 2^k
    exact sized.aligned fine _ (List.getElem_mem lt1)
  · obtain ⟨_,_,_,_,_,below,of_,_,laid⟩ := placed_ i _ (List.getElem?_eq_getElem lt)
    exact ⟨of_,laid,below⟩
  · obtain ⟨t,h1,h2⟩ := grown.kept x s hs
    obtain ⟨u,h3,h4,_⟩ := sized.kept x t h1
    obtain ⟨z,h5⟩ := resized.2 x u h3
    obtain ⟨y,h6,h7⟩ := raised.2 x _ h5
    exact ⟨_,h6,h4.called.trans h2.called,h4.kind.trans h2.kind,Nat.le_trans h2.align h4.align⟩
  · obtain ⟨n0,eq,o,t,table,h1,h2,h3,h4,h5⟩ := maps_ i m hm
    subst eq
    dsimp only at h1 h2 h3
    have lt := (List.getElem?_eq_some_iff.mp h1).1
    rw [many_,bare] at lt
    obtain ⟨n,o',g1,g2,g3⟩ := routed _ (by rw [bare]; exact lt)
    simp only [bare] at g1 g2
    rw [h1] at g3
    cases g3
    rw [wrapped] at h3
    obtain ⟨late,new_,f2,at_,ready_⟩ := List.getElem?_zipWith_eq_some.mp h3
    rw [made] at at_
    rw [bare] at f2
    refine ⟨n,o,t,late,g1,g2,h4,h2,f2,fun now => ?_⟩
    subst now
    obtain ⟨is_,_⟩ := h5 new_ ready_.symm
    have inside_ : t.val < pd.frag_tables.val.length := by
      have : done_.val.length = pd.frag_tables.val.length := len2
      rw [← this]; exact (List.getElem?_eq_some_iff.mp at_).1
    have old_ := List.getElem?_eq_getElem inside_
    obtain ⟨new',f1,late,f4,_,f3⟩ := moved t.val _ old_
    rw [at_] at f1
    cases f1
    rw [bare,f2] at f4
    cases f4
    obtain ⟨si,k,o2,bs,k1,k2,k3,k4,k5,k6⟩ := f3 rfl
    obtain ⟨si',k',n',j1,j2,j3,j4,j5⟩ := rows_ t.val _ old_ f2
    rw [bare,j1] at k1
    cases k1
    rw [j2] at k2
    obtain rfl := returned k2
    obtain ⟨o3,q1,q2⟩ := where_ j3
    rw [bare,q2] at k3
    cases k3
    obtain ⟨bs',p1,p2⟩ := based n'.val _ q1
    rw [p1] at k4
    obtain rfl := returned k4
    refine ⟨_,si,k',n',new_,old_,j1,j2,j3,is_,k5,fun r row hr => ?_⟩
    obtain ⟨row',r1,r2⟩ := k6 r row hr
    obtain ⟨lt_,room_⟩ := j5 row (List.mem_of_getElem? hr)
    obtain ⟨b,c,hb,hc,eq⟩ := reads p2 lt_
    obtain ⟨_,_,_,_,_,below,of_,_,laid⟩ := placed_ n'.val _ q1
    obtain ⟨s,sz,al,w1,w2,w3,w4⟩ := of_ row.shard.val lt_
    have room := room_ s sz w1 w2
    obtain ⟨c',e1,_,e2⟩ := laid.each row.shard.val _ lt_ w4
    rw [hc] at e1
    cases e1
    have top := (e2 (by dsimp only; omega)).2.2
    dsimp only at top
    obtain ⟨x,run,i1,i2,_,i3⟩ := rebase_ends row bs' b hb (by omega)
    rw [run] at r2
    obtain rfl := returned r2
    exact ⟨x,c,r1,hc,i1,i2,by rw [i3,eq]⟩

#print axioms finish_ends
end bald_layout_bin_merge_finish
