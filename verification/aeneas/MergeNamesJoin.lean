import MergeNamesRead
import MergeJoined

/-! The names of all chunks together, and with them the result of `merge_names`. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_names
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- No row loses its name or gets a smaller alignment. -/
def Keeps (before after : List Row) : Prop := ∀ (j : Nat) (k : Key) (a : Trait) (m : Nat), before[j]? = some (k,a,m) → ∃ a' m', after[j]? = some (k,a',m') ∧ a ≤ a'

theorem Keeps.refl (rows : List Row) : Keeps rows rows := fun _ _ a m h => ⟨a,m,h,le_refl _⟩

theorem Keeps.trans {a b c : List Row} (x : Keeps a b) (y : Keeps b c) : Keeps a c := by
  intro j k al m h
  obtain ⟨a1,m1,h1,l1⟩ := x j k al m h
  obtain ⟨a2,m2,h2,l2⟩ := y j k a1 m1 h1
  exact ⟨a2,m2,h2,l1.trans l2⟩

theorem next_item {T : Type} {it : alloc.vec.into_iter.IntoIter T} : Gives (alloc.vec.into_iter.IteratorIntoIter.next it) fun x =>
    (x.1 = none ∧ it.val = []) ∨ ∃ h t, it.val = h :: t ∧ x.1 = some h ∧ x.2.val = t := by
  intro x ran
  unfold alloc.vec.into_iter.IteratorIntoIter.next at ran
  split at ran
  · rename_i eq; rw [← same_value ran]; exact .inl ⟨rfl,eq⟩
  · rename_i h t eq; rw [← same_value ran]; exact .inr ⟨h,t,eq,rfl,by simp⟩

/-- Each name of a chunk has the number of a row with this name. -/
def Joined (chunk : List NameStats) (numbers : List MergeNameId) (rows : List Row) : Prop := numbers.length = chunk.length ∧
  ∀ (j : Nat) (s : NameStats), chunk[j]? = some s → ∃ ni a m, numbers[j]? = some ni ∧ rows[(ni : Std.U32).val]? = some (keyOf s,a,m) ∧ traitOf s ≤ a

theorem Joined.grows {chunk : List NameStats} {numbers : List MergeNameId} {rows rows' : List Row} (h : Joined chunk numbers rows) (keeps : Keeps rows rows') : Joined chunk numbers rows' := by
  refine ⟨h.1,fun j s at_ => ?_⟩
  obtain ⟨ni,a,m,h1,h2,h3⟩ := h.2 j s at_
  obtain ⟨a',m',h4,h5⟩ := keeps _ _ _ _ h2
  exact ⟨ni,a',m',h1,h4,h3.trans h5⟩

theorem Joined.more {chunk : List NameStats} {numbers : List MergeNameId} {rows : List Row} (h : Joined chunk numbers rows) {s : NameStats} {ni : MergeNameId} {a : Trait} {m : Nat}
    (row : rows[(ni : Std.U32).val]? = some (keyOf s,a,m)) (le : traitOf s ≤ a) : Joined (chunk ++ [s]) (numbers ++ [ni]) rows := by
  refine ⟨by simp [h.1],fun j x at_ => ?_⟩
  by_cases lt : j < chunk.length
  · rw [List.getElem?_append_left lt] at at_
    obtain ⟨ni',a',m',h1,h2,h3⟩ := h.2 j x at_
    exact ⟨ni',a',m',by rw [List.getElem?_append_left (by rw [h.1]; exact lt)]; exact h1,h2,h3⟩
  · have eq : j = chunk.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    subst eq
    simp at at_
    subst at_
    exact ⟨ni,a,m,by rw [← h.1]; simp,row,le⟩

theorem total_append (f : NameStats → Row) (a b : List NameStats) : total ((a ++ b).map f) = total (a.map f) + total (b.map f) := by simp [total]

/-- The state of the loop over the names of a chunk after `before`. -/
def NumbersState (g : NameGroups) (rows : List Row) (stats : List NameStats) (x : NameGroups × (alloc.vec.Vec MergeNameId) × (alloc.vec.into_iter.IntoIter NameStats))
    (before : List NameStats) (rows' : List Row) : Prop :=
  stats = before ++ x.2.2.val ∧ Grouped x.1 rows' ∧ Keeps rows rows' ∧ Joined before x.2.1.val rows' ∧ total rows' = total rows + total (before.map fragRow) ∧
    x.1.representative_bytes.val = g.representative_bytes.val + total (before.map byteRow) ∧ rows'.length ≤ rows.length + before.length ∧
    ∀ P : Key → Nat → Prop, Every P rows → Every P (before.map fragRow) → Every P rows'

/-- What the loop gives. -/
def NumbersEnd (g : NameGroups) (rows : List Row) (stats : List NameStats) (r : (alloc.vec.Vec (Slice Std.U8)) × (alloc.vec.Vec MergeMetadata) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool) × Std.U64 ×
    (std.collections.hash.map.HashMap (Std.U32 × (Slice Std.U8)) Std.Usize) × (alloc.vec.Vec MergeNameId)) : Prop :=
  ∃ rows', Grouped ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1⟩ rows' ∧ Keeps rows rows' ∧ Joined stats r.2.2.2.2.2.2.2.val rows' ∧
    total rows' = total rows + total (stats.map fragRow) ∧ r.2.2.2.2.2.1.val = g.representative_bytes.val + total (stats.map byteRow) ∧ rows'.length ≤ rows.length + stats.length ∧
      ∀ P : Key → Nat → Prop, Every P rows → Every P (stats.map fragRow) → Every P rows'

theorem numbers_step (g : NameGroups) (stats : alloc.vec.Vec NameStats) {rows : List Row} (few : rows.length + stats.val.length < 2^32)
    (frags : total rows + total (stats.val.map fragRow) ≤ Std.Usize.max) (bytes : g.representative_bytes.val + total (stats.val.map byteRow) < 2^64) :
    ∀ x, (∃ before rows', NumbersState g rows stats.val x before rows') → Gives (NameGroups.add_chunk_loop.body x.1 x.2.1 x.2.2) fun r =>
      match r with | cont y => ∃ before rows', NumbersState g rows stats.val y before rows' | done r => NumbersEnd g rows stats.val r := by
  rintro ⟨g1,numbers,rest⟩ ⟨before,rows1,cut,grouped,keeps,joined,f1,b1,l1,e1⟩
  dsimp only at cut grouped joined b1 ⊢
  unfold NameGroups.add_chunk_loop.body
  refine Gives.step fun x next => ?_
  have next := next_item x next
  obtain ⟨o,rest1⟩ := x
  dsimp only at next
  rcases next with ⟨rfl,end_⟩ | ⟨s,t,is,rfl,rest_⟩
  · rw [end_,List.append_nil] at cut
    refine Gives.ret (show NumbersEnd .. from ⟨rows1,?_,keeps,by rw [cut]; exact joined,by rw [cut]; exact f1,by rw [cut]; exact b1,by rw [cut]; exact l1,by rw [cut]; exact e1⟩)
    exact grouped
  · rw [is] at cut
    have f2 : total (stats.val.map fragRow) = total (before.map fragRow) + (s.frags.val + total (t.map fragRow)) := by rw [cut,total_append]; simp [total,fragRow]
    have b2 : total (stats.val.map byteRow) = total (before.map byteRow) + (s.bytes.val + total (t.map byteRow)) := by rw [cut,total_append]; simp [total,byteRow]
    have l2 : stats.val.length = before.length + (t.length + 1) := by rw [cut]; simp
    refine Gives.step fun added add => Gives.step fun numbers1 push => Gives.ret ?_
    obtain ⟨rows2,grouped2,adds,b3⟩ := group_add g1 s grouped (by omega) (by omega) (by omega) added add
    obtain ⟨a,m,row,le⟩ := adds.here
    have long := adds.long
    refine ⟨before ++ [s],rows2,by rw [cut,rest_]; simp,grouped2,keeps.trans adds.keeps,?_,?_,?_,by simp; omega,fun P all new => ?_⟩
    · rw [pushed _ push]; exact (joined.grows adds.keeps).more row le
    · rw [total_append]
      have := adds.total
      unfold total at f1 this ⊢
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fragRow]
      omega
    · rw [total_append]
      simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,byteRow] at b1 ⊢
      omega
    · rw [List.map_append] at new
      have here := new (fragRow s) (List.mem_append_right _ (List.mem_singleton_self _))
      exact adds.every P here.1 here.2 (e1 P all fun r mr => new r (List.mem_append_left _ mr))

/-- One chunk after the others. -/
theorem add_chunk_sound (g : NameGroups) (stats : alloc.vec.Vec NameStats) {rows : List Row} (h : Grouped g rows) (few : rows.length + stats.val.length < 2^32)
    (frags : total rows + total (stats.val.map fragRow) ≤ Std.Usize.max) (bytes : g.representative_bytes.val + total (stats.val.map byteRow) < 2^64) :
    Gives (NameGroups.add_chunk g stats) fun r => ∃ rows', Grouped r.2 rows' ∧ Keeps rows rows' ∧ Joined stats.val r.1.val rows' ∧
      total rows' = total rows + total (stats.val.map fragRow) ∧ r.2.representative_bytes.val = g.representative_bytes.val + total (stats.val.map byteRow) ∧
        rows'.length ≤ rows.length + stats.val.length ∧ ∀ P : Key → Nat → Prop, Every P rows → Every P (stats.val.map fragRow) → Every P rows' := by
  unfold NameGroups.add_chunk
  refine Gives.step fun it it_ => Gives.step fun r loop => ?_
  obtain rfl : stats = it := same_value it_
  unfold NameGroups.add_chunk_loop at loop
  have h := Gives.loops (post := NumbersEnd g rows stats.val) (fun x => ∃ before rows', NumbersState g rows stats.val x before rows') (by
    rintro ⟨a,b,c⟩ h r ran
    have := numbers_step g stats few frags bytes ⟨a,b,c⟩ h r ran
    cases r <;> exact this) ⟨[],rows,by simp,h,.refl _,⟨by simp [alloc.vec.Vec.with_capacity],fun j s at_ => by simp at at_⟩,by simp [total],by simp [total],by simp,fun _ all _ => all⟩ r loop
  exact Gives.ret h

/-- The same for the chunks of the link. -/
def JoinedAll (chunks : List (alloc.vec.Vec NameStats)) (remap : List (alloc.vec.Vec MergeNameId)) (rows : List Row) : Prop := remap.length = chunks.length ∧
  ∀ (i : Nat) (c : alloc.vec.Vec NameStats), chunks[i]? = some c → ∃ v, remap[i]? = some v ∧ Joined c.val v.val rows

theorem JoinedAll.more {chunks : List (alloc.vec.Vec NameStats)} {remap : List (alloc.vec.Vec MergeNameId)} {rows rows' : List Row} (h : JoinedAll chunks remap rows)
    (keeps : Keeps rows rows') {c : alloc.vec.Vec NameStats} {v : alloc.vec.Vec MergeNameId} (new : Joined c.val v.val rows') : JoinedAll (chunks ++ [c]) (remap ++ [v]) rows' := by
  refine ⟨by simp [h.1],fun i x at_ => ?_⟩
  by_cases lt : i < chunks.length
  · rw [List.getElem?_append_left lt] at at_
    obtain ⟨w,h1,h2⟩ := h.2 i x at_
    exact ⟨w,by rw [List.getElem?_append_left (by rw [h.1]; exact lt)]; exact h1,h2.grows keeps⟩
  · have eq : i = chunks.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    subst eq
    simp at at_
    subst at_
    exact ⟨v,by rw [← h.1]; simp,new⟩

theorem grand_append (f : NameStats → Row) (a b : List (alloc.vec.Vec NameStats)) : grand f (a ++ b) = grand f a + grand f b := by simp [grand]

/-- The state of the loop over the chunks after `before`. -/
def GroupsState (chunks : List (alloc.vec.Vec NameStats)) (x : NameGroups × (alloc.vec.Vec (alloc.vec.Vec MergeNameId)) × (alloc.vec.into_iter.IntoIter (alloc.vec.Vec NameStats)))
    (before : List (alloc.vec.Vec NameStats)) (rows : List Row) : Prop :=
  chunks = before ++ x.2.2.val ∧ Grouped x.1 rows ∧ JoinedAll before x.2.1.val rows ∧ total rows = grand fragRow before ∧
    x.1.representative_bytes.val = grand byteRow before ∧ rows.length ≤ (before.map (·.val.length)).sum ∧
    ∀ P : Key → Nat → Prop, (∀ c ∈ before, Every P (c.val.map fragRow)) → Every P rows

/-- What the loop gives. -/
def GroupsEnd (chunks : List (alloc.vec.Vec NameStats)) (r : (alloc.vec.Vec (Slice Std.U8)) × (alloc.vec.Vec MergeMetadata) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool) × Std.U64 ×
    (std.collections.hash.map.HashMap (Std.U32 × (Slice Std.U8)) Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec MergeNameId))) : Prop :=
  ∃ rows, Grouped ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1⟩ rows ∧ JoinedAll chunks r.2.2.2.2.2.2.2.val rows ∧
    total rows = grand fragRow chunks ∧ r.2.2.2.2.2.1.val = grand byteRow chunks ∧ rows.length ≤ (chunks.map (·.val.length)).sum ∧
    ∀ P : Key → Nat → Prop, (∀ c ∈ chunks, Every P (c.val.map fragRow)) → Every P rows

theorem groups_step (chunks : alloc.vec.Vec (alloc.vec.Vec NameStats)) (few : (chunks.val.map (·.val.length)).sum < 2^32) (frags : grand fragRow chunks.val ≤ Std.Usize.max)
    (bytes : grand byteRow chunks.val < 2^64) : ∀ x, (∃ before rows, GroupsState chunks.val x before rows) → Gives (join_chunks_loop.body x.1 x.2.1 x.2.2) fun r =>
      match r with | cont y => ∃ before rows, GroupsState chunks.val y before rows | done r => GroupsEnd chunks.val r := by
  rintro ⟨g1,remap,rest⟩ ⟨before,rows1,cut,grouped,joined,f1,b1,l1,e1⟩
  dsimp only at cut grouped joined b1 ⊢
  unfold join_chunks_loop.body
  refine Gives.step fun x next => ?_
  have next := next_item x next
  obtain ⟨o,rest1⟩ := x
  dsimp only at next
  rcases next with ⟨rfl,end_⟩ | ⟨c,t,is,rfl,rest_⟩
  · rw [end_,List.append_nil] at cut
    refine Gives.ret (show GroupsEnd .. from ⟨rows1,?_,by rw [cut]; exact joined,by rw [cut]; exact f1,by rw [cut]; exact b1,by rw [cut]; exact l1,by rw [cut]; exact e1⟩)
    exact grouped
  · rw [is] at cut
    have f2 : grand fragRow chunks.val = grand fragRow before + (total (c.val.map fragRow) + grand fragRow t) := by rw [cut,grand_append]; simp [grand]
    have b2 : grand byteRow chunks.val = grand byteRow before + (total (c.val.map byteRow) + grand byteRow t) := by rw [cut,grand_append]; simp [grand]
    have l2 : (chunks.val.map (·.val.length)).sum = (before.map (·.val.length)).sum + (c.val.length + (t.map (·.val.length)).sum) := by rw [cut]; simp
    refine Gives.step fun added add => Gives.step fun remap1 push => Gives.ret ?_
    obtain ⟨rows2,grouped2,keeps,joined2,f3,b3,l3,e3⟩ := add_chunk_sound g1 c grouped (by omega) (by omega) (by omega) added add
    refine ⟨before ++ [c],rows2,by rw [cut,rest_]; simp,grouped2,?_,?_,?_,by simp; omega,fun P all => e3 P (e1 P fun c mc => all c (List.mem_append_left _ mc)) (all c (List.mem_append_right _ (List.mem_singleton_self _)))⟩
    · rw [pushed _ push]; exact joined.more keeps joined2
    · rw [grand_append]; simp only [grand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at f1 ⊢; omega
    · rw [grand_append]; simp only [grand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b1 ⊢; omega

theorem join_chunks_sound (chunks : alloc.vec.Vec (alloc.vec.Vec NameStats)) (few : (chunks.val.map (·.val.length)).sum < 2^32) (frags : grand fragRow chunks.val ≤ Std.Usize.max)
    (bytes : grand byteRow chunks.val < 2^64) : Gives (join_chunks chunks) fun r => ∃ rows, Grouped r.1 rows ∧ JoinedAll chunks.val r.2.val rows ∧
      total rows = grand fragRow chunks.val ∧ r.1.representative_bytes.val = grand byteRow chunks.val ∧ rows.length ≤ (chunks.val.map (·.val.length)).sum ∧
        ∀ P : Key → Nat → Prop, (∀ c ∈ chunks.val, Every P (c.val.map fragRow)) → Every P rows := by
  unfold join_chunks
  refine Gives.step fun g0 g0_ => Gives.step fun it it_ => Gives.step fun r loop => ?_
  obtain rfl : chunks = it := same_value it_
  have empty : Grouped g0 [] ∧ g0.representative_bytes.val = 0 := by
    unfold NameGroups.Insts.CoreDefaultDefault.default NameIndex.Insts.CoreDefaultDefault.default at g0_
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,bind_ok] at g0_
    rw [← same_value g0_]
    exact ⟨⟨by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simpa using indexed_empty⟩,rfl⟩
  unfold join_chunks_loop at loop
  have h := Gives.loops (post := GroupsEnd chunks.val) (fun x => ∃ before rows, GroupsState chunks.val x before rows) (by
    rintro ⟨a,b,c⟩ h r ran
    have := groups_step chunks few frags bytes ⟨a,b,c⟩ h r ran
    cases r <;> exact this) ⟨[],[],by simp,empty.1,⟨by simp [alloc.vec.Vec.with_capacity],fun j s at_ => by simp at at_⟩,by simp [total,grand],by simp [grand,empty.2],by simp,fun _ _ r mr => by simp at mr⟩ r loop
  exact Gives.ret h

/-! ## `merge_names` -/

/-- What `merge_names` returns: a row for each name, and for each merge input the number of the row with its name. -/
structure Named (inp : NameInputs) (hs : List Header) (rows : List Row) (n : MergeNames) : Prop where
  size : hs.length = inp.merge_inputs.val.length
  reads : Reads inp 0 hs
  sec_align : n.sec_align.val = hs.map (·.align)
  merge_data : n.merge_data.val = hs.map (·.data)
  names : n.names.val = rows.map (·.1.2)
  meta_ : n.name_meta.val.map (·.mbind) = rows.map (·.1.1)
  name_align : n.name_align.val.map (·.val) = rows.map (·.2.1.align)
  flags : n.name_meta.val.map (·.flags.val) = rows.map (·.2.1.flags)
  /-- A name comes from a section, and its alignment is 1 or that of one. -/
  every : ∀ P : Key → Nat → Prop, (∀ h ∈ hs, P (keyOfH h) 1 ∧ P (keyOfH h) h.align.val) → Every P rows
  frags : n.representative_frags_by_name.val.map (·.val) = rows.map (·.2.2)
  alloc : n.name_alloc.val = rows.map (·.2.1.alloc)
  numbered : n.sec_ni.val.length = hs.length
  few : rows.length ≤ hs.length
  /-- No two rows have the same name. -/
  apart : (rows.map (·.1)).Nodup
  all_frags : total rows = tally (fragsOf inp) 0 hs
  all_bytes : n.representative_bytes.val = tally (bytesOf inp) 0 hs
  each : ∀ (j : Nat) (h : Header), hs[j]? = some h → ∃ ni a m, n.sec_ni.val[j]? = some ni ∧ rows[(ni : Std.U32).val]? = some (keyOfH h,a,m) ∧ traitOfH h ≤ a

theorem names_read (par : bald_par.Par) (storage files inputs naming reps fragments) (few : inputs.val.length < 2^32)
    (room : Room ⟨storage,files,inputs,naming,reps,fragments⟩ 0 inputs.val.length) :
    Gives (merge_names par storage files inputs naming reps fragments) fun r => ∀ n, r = .Ok n → ∃ hs rows, Named ⟨storage,files,inputs,naming,reps,fragments⟩ hs rows n := by
  unfold merge_names
  have filled {T : Type} {clone : core.clone.Clone T} {x : T} (same : clone.clone x = ok x) : Gives (alloc.vec.from_elem_global clone x (Slice.len inputs)) fun v => v.val.length = inputs.val.length := by
    intro v ran
    obtain ⟨v',made,_,is⟩ := Straight.result (alloc.vec.from_elem_global_spec clone x (Slice.len inputs) same)
    obtain rfl := same_value (made.symm.trans ran)
    simpa using is
  refine Gives.step fun aligns aligns_ => ?_
  simp only [lift,bind_ok]
  refine Gives.step fun data data_ => Gives.step fun locals locals_ => ?_
  have aligns_ := filled rfl aligns aligns_
  have data_ := filled rfl data data_
  have locals_ := filled rfl locals locals_
  refine Gives.step fun r ran => ?_
  obtain ⟨res,d,a,l⟩ := r
  cases res with
  | Err e =>
    refine Gives.step fun cf cf_ => ?_
    obtain rfl := same_value (show ok (.Break (.Err e)) = ok cf from cf_)
    intro r ran n no
    dsimp only at ran
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at ran
    obtain ⟨v,_,ran⟩ := bound ran
    rw [no] at ran
    cases same_value ran
  | Ok chunks =>
    obtain ⟨hs,size,read⟩ := read_all_go _ _ 0 _ _ _ (le_refl _) (data_.trans aligns_.symm) (locals_.trans aligns_.symm) (by rw [show aligns.val.length = _ from aligns_]; omega)
      (by rw [show aligns.val.length = _ from aligns_]; exact room) _ ran chunks rfl
    have size : hs.length = inputs.val.length := size.trans aligns_
    dsimp only at read
    obtain ⟨roomF,roomB⟩ := room hs (by omega) read.reads
    refine Gives.step fun cf cf_ => ?_
    obtain rfl := same_value (show ok (.Continue chunks) = ok cf from cf_)
    refine Gives.step fun joined join => ?_
    obtain ⟨g,remap⟩ := joined
    obtain ⟨rows,grouped,all,f1,b1,l1,e1⟩ := join_chunks_sound chunks (by have := read.few; omega) (by rw [read.frags]; exact roomF) (by rw [read.bytes]; exact roomB) _ join
    dsimp only at grouped all b1 ⊢
    refine Gives.step fun it it_ => Gives.step fun en en_ => Gives.step fun m m_ => Gives.step fun ids ids_ => Gives.ret fun n is => ⟨hs,rows,?_⟩
    obtain rfl := (show (⟨par,l⟩ : rayon.slice.Iter Std.U32) = it from same_value it_)
    obtain rfl := (show (⟨⟨par,l⟩⟩ : rayon.iter.enumerate.Enumerate (rayon.slice.Iter Std.U32)) = en from same_value en_)
    obtain rfl := (show (⟨⟨⟨par,l⟩⟩,remap⟩ : rayon.iter.map.Map _ _) = m from same_value m_)
    obtain ⟨count,each⟩ := bald_layout_bin_merge_dedup.enumerated _ _ par l ids_
    cases is
    refine ⟨size,read.reads,read.aligns_,read.data_,grouped.names,grouped.meta_,grouped.align,grouped.flags,fun P each => e1 P (read.every P each),grouped.frags,grouped.alloc,by have := read.long; rw [List.length_map] at this; dsimp only; omega,l1.trans read.few,grouped.index.apart,f1.trans read.frags,b1.trans read.bytes,fun j h at_ => ?_⟩
    obtain ⟨c,t,a1,m1,c_,t_,row,le⟩ := read.spread j h at_
    obtain ⟨w,w_,eq⟩ := map_at t_
    obtain ⟨k,ni,rfl,ni_,call⟩ := each j w w_
    obtain ⟨v,v_,_,named⟩ := all.2 _ c c_
    obtain ⟨s,s_,row_⟩ := map_at row
    obtain ⟨ni',a2,m2,h1,h2,h3⟩ := named t s s_
    obtain ⟨name_,al⟩ : keyOf s = keyOfH h ∧ traitOf s = a1 := by
      simp only [fragRow,Prod.mk.injEq] at row_
      exact ⟨row_.1,row_.2.1⟩
    -- The closure reads the number in the list of the chunk.
    have : ni = ni' := by
      have call := (show merge_names.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5U32MergeNameId.call remap (k,w) = ok ni from call)
      unfold merge_names.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5U32MergeNameId.call at call
      obtain ⟨q,q_,call⟩ := bound call
      obtain ⟨v',v'_,call⟩ := bound call
      obtain ⟨t',t'_,call⟩ := bound call
      have quot : q.val = k.val / 1024 := by
        obtain ⟨q',ran',is⟩ := UScalar.div_spec k (y := NAME_CHUNK) (by unfold NAME_CHUNK; decide)
        obtain rfl := same_value (q_.symm.trans ran')
        rw [is]; unfold NAME_CHUNK; rfl
      have v'_ := got v' v'_
      rw [quot,v_] at v'_
      obtain rfl := Option.some.inj v'_
      have call := got ni call
      rw [← same_value t'_,show (UScalar.cast .Usize w : Std.Usize).val = t by rw [bald_layout_bin_merge_dedup.small_size,eq],h1] at call
      exact (Option.some.inj call).symm
    subst this
    exact ⟨ni,a2,m2,ni_,by rw [← name_]; exact h2,le.trans (al ▸ h3)⟩

#print axioms add_chunk_sound
#print axioms join_chunks_sound
#print axioms names_read
end bald_layout_bin_merge_names
