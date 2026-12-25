import SortedLists
import LoopRounds
import ParLaws

/-! `scatter` puts each item at its slot in a stable sort by bucket. -/
open Aeneas Aeneas.Std Result bald_bucket_sort bald_par
namespace SortScatter
variable {T B F : Type}

/-- A bucket number converts to the same index each time. -/
def Into (inst : BucketId B) (index : B → Std.Usize) : Prop := ∀ b, inst.coreconvertIntoSelfUsizeInst.into b = ok (index b)

open Classical in
/-- A row writes its items to the slots that `advance` gives, and returns only if the writer takes all of them. -/
theorem place_run {inst : BucketId B} {index : B → Std.Usize} (into : Into inst index) (copy : core.marker.Copy T)
    (final : bald_parallel_write.SharedInit T) (part : Slice T) (ids : Slice B) :
    ∀ (xs : List T) (bs : List B) (i : Nat) (cursors : alloc.vec.Vec Std.Usize) (out : List Std.Usize) (last : Slice Std.Usize),
      part.val.drop i = xs → ids.val.drop i = bs → xs.length = bs.length → walk cursors.slice (bs.map index) = ok (out,last) →
      PositionedRow.place_loop inst copy ⟨⟨part,i⟩,⟨ids,i⟩⟩ final cursors =
        if ∀ p ∈ out.zip xs, final p.1 p.2 = true then ok ⟨last⟩ else fail .undef := by
  intro xs
  induction xs with
  | nil =>
    intro bs i cursors out last hx hb len run
    obtain rfl : bs = [] := by simpa using len.symm
    simp only [List.map_nil,walk,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    simp only [List.zip_nil_right,List.not_mem_nil,false_implies,implies_true,ite_true]
    refine LoopRounds.last ?_
    simp only [PositionedRow.place_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      LoopRounds.noItem part i hx,bind_ok,uncurry]
  | cons x xs ih =>
    intro bs i cursors out last hx hb len run
    obtain ⟨b,bs,rfl⟩ : ∃ b rest, bs = b :: rest := by cases bs with | nil => simp at len | cons b rest => exact ⟨b,rest,rfl⟩
    obtain ⟨nx,dx,_⟩ := LoopRounds.item part i x xs hx
    obtain ⟨nb,db,_⟩ := LoopRounds.item ids i b bs hb
    simp only [List.map_cons,walk] at run
    cases step : advance cursors.slice (index b) with
    | ret r =>
      obtain ⟨at_,next⟩ := r
      cases rest : walk next (bs.map index) with
      | ret r =>
        obtain ⟨more,end_⟩ := r
        simp only [step,rest,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        have later := ih bs (i+1) ⟨next⟩ more end_ dx db (by simpa using len) rest
        have body : PositionedRow.place_loop.body inst copy final ⟨⟨part,i⟩,⟨ids,i⟩⟩ cursors =
            if final at_ x = true then ok (.cont (⟨⟨part,i+1⟩,⟨ids,i+1⟩⟩,⟨next⟩)) else fail .undef := by
          simp only [PositionedRow.place_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
            nx,nb,bind_ok,uncurry,alloc.vec.Vec.deref_mut,lift,into b,step,bald_parallel_write.SharedInit.write]
          split <;> simp
        by_cases fits : final at_ x = true
        · rw [ite_eq_left fits] at body
          rw [PositionedRow.place_loop,LoopRounds.more body]
          refine later.trans ?_
          simp only [List.zip_cons_cons,List.mem_cons,forall_eq_or_imp,fits,true_and]
        · rw [ite_eq_right fits] at body
          rw [PositionedRow.place_loop,loop.eq_1,ite_eq_right fun all => fits (all (at_,x) (by simp))]
          simp [body]
      | vis e k => simp [step,rest] at run
      | div => simp [step,rest] at run
    | vis e k => simp [step] at run
    | div => simp [step] at run

/-- The closure gives each item its bucket, whatever the item's place. -/
def Buckets (fn : core.ops.function.Fn F (Std.Usize × T) B) (f : F) (items : List T) (of : T → B) : Prop :=
  ∀ i, ∀ x ∈ items, fn.call f (i,x) = ok (of x)

set_option linter.unusedSimpArgs false in
/-- Counting advances one cursor for each item. -/
theorem count_run {inst : BucketId B} {index : B → Std.Usize} (into : Into inst index) {fn : core.ops.function.Fn F (Std.Usize × T) B}
    {f : F} {of : T → B} (items : Slice T) (reads : Buckets fn f items.val of) (first : Std.Usize)
    (room : first.val + items.val.length ≤ Std.Usize.max) :
    ∀ (xs : List T) (i : Nat) (n : Std.Usize) (cursors : alloc.vec.Vec Std.Usize) (ids : alloc.vec.Vec B) (out : List Std.Usize) (last : Slice Std.Usize),
      items.val.drop i = xs → n.val = i → ids.val.length = i → walk cursors.slice (xs.map fun x => index (of x)) = ok (out,last) →
      ∃ all, Plan.count_loop inst fn ⟨⟨items,i⟩,n⟩ first f cursors ids = ok (⟨last⟩,all) ∧ all.val = ids.val ++ xs.map of := by
  intro xs
  induction xs with
  | nil =>
    intro i n cursors ids out last hx hn hl run
    simp only [List.map_nil,walk,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨ids,LoopRounds.last ?_,by simp⟩
    simp only [Plan.count_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem items i hx,bind_ok,uncurry]
  | cons x xs ih =>
    intro i n cursors ids out last hx hn hl run
    obtain ⟨nx,dx,mem⟩ := LoopRounds.item items i x xs hx
    have here : i < items.val.length := by
      by_contra no; rw [List.drop_eq_nil_of_le (by omega)] at hx; simp at hx
    simp only [List.map_cons,walk] at run
    cases step : advance cursors.slice (index (of x)) with
    | ret r =>
      obtain ⟨at_,next⟩ := r
      cases rest : walk next (xs.map fun x => index (of x)) with
      | ret r =>
        obtain ⟨more,end_⟩ := r
        simp only [step,rest,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        obtain ⟨n1,c1,_,v1⟩ := Straight.plusSize n 1#usize (by scalar_tac)
        obtain ⟨s1,c2,_,v2⟩ := Straight.plusSize first n (by omega)
        obtain ⟨ids1,push,iv⟩ := Straight.result (alloc.vec.Vec.push_spec ids (of x) (by scalar_tac))
        obtain ⟨all,ran,av⟩ := ih (i+1) n1 ⟨next⟩ ids1 more end_ dx (by rw [v1,hn]; rfl) (by rw [iv]; simp [hl]) rest
        refine ⟨all,?_,by rw [av,iv]; simp⟩
        rw [← ran]
        refine LoopRounds.more ?_
        simp only [Plan.count_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,nx,bind_ok,uncurry,c1,
          alloc.vec.Vec.deref_mut,lift]
        simp only [c2,bind_ok,reads _ x mem,into (of x),step,push]
        rfl
      | vis e k => simp [step,rest] at run
      | div => simp [step,rest] at run
    | vis e k => simp [step] at run
    | div => simp [step] at run

/-- What a row of the plan does with its chunk. -/
theorem row_run {inst : BucketId B} {index : B → Std.Usize} (into : Into inst index) (copy : core.marker.Copy T)
    (final : bald_parallel_write.SharedInit T) (part : Slice T) (row : Plan B) (len : part.val.length = row.ids.val.length)
    {out : List Std.Usize} {last : Slice Std.Usize} (run : walk row.cursors.slice (row.ids.val.map index) = ok (out,last)) :
    PositionedRow.place inst copy row part final =
      if ∀ p ∈ out.zip part.val, final p.1 p.2 = true then ok ({ row with cursors := ⟨last⟩ },final) else fail .undef := by
  have h := place_run into copy final part (alloc.vec.Vec.deref row.ids) part.val row.ids.val 0 row.cursors out last rfl
    (by simp [alloc.vec.Vec.deref]) len run
  simp only [PositionedRow.place,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok]
  refine (congrArg (· >>= _) h).trans ?_
  split <;> simp

theorem zip_flatten {α β : Type} : ∀ (xs : List (List α)) (ys : List (List β)), xs.map List.length = ys.map List.length →
    xs.flatten.zip ys.flatten = (List.zipWith List.zip xs ys).flatten
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons,List.cons.injEq] at h
    simp only [List.flatten_cons,List.zipWith_cons_cons]
    rw [List.zip_append h.1,zip_flatten xs ys h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem settled_ok {α : Type} {Fits : α → Prop} (h : ∃ a, Fits a) : ∃ a, settled Fits = ok a ∧ Fits a := by
  unfold settled
  rw [dite_eq_left h]
  exact ⟨_,rfl,h.choose_spec⟩

open Classical in
/-- After the join of all rows, each item is at its slot. -/
theorem place_ok {inst : BucketId B} {index : B → Std.Usize} (into : Into inst index) (copy : core.marker.Copy T) (par : Par)
    (items : Slice T) (chunk : Std.Usize) (pos : 0 < chunk.val) (g : T → Nat) (positioned : Slice (Plan B))
    (size : positioned.val.length = (pieces chunk.val items).length) (out : List (List Std.Usize)) (all : out.length = (pieces chunk.val items).length)
    (lens : ∀ p (h : p < (pieces chunk.val items).length), ((pieces chunk.val items)[p]).val.length = (positioned.val[p]'(by omega)).ids.val.length)
    (runs : ∀ p (h : p < (pieces chunk.val items).length), ∃ last, walk (positioned.val[p]'(by omega)).cursors.slice
      ((positioned.val[p]'(by omega)).ids.val.map index) = ok (out[p]'(by omega),last))
    (slots : nats out.flatten = (List.range items.val.length).map (slot (items.val.map g))) :
    ∃ r, place copy inst par items chunk positioned = ok r ∧ SortedLists.Placed g items.val r.1.val := by
  have outs : ∀ p (h : p < (pieces chunk.val items).length), (out[p]'(by omega)).length = ((pieces chunk.val items)[p]).val.length := by
    intro p h
    obtain ⟨last,run⟩ := runs p h
    rw [lens p h]
    have : ∀ (ids : List Std.Usize) (c : Slice Std.Usize) (o : List Std.Usize) (l : Slice Std.Usize), walk c ids = ok (o,l) → o.length = ids.length := by
      intro ids
      induction ids with
      | nil => intro c o l run; simp only [walk,ok.injEq,Prod.mk.injEq] at run; obtain ⟨rfl,_⟩ := run; rfl
      | cons id ids ih =>
        intro c o l run
        simp only [walk] at run
        cases a : advance c id with
        | ret r =>
          cases b : walk r.2 ids with
          | ret q =>
            simp only [a,b,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
            obtain ⟨rfl,_⟩ := run
            simp [ih _ _ _ b]
          | vis e k => simp [a,b,uncurry] at run
          | div => simp [a,b,uncurry] at run
        | vis e k => simp [a] at run
        | div => simp [a] at run
    have := this _ _ _ _ run
    simpa using this
  have shape : out.map List.length = ((pieces chunk.val items).map (·.val)).map List.length :=
    List.ext_getElem (by simp [all]) fun p h _ => by
      have : p < (pieces chunk.val items).length := by simpa [all] using h
      simpa using outs p this
  have pairs := zip_flatten out ((pieces chunk.val items).map (·.val)) shape
  rw [ParLaws.pieces_flatten chunk.val pos] at pairs
  have total : out.flatten.length = items.val.length := by
    simpa only [nats,List.length_map,List.length_range] using congrArg List.length slots
  -- An array has all writes exactly if each item is at its slot.
  have same (v : List T) : (∀ q ∈ out.flatten.zip items.val, v[q.1.val]? = some q.2) ↔
      ∀ k < items.val.length, v[slot (items.val.map g) k]? = items.val[k]? := by
    have at_ : ∀ k (h : k < items.val.length), (out.flatten[k]'(by omega)).val = slot (items.val.map g) k := by
      intro k h
      have := congrArg (fun l : List Nat => l[k]?) slots
      simp only [nats,List.getElem?_map,List.getElem?_range h,List.getElem?_eq_getElem (show k < out.flatten.length by omega),Option.map_some,
        Option.some.injEq] at this
      exact this
    constructor
    · intro h k hk
      have := h (out.flatten[k]'(by omega),items.val[k]) (by
        rw [List.mem_iff_getElem]; exact ⟨k,by simp only [List.length_zip,total]; omega,by simp only [List.getElem_zip]⟩)
      rw [← at_ k hk,List.getElem?_eq_getElem hk]; exact this
    · intro h q m
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
      have hk' : k < items.val.length := by simp only [List.length_zip,total] at hk; omega
      simp only [List.getElem_zip]
      rw [at_ k hk',h k hk',List.getElem?_eq_getElem hk']
  have part (v : List T) : (∀ q ∈ out.flatten.zip items.val, v[q.1.val]? = some q.2) ↔
      ∀ p (h : p < (pieces chunk.val items).length), ∀ q ∈ (out[p]'(by omega)).zip ((pieces chunk.val items)[p]).val, v[q.1.val]? = some q.2 := by
    rw [pairs]
    constructor
    · intro h p hp q m
      refine h q (List.mem_flatten.mpr ⟨_,?_,m⟩)
      rw [List.mem_iff_getElem]
      exact ⟨p,by simp [all]; exact hp,by simp⟩
    · intro h q m
      obtain ⟨l,ml,mq⟩ := List.mem_flatten.mp m
      obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp ml
      have hp' : p < (pieces chunk.val items).length := by simp only [List.length_zipWith,List.length_map] at hp; omega
      exact h p hp' q (by simpa using mq)
  obtain ⟨v,vl,vh⟩ := SortedLists.placeable g items.val
  unfold place
  choose lasts runs using runs
  obtain ⟨r,run,rl,_,rh⟩ := settled_ok (Fits := fun r : alloc.vec.Vec T × Positioned B =>
    r.1.val.length = items.val.length ∧ r.2.val.length = positioned.val.length ∧
      ∀ (p : Nat) (part : Slice T) (row : Plan B), (pieces chunk.val items)[p]? = some part → positioned.val[p]? = some row →
        ∃ after, r.2.val[p]? = some after ∧
          PositionedRow.place inst copy row part (fun slot x => @decide _ (Classical.propDecidable (r.1.val[slot.val]? = some x))) =
            ok (after, fun slot x => @decide _ (Classical.propDecidable (r.1.val[slot.val]? = some x)))) (by
    let rows := (List.finRange positioned.val.length).map fun p => { positioned.val[p] with cursors := ⟨lasts p.val (by omega)⟩ }
    have rlen : rows.length = positioned.val.length := by simp [rows]
    refine ⟨(alloc.vec.Vec.from v (by rw [vl]; exact items.property),.from rows (by rw [rlen]; exact positioned.property)),by simp [vl],by simp [rlen],?_⟩
    intro p a row ha hr
    obtain ⟨hp,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hq,rfl⟩ := List.getElem?_eq_some_iff.mp hr
    refine ⟨{ positioned.val[p] with cursors := ⟨lasts p hp⟩ },by simp [rows,hq],?_⟩
    rw [row_run into copy _ _ _ (lens p hp) (runs p hp),ite_eq_left]
    intro q m
    simpa using (part v).mp ((same v).mpr vh) p hp q m)
  refine ⟨r,run,rl,(same _).mp ((part _).mpr fun p hp q m => ?_)⟩
  obtain ⟨after,_,ran⟩ := rh p _ _ (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem (by omega))
  rw [row_run into copy _ _ _ (lens p hp) (runs p hp)] at ran
  split at ran
  · rename_i fits; simpa using fits q m
  · simp at ran

/-- The counts of a chunk. -/
theorem count_ok {inst : BucketId B} {index : B → Std.Usize} (into : Into inst index) {fn : core.ops.function.Fn F (Std.Usize × T) B}
    {f : F} {of : T → B} (part : Slice T) (reads : Buckets fn f part.val of) (first buckets : Std.Usize)
    (room : first.val + part.val.length ≤ Std.Usize.max) (small : ∀ x ∈ part.val, (index (of x)).val < buckets.val) :
    ∃ plan, Plan.count inst fn part first buckets f = ok plan ∧
      Counted buckets.val (part.val.map fun x => index (of x)) plan ∧ plan.ids.val = part.val.map of := by
  obtain ⟨zero,made,zv,zl⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize buckets rfl)
  have zeros : nats zero.slice.val = List.replicate buckets.val 0 := by
    change nats zero.val = _
    rw [zv]; simp [nats]
  obtain ⟨out,last,run,_,_,_⟩ := walk_exact (part.val.map fun x => index (of x)) zero.slice (by
      intro id m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact Nat.lt_of_lt_of_eq (small x mx) zl.symm) (fun b => by
      rw [zeros]
      have a := List.count_le_length (a := b) (l := nats (part.val.map fun x => index (of x)))
      have c : (List.replicate buckets.val 0).getD b 0 = 0 := by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl
      simp only [nats,List.length_map] at a
      rw [c]
      simp only [nats]
      omega)
  obtain ⟨all,ran,av⟩ := count_run into part reads first room part.val 0 0#usize zero (alloc.vec.Vec.new B) out last rfl rfl rfl run
  refine ⟨⟨⟨last⟩,all⟩,?_,⟨zero.slice,out,last,zeros,run,rfl⟩,by rw [av]; simp⟩
  simp only [Plan.count,made,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  exact (Straight.pass ran _).trans rfl

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `scatter` returns for any number of threads. It puts each item at its slot, and gives the start of each bucket. -/
theorem scatter_ok {σ : Type} [Foreign σ] {inst : BucketId B} {index : B → Std.Usize} (into : Into inst index) (copy : core.marker.Copy T)
    {fn : core.ops.function.Fn F (Std.Usize × T) B} {f : F} {of : T → B} (par : Par) (items : Slice T)
    (reads : Buckets fn f items.val of) (buckets : Std.Usize) (few : buckets.val < Std.Usize.max)
    (small : ∀ x ∈ items.val, (index (of x)).val < buckets.val)
    {threads : Std.Usize} (runs_ : rayon_core.current_num_threads = ok threads) (some_ : 0 < threads.val) (sane : threads.val * 4 ≤ Std.Usize.max) :
    ∃ v starts, scatter copy inst fn par items buckets f = ok (v,starts) ∧
      SortedLists.Placed (fun x => (index (of x)).val) items.val v.val ∧
      nats starts.val = (List.range (buckets.val+1)).map (below (items.val.map fun x => (index (of x)).val)) := by
  obtain ⟨four,m1,m2,fv⟩ := Straight.timesSize threads 4#usize sane
  obtain ⟨i3,dc,_⟩ := Straight.result (core.num.Usize.div_ceil.spec items.len four (by rw [fv]; simp; omega))
  let chunk := core.cmp.impls.OrdUsize.max i3 1#usize
  have pos : 0 < chunk.val := by simp only [chunk,core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
  have flat := ParLaws.pieces_flatten chunk.val pos items
  have bound : ∀ k (h : k < (pieces chunk.val items).length), k * chunk.val + ((pieces chunk.val items)[k]).val.length ≤ items.val.length := by
    intro k h
    have len := h
    rw [ParLaws.pieces_length] at len
    have : k * chunk.val < items.val.length := by
      have := Nat.div_mul_le_self (items.val.length + chunk.val - 1) chunk.val
      have := Nat.mul_le_mul_right chunk.val (Nat.succ_le_of_lt len)
      rw [Nat.succ_mul] at this
      omega
    simp only [pieces,List.getElem_map,List.getElem_range,Slice.from_val,List.length_take,List.length_drop]
    omega
  have count_ : (pieces chunk.val items).length ≤ items.val.length := by
    rcases Nat.eq_zero_or_pos (pieces chunk.val items).length with z | p
    · omega
    · have := bound _ (Nat.sub_lt p Nat.one_pos)
      have least := Nat.le_mul_of_pos_right ((pieces chunk.val items).length - 1) pos
      have ne : (pieces chunk.val items).length - 1 < (items.val.length + chunk.val - 1) / chunk.val := by
        rw [← ParLaws.pieces_length]; omega
      have := Nat.div_mul_le_self (items.val.length + chunk.val - 1) chunk.val
      have := Nat.mul_le_mul_right chunk.val (Nat.succ_le_of_lt ne)
      rw [Nat.succ_mul] at this
      omega
  have size := items.property
  obtain ⟨tagged,num,second,first_⟩ := ParLaws.numbered_ok (pieces chunk.val items) 0 (by omega)
  have entry : ∀ q ∈ tagged, q.1.val * chunk.val + q.2.val.length ≤ items.val.length ∧ q.2 ∈ pieces chunk.val items := by
    intro q m
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
    have hk' : k < (pieces chunk.val items).length := by rw [← second]; simpa using hk
    have a : tagged[k].2 = (pieces chunk.val items)[k] := by simp only [← second,List.getElem_map]
    have b : tagged[k].1.val = k := by
      have := congrArg (fun l : List Nat => l[k]?) first_
      simpa [hk,hk'] using this
    rw [a,b]
    exact ⟨bound k hk',List.getElem_mem _⟩
  have members : ∀ part ∈ pieces chunk.val items, ∀ x ∈ part.val, x ∈ items.val := fun part mp x mx => by
    rw [← flat]; exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨part,mp,rfl⟩,mx⟩
  obtain ⟨plans,ran,each_⟩ := ParLaws.each_ok
    ((scatter.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SlicePlan copy inst fn).call (chunk,buckets,f))
    (fun q plan => Counted buckets.val (q.2.val.map fun x => index (of x)) plan ∧ plan.ids.val = q.2.val.map of) tagged (by
      intro q m
      obtain ⟨room,mem⟩ := entry q m
      obtain ⟨start,t1,t2,tv⟩ := Straight.timesSize q.1 chunk (by omega)
      obtain ⟨plan,made,good⟩ := count_ok (fn := core.ops.function.FnShared fn) into q.2 (fun i x mx => reads i x (members _ mem x mx)) start buckets
        (by rw [tv]; omega) (fun x mx => small x (members _ mem x mx))
      refine ⟨plan,?_,good⟩
      change scatter.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SlicePlan.call copy inst fn (chunk,buckets,f) (q.1,q.2) = _
      simp only [scatter.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SlicePlan.call]
      first
        | exact (Straight.pass t1 _).trans made
        | exact (Straight.pass (congrArg ok t2) _).trans made)
  have len1 := each_.length_eq
  have len2 : tagged.length = (pieces chunk.val items).length := by rw [← second,List.length_map]
  obtain ⟨planned,collected,pv⟩ := ParLaws.collect_ok (ParLaws.gives_map
    (scatter.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SlicePlan copy inst fn) (chunk,buckets,f)
    (ParLaws.gives_enumerate (inst := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice T)
      (ParLaws.gives_chunks par items chunk) num) ran) (by omega)
  let rows : List (List Std.Usize) := (pieces chunk.val items).map fun s => s.val.map fun x => index (of x)
  have joined : rows.flatten = items.val.map fun x => index (of x) := by
    have := congrArg (List.map fun x => index (of x)) flat
    rw [List.map_flatten,List.map_map] at this
    exact this
  have keys : nats rows.flatten = items.val.map fun x => (index (of x)).val := by rw [joined,nats,List.map_map]; rfl
  have rl : rows.length = (pieces chunk.val items).length := List.length_map _
  have pl : planned.slice.val.length = rows.length := by rw [show planned.slice.val = plans from pv]; omega
  have each' : ∀ p (h : p < rows.length), Counted buckets.val rows[p] (planned.slice.val[p]'(by omega)) ∧
      (planned.slice.val[p]'(by omega)).ids.val = ((pieces chunk.val items)[p]'(by omega)).val.map of := by
    intro p h
    have here := (List.forall₂_iff_get.mp each_).2 p (by omega) (by omega)
    have a : (tagged[p]'(by omega)).2 = (pieces chunk.val items)[p]'(by omega) := by simp only [← second,List.getElem_map]
    have b : planned.slice.val[p]'(by omega) = plans[p]'(by omega) := by simp only [show planned.slice.val = plans from pv]
    simp only [List.get_eq_getElem,a] at here
    rw [b]
    simpa only [rows,List.getElem_map] using here
  obtain ⟨starts,placed,back,go,sv,same,out,all,ids,walks,slots⟩ := scatter_exact rows planned.slice buckets few
    (by rw [joined,List.length_map]; exact size) pl (by
      intro row mr id mi
      obtain ⟨part,mp,rfl⟩ := List.mem_map.mp mr
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
      exact small x (members part mp x mx)) (fun p h => (each' p h).1)
  rw [keys] at sv slots
  rw [joined,List.length_map] at slots
  have idv : ∀ p (h : p < (pieces chunk.val items).length), (placed.val[p]'(by omega)).ids.val = ((pieces chunk.val items)[p]).val.map of := by
    intro p h
    rw [ids p (by omega)]; exact (each' p (by omega)).2
  obtain ⟨r,put,good⟩ := place_ok into copy par items chunk pos (fun x => (index (of x)).val) placed (by omega) out (by omega)
    (fun p h => by rw [idv p h,List.length_map]) (fun p h => by
      obtain ⟨cursors,last,cv,run⟩ := walks p (by omega)
      refine ⟨last,?_⟩
      rw [idv p h,List.map_map,← run]
      congr 1
      · exact (Slice.ext _ _ cv).symm
      · simp only [rows,List.getElem_map]; rfl) slots
  refine ⟨r.1,starts,?_,good,sv⟩
  simp only [scatter,runs_,bind_ok]
  first | refine (Straight.pass m1 _).trans ?_ | refine (Straight.pass (congrArg ok m2) _).trans ?_
  refine (Straight.pass dc _).trans ?_
  refine (Straight.pass (show lift (core.cmp.impls.OrdUsize.max i3 1#usize) = ok chunk from rfl) _).trans ?_
  refine (Straight.pass (ParLaws.chunks_ok par items pos) _).trans ?_
  simp only [rayon.iter.IndexedParallelIterator.enumerate.default,rayon.iter.ParallelIterator.map.default,bind_ok]
  refine (Straight.pass collected _).trans ?_
  simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry]
  refine (Straight.pass go _).trans ?_
  refine (Straight.pass put _).trans ?_
  rfl

#print axioms scatter_ok
end SortScatter
