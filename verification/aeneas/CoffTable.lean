import CoffWalk

/-! What is changed after the loop, and what Bald's table then has at each index. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open core.iter.traits.iterator (Iterator.Yields)
open LinkBytes (bytes)
open CoffRecords CoffSymbols CoffDeclare CoffComdats CoffLoop CoffWalk
namespace CoffTable
set_option linter.unusedSimpArgs false

/-- The table has these `n` symbols. -/
structure Reads (s : symbols.Symbols) (n : Nat) (g : Nat → bald_coff_types.Symbol) : Prop where
  len : ∃ l, symbols.Symbols.len s = ok l ∧ l.val = n
  at_ : ∀ i : Std.Usize, i.val < n → symbols.Symbols.at s i = ok (g i.val)

theorem changed (v : alloc.vec.Vec bald_coff_types.Symbol) {s : symbols.Symbols} (is : s.table = .Changed v) {n : Nat} (len : v.val.length = n)
    {g : Nat → bald_coff_types.Symbol} (at_ : ∀ i < n, v.val[i]? = some (g i)) : Reads s n g := by
  refine ⟨⟨v.len,by simp [symbols.Symbols.len,is],by simpa using len⟩,fun i lt => ?_⟩
  obtain ⟨x,run,xv⟩ := Straight.result (Slice.index_usize_spec v.slice i (show i.val < v.val.length by rw [len]; exact lt))
  have : x = g i.val := by
    have := at_ i.val lt
    rw [List.getElem?_eq_getElem (by omega)] at this
    rw [xv]; exact Option.some.inj this
  unfold symbols.Symbols.at
  rw [is,← this]
  exact run

theorem mapped {I T F U : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) (fn : core.ops.function.FnMut F T U)
    (f : F) (g : T → U) (call : ∀ x ∈ xs, fn.call_mut f x = ok (g x,f)) :
    (core.iter.traits.iterator.IteratorMap it fn).Yields ⟨i,f⟩ (xs.map g) := by
  induction h with
  | @nil s t stop => exact .nil (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,stop])
  | @cons s t x xs step _ ih =>
    refine .cons (t := ⟨t,f⟩) ?_ (ih fun y hy => call y (List.mem_cons_of_mem _ hy))
    simp [core.iter.adapters.map.Map.next,step,call x (List.mem_cons_self ..)]

/-- To change one, Bald first decodes all. -/
theorem change_exact {s : symbols.Symbols} {n : Nat} {g : Nat → bald_coff_types.Symbol} (r : Reads s n g) (top : n ≤ Std.Usize.max) :
    ∃ v back_, symbols.Symbols.change s = ok (v,back_) ∧ v.val.length = n ∧ (∀ i < n, v.val[i]? = some (g i)) ∧ ∀ w, (back_ w).table = .Changed w ∧ (back_ w).index = none := by
  obtain ⟨l,len,lv⟩ := r.len
  unfold symbols.Symbols.change
  cases kind : s.table with
  | File f =>
    obtain ⟨xs,yields,are⟩ := Iterator.Yields.range 0#usize l
    have at' : ∀ i : Std.Usize, i.val < n → symbols.Symbols.at ⟨s.table,none,none⟩ i = ok (g i.val) := fun i lt => r.at_ i lt
    have len' : symbols.Symbols.len ⟨s.table,none,none⟩ = ok l := len
    have all : ∀ x ∈ xs, x.val < n := by
      intro x hx
      have : x.val ∈ xs.map UScalar.val := List.mem_map_of_mem hx
      rw [are] at this
      simp at this; omega
    have mapped_ := mapped yields symbols.Symbols.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeSymbol ⟨s.table,none,none⟩ (fun i => g i.val) (fun x hx => by
      simp only [symbols.Symbols.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeSymbol.call_mut,at' x (all x hx),bind_ok,bind_tc_ok])
    have are' : xs.map (fun i => g i.val) = (List.range' 0 n).map g := by
      have := congrArg (List.map g) are
      rw [List.map_map] at this
      rw [← lv]
      exact this
    rw [are'] at mapped_
    obtain ⟨v,run,vv⟩ := mapped_.collect (by simp; exact top)
    refine ⟨v,fun w => ⟨.Changed w,none,none⟩,?_,by rw [vv]; simp,fun i lt => ?_,fun _ => ⟨rfl,rfl⟩⟩
    · rw [kind] at len' run
      simp only [bald_par.Once.Insts.CoreDefaultDefault.default,symbols.Symbols.iter,len',core.iter.traits.iterator.Iterator.map.default,run,bind_ok,bind_tc_ok]
    · rw [vv,List.getElem?_map,List.getElem?_range' (by omega)]; simp
  | Changed v =>
    refine ⟨v,_,by simp only [bald_par.Once.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok]; rfl,?_,fun i lt => ?_,fun _ => ⟨rfl,rfl⟩⟩
    · rw [← lv]
      unfold symbols.Symbols.len at len
      rw [kind] at len
      have : v.len = l := by simpa using len
      rw [← this]; simp
    · have lt' : i < v.val.length := by
        have : v.len = l := by unfold symbols.Symbols.len at len; rw [kind] at len; simpa using len
        have : v.len.val = l.val := by rw [this]
        simp at this; omega
      have small : i < 2^UScalarTy.Usize.numBits := by scalar_tac
      have got := r.at_ (Usize.ofNatCore i small) (by simpa using lt)
      unfold symbols.Symbols.at at got
      rw [kind] at got
      obtain ⟨x,run,xv⟩ := Straight.result (Slice.index_usize_spec v.slice (Usize.ofNatCore i small) (show i < v.val.length from lt'))
      have same : x = g i := by
        have : ok x = ok (g (Usize.ofNatCore i small).val) := run.symm.trans got
        simpa using this
      rw [← same,xv,List.getElem?_eq_getElem lt']
      rfl

/-- The symbols after some of them were replaced. -/
def put (g : Nat → bald_coff_types.Symbol) (ds : List (Std.Usize × bald_coff_types.Symbol)) : Nat → bald_coff_types.Symbol :=
  ds.foldl (fun g d k => if k = d.1.val then d.2 else g k) g

theorem put_other : ∀ (ds : List (Std.Usize × bald_coff_types.Symbol)) (g : Nat → bald_coff_types.Symbol) (k : Nat), (∀ d ∈ ds, d.1.val ≠ k) → put g ds k = g k
  | [], _, _, _ => rfl
  | d :: ds, g, k, none_ => by
    show put _ ds k = g k
    rw [put_other ds _ k fun x hx => none_ x (List.mem_cons_of_mem _ hx)]
    exact ite_eq_right fun e => none_ d (List.mem_cons_self ..) e.symm

theorem patched {n : Nat} (top : n ≤ Std.Usize.max) : ∀ (ds : List (Std.Usize × bald_coff_types.Symbol)) (it : alloc.vec.into_iter.IntoIter (Std.Usize × bald_coff_types.Symbol))
    (s : symbols.Symbols) (g : Nat → bald_coff_types.Symbol), (core.iter.traits.iterator.IteratorVecIntoIter _).Yields it ds → Reads s n g → (∀ d ∈ ds, d.1.val < n) →
    ∃ t : symbols.Symbols, ParsedHeaders.decode_symbols_loop0_loop0 it s = ok (t.table,t.index,t.comdats) ∧ Reads t n (put g ds) ∧ (ds = [] → t = s) ∧ (ds ≠ [] → t.index = none)
  | [], it, s, g, all, r, _ => by
    cases all with
    | @nil _ t stop =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,t) := stop
    refine ⟨s,?_,r,fun _ => rfl,fun no => absurd rfl no⟩
    unfold ParsedHeaders.decode_symbols_loop0_loop0
    refine LoopRounds.last ?_
    simp only [ParsedHeaders.decode_symbols_loop0_loop0.body,stop,bind_ok,bind_tc_ok,uncurry_apply_pair]
  | d :: ds, it, s, g, all, r, inside => by
    cases all with
    | @cons _ t _ _ step rest =>
    have step : alloc.vec.into_iter.IteratorIntoIter.next it = ok (some d,t) := step
    obtain ⟨v,back_,run,len,at_,table⟩ := change_exact r top
    have lt := inside d (List.mem_cons_self ..)
    obtain ⟨⟨x,back'⟩,found,_,same⟩ : ∃ r : bald_coff_types.Symbol × (bald_coff_types.Symbol → alloc.vec.Vec bald_coff_types.Symbol),
        alloc.vec.Vec.index_mut_usize v d.1 = ok r ∧ r.1 = v.val[d.1.val]'(by rw [len]; exact lt) ∧ r.2 = v.set d.1 := by
      obtain ⟨r,run,is⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v d.1 (show d.1.val < v.val.length by rw [len]; exact lt))
      exact ⟨r,run,is⟩
    dsimp only at same
    subst same
    have wv : (v.set d.1 d.2).val = v.val.set d.1.val d.2 := by simp
    have next : Reads (back_ (v.set d.1 d.2)) n (fun k => if k = d.1.val then d.2 else g k) := by
      refine changed _ (table _).1 ?_ fun i hi => ?_
      · rw [wv,List.length_set,len]
      · rw [wv,List.getElem?_set]
        by_cases here : d.1.val = i
        · rw [ite_eq_left here,ite_eq_left (by omega),ite_eq_left here.symm]
        · rw [ite_eq_right here,ite_eq_right fun e => here e.symm]; exact at_ i hi
    obtain ⟨u,run',ru,none_,some_⟩ := patched top ds t _ _ rest next fun x hx => inside x (List.mem_cons_of_mem _ hx)
    refine ⟨u,?_,ru,fun e => (List.cons_ne_nil _ _ e).elim,fun _ => ?_⟩
    rotate_left
    · rcases ds with _ | ⟨e,ds⟩
      · rw [none_ rfl]; exact (table _).2
      · exact some_ (by simp)
    rw [← run']
    unfold ParsedHeaders.decode_symbols_loop0_loop0
    refine LoopRounds.more ?_
    obtain ⟨a,b⟩ := d
    simp only [ParsedHeaders.decode_symbols_loop0_loop0.body,step,run,alloc.vec.Vec.index_mut_slice_index,found,bind_ok,bind_tc_ok,uncurry_apply_pair]

/-! ### At each index -/

/-- The places of the rows ascend. -/
theorem ascending {b : ByteArray} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {place : Nat}, PeLink.Chain b h place rows → rows.Pairwise (·.place < ·.place)
  | [], _, _ => .nil
  | r :: rows, place, ⟨_,_,is,_,rest⟩ => .cons (fun x hx => by have := above rest x hx; omega) (ascending rest)

/-- The changed symbols by the number of the declaring row. -/
theorem slots_at {data : Slice Std.U8} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {n : Nat} {ds : List (Std.Usize × bald_coff_types.Symbol)}
    {xs : List bald_coff_types.SectionHeader} (g : Nat → bald_coff_types.Symbol), rows.Pairwise (·.place < ·.place) → Slots data h n rows ds xs →
    xs.length = rows.length ∧ (∀ d ∈ ds, ∃ r ∈ rows, d.1.val = r.place) ∧
      ∀ j r, rows[j]? = some r → Moved data h r (n+j) (put g ds r.place) ∧ ∃ x, xs[j]? = some x ∧ Declared r x := by
  intro rows
  induction rows with
  | nil =>
    intro n ds xs g _ slots
    cases ds with
    | cons d ds => cases xs <;> exact slots.elim
    | nil =>
      cases xs with
      | cons x xs => exact slots.elim
      | nil => exact ⟨rfl,by simp,by simp⟩
  | cons r rows ih =>
    intro n ds xs g asc slots
    cases ds with
    | nil => exact slots.elim
    | cons d ds =>
      cases xs with
      | nil => exact slots.elim
      | cons x xs =>
        obtain ⟨is,moved,declared_,rest⟩ := slots
        obtain ⟨low,asc⟩ := List.pairwise_cons.mp asc
        obtain ⟨len,names,all⟩ := ih (fun k => if k = d.1.val then d.2 else g k) asc rest
        refine ⟨by simp [len],fun e he => ?_,fun j q hq => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨r,List.mem_cons_self ..,is⟩
          · obtain ⟨q,hq,e⟩ := names e he; exact ⟨q,List.mem_cons_of_mem _ hq,e⟩
        · cases j with
          | zero =>
            cases Option.some.inj hq
            refine ⟨?_,x,rfl,declared_⟩
            have : put g (d :: ds) r.place = d.2 := by
              show put _ ds r.place = d.2
              rw [put_other ds _ _ fun e he => by obtain ⟨q,hq,e⟩ := names e he; have := low q hq; omega]
              exact ite_eq_left is.symm
            rw [this]; exact moved
          | succ j =>
            obtain ⟨m,x,hx,dx⟩ := all j q hq
            exact ⟨by rw [show n+(j+1) = n+1+j by omega]; exact m,x,hx,dx⟩

/-- The finished index in numbers. -/
def shown (x : SymbolIndex) : CoffIndex.Says :=
  ⟨x.externals.val.map CoffIndex.external,x.weaks.val.map (·.val),x.undefined.val.map (·.val),x.common,x.undefined_locals,x.features.val.map (·.val)⟩

/-- **What Bald's symbol table has.** `old` are the headers of the file and `new` those of the declared sections. -/
structure Known (data : Slice Std.U8) (h : PeLink.Header) (rows : List PeLink.Row) (s : symbols.Symbols) (old new : List bald_coff_types.SectionHeader) : Prop where
  len : ∃ l, symbols.Symbols.len s = ok l ∧ l.val = h.rows
  plain : ∀ r ∈ rows, r.declares = false → ∀ i : Std.Usize, i.val = r.place → ∃ t, symbols.Symbols.at s i = ok t ∧ Row data h r t
  /-- Auxiliary records are no symbols. -/
  aux : ∀ i : Std.Usize, i.val < h.rows → (∀ r ∈ rows, r.place ≠ i.val) → symbols.Symbols.at s i = bald_coff_types.Symbol.placeholder
  count : new.length = (rows.filter PeLink.Row.declares).length
  declares : ∀ j r, (rows.filter PeLink.Row.declares)[j]? = some r → ∀ i : Std.Usize, i.val = r.place →
    (∃ t, symbols.Symbols.at s i = ok t ∧ Moved data h r (old.length+j) t) ∧ ∃ x, new[j]? = some x ∧ Declared r x
  /-- The definitions of COMDAT sections. Bald looks again if a symbol declares a section. -/
  comdats : (∀ r ∈ rows, r.declares = false) → ∃ defs, s.comdats = some defs ∧ defs.val.map seen = rows.foldl (track data h fun i => (old[i]?.map comdat).getD false) []
  /-- The index that parsing leaves, if no symbol declares a section. -/
  index : ∀ x : SymbolIndex, s.index = some x → CoffIndex.Lists (named data h) rows (shown x)

private theorem all_known {n : Nat} {s : symbols.Symbols} (len : ∃ l, symbols.Symbols.len s = ok l ∧ l.val = n)
    (at_ : ∀ i : Std.Usize, i.val < n → ∃ t, symbols.Symbols.at s i = ok t) : ∃ g, Reads s n g := by
  have (k : Nat) : ∃ t, ∀ i : Std.Usize, i.val = k → k < n → symbols.Symbols.at s i = ok t := by
    by_cases some_ : ∃ i : Std.Usize, i.val = k ∧ k < n
    · obtain ⟨i,is,lt⟩ := some_
      obtain ⟨t,run⟩ := at_ i (by omega)
      exact ⟨t,fun j e _ => by rw [show j = i from UScalar.eq_of_val_eq (e.trans is.symm)]; exact run⟩
    · exact ⟨⟨Array.repeat _ 0#u8,0#u32,0#u32,0#i32,0#u16,0#u8,0#u8⟩,fun i e lt => absurd ⟨i,e,lt⟩ some_⟩
  choose g hg using this
  exact ⟨g,len,fun i lt => hg _ i rfl lt⟩

/-- No two rows have one place. -/
theorem one_place : ∀ {rows : List PeLink.Row}, rows.Pairwise (·.place < ·.place) → ∀ {q r}, q ∈ rows → r ∈ rows → q.place = r.place → q = r
  | [], _, _, _, hq, _, _ => by cases hq
  | x :: rows, asc, q, r, hq, hr, e => by
    obtain ⟨low,asc⟩ := List.pairwise_cons.mp asc
    rcases List.mem_cons.mp hq with rfl | h1 <;> rcases List.mem_cons.mp hr with rfl | h2
    · rfl
    · have := low r h2; omega
    · have := low q h1; omega
    · exact one_place asc h1 h2 e

/-- The last round, and the changes after it. -/
theorem finished {data : Slice Std.U8} {h : PeLink.Header} {f : Fixed} {w : Walk} {rows : List PeLink.Row} {old new : List bald_coff_types.SectionHeader}
    (g : Going data h f w) (last : w.place.val = h.rows) (chain : PeLink.Chain (bytes data.val) h 0 rows)
    (marks : ∀ k, marked w.records.auxiliary k = decide (k < h.rows ∧ ∀ r ∈ rows, r.place ≠ k))
    (slots : Slots data h old.length (rows.filter PeLink.Row.declares) w.declared.val new)
    (tracked : w.comdats.val.map seen = rows.foldl (track data h fun i => (old[i]?.map comdat).getD false) [])
    (listed : CoffIndex.view w.index = rows.foldl (CoffIndex.Says.row (named data h)) {}) :
    ∃ s, w.run f = ok (.Ok (s,w.defined_),w.sections) ∧ Known data h rows s old new := by
  have low := g.table.low
  have pos : h.rows ≤ h.rows*h.width := Nat.le_mul_of_pos_right _ (by rw [g.table.width]; cases w.records.big <;> decide)
  have top : h.rows ≤ Std.Usize.max := by scalar_tac
  obtain ⟨index,ready,same_⟩ : ∃ x, Indexer.finish w.index = ok x ∧ shown x = CoffIndex.view w.index := ⟨_,by
    simp only [Indexer.finish,core.convert.IntoFrom.into,core.convert.FromBoxSliceVec,alloc.vec.FromBoxSliceVec.from,bind_ok,bind_tc_ok]; rfl,rfl⟩
  obtain ⟨defs,ready',dv⟩ : ∃ x, comdats.Collector.finish w.comdats = ok x ∧ x.val = w.comdats.val := ⟨w.comdats.slice,by
    simp only [comdats.Collector.finish,core.convert.IntoFrom.into,core.convert.FromBoxSliceVec,alloc.vec.FromBoxSliceVec.from],rfl⟩
  let s : symbols.Symbols := ⟨.File w.records,some index,some defs⟩
  have made : symbols.Symbols.indexed w.records index defs = ok s := by
    rfl
  have len : ∃ l, symbols.Symbols.len s = ok l ∧ l.val = h.rows := by
    refine ⟨UScalar.cast .Usize w.records.count,rfl,?_⟩
    rw [UScalar.cast_val_eq,← g.table.count]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le w.records.count.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have at_ (i : Std.Usize) (lt : i.val < h.rows) : symbols.Symbols.at s i = if marked w.records.auxiliary i.val then bald_coff_types.Symbol.placeholder else
      symbols.Records.decode w.records i := at_exact w.records i (by have := g.room; omega)
  have blank : ∃ p, bald_coff_types.Symbol.placeholder = ok p := ⟨_,by unfold bald_coff_types.Symbol.placeholder; rfl⟩
  obtain ⟨p,blank⟩ := blank
  obtain ⟨sym,reads⟩ := all_known len fun i lt => by
    rw [at_ i lt]
    split
    · exact ⟨p,blank⟩
    · obtain ⟨t,run,_⟩ := decode_exact g.table i lt; exact ⟨t,run⟩
  have asc := ascending chain
  have inside : ∀ r ∈ rows, r.place < h.rows ∧ PeLink.rowAt (bytes data.val) h r.place = .ok r := by
    have : ∀ (rows : List PeLink.Row) (place : Nat), PeLink.Chain (bytes data.val) h place rows → ∀ r ∈ rows, r.place < h.rows ∧ PeLink.rowAt (bytes data.val) h r.place = .ok r := by
      intro rows
      induction rows with
      | nil => intro _ _ r hr; cases hr
      | cons r rows ih =>
        rintro place ⟨lt,read,is,_,rest⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [is]; exact ⟨lt,read⟩
        · exact ih _ rest x hx
    exact this rows 0 chain
  obtain ⟨count,names,moved⟩ := slots_at sym (asc.filter _) slots
  obtain ⟨it,entered,all⟩ : ∃ it, alloc.vec.IntoIteratorVec.into_iter w.declared = ok it ∧
      (core.iter.traits.iterator.IteratorVecIntoIter _).Yields it w.declared.val := ⟨_,rfl,.ofVec _⟩
  obtain ⟨t,run,rt,same,gone⟩ := patched top w.declared.val it s sym all reads (fun d hd => by
    obtain ⟨r,hr,e⟩ := names d hd
    rw [e]; exact (inside r (List.mem_filter.mp hr).1).1)
  have kept (none_ : ∀ r ∈ rows, r.declares = false) : t = s := by
    have empty : rows.filter PeLink.Row.declares = [] := List.filter_eq_nil_iff.mpr fun r hr => by rw [none_ r hr]; simp
    rw [empty] at slots
    refine same ?_
    rcases hd : w.declared.val with _ | ⟨d,ds⟩
    · rfl
    · rw [hd] at slots; cases new <;> exact slots.elim
  refine ⟨t,?_,rt.len,?_,?_,count,?_,fun none_ => ?_,fun x is => ?_⟩
  · unfold Walk.run ParsedHeaders.decode_symbols_loop0
    refine LoopRounds.last ?_
    have out : ¬ w.place < f.nsym := by rw [UScalar.lt_equiv,g.nsym]; omega
    have made : symbols.Symbols.indexed ⟨w.records.bytes,w.records.start,w.records.count,w.records.big,w.records.auxiliary⟩ index defs = ok s := made
    simp only [ParsedHeaders.decode_symbols_loop0.body,out,ite_false,ready,ready',made,entered,run,bind_ok,bind_tc_ok,uncurry_apply_pair]
  · intro r hr plain i is
    obtain ⟨lt,read⟩ := inside r hr
    have here := reads.at_ i (by omega)
    rw [at_ i (by omega),marks,decide_eq_false (by rintro ⟨_,no⟩; exact no r hr is.symm)] at here
    obtain ⟨x,dec,d⟩ := decode_exact g.table i (by omega)
    have same : x = sym i.val := by
      have := dec.symm.trans here
      simpa using this
    rw [is] at d
    refine ⟨x,?_,row_exact d read⟩
    rw [rt.at_ i (by omega),put_other _ _ _ ?_,same]
    intro e he same
    obtain ⟨q,hq,eq⟩ := names e he
    obtain ⟨hq,dq⟩ := List.mem_filter.mp hq
    have : q = r := one_place asc hq hr (by omega)
    rw [this,plain] at dq; cases dq
  · intro i lt none_
    have here := reads.at_ i lt
    rw [at_ i lt,marks,decide_eq_true ⟨lt,none_⟩] at here
    have here : bald_coff_types.Symbol.placeholder = ok (sym i.val) := here
    rw [rt.at_ i lt,put_other _ _ _ ?_,here]
    intro e he same
    obtain ⟨q,hq,eq⟩ := names e he
    exact none_ q (List.mem_filter.mp hq).1 (by omega)
  · intro j r hr i is
    have mem := List.mem_filter.mp (List.mem_of_getElem? hr)
    obtain ⟨m,x,hx,dx⟩ := moved j r hr
    exact ⟨⟨_,rt.at_ i (by rw [is]; exact (inside r mem.1).1),by rw [is]; exact m⟩,x,hx,dx⟩
  · rw [kept none_]
    exact ⟨defs,rfl,by rw [dv]; exact tracked⟩
  · by_cases none_ : w.declared.val = []
    · rw [same none_] at is
      cases is
      rw [same_,listed]; exact CoffIndex.lists_all _ rows
    · rw [gone none_] at is; cases is

/-! ### The index that is made later -/

/-- One symbol after the other. `k` is the number of the first. -/
def _root_.CoffIndex.Says.syms : CoffIndex.Says → Nat → List bald_coff_types.Symbol → CoffIndex.Says
  | i, _, [] => i
  | i, k, t :: ts => (i.add k t.storage_class.val t.section_number.val t.value.val t.sym_type.val (CoffIndex.featured t.name_raw.val)).syms (k+1) ts

theorem syms_more (ts : List bald_coff_types.Symbol) (t : bald_coff_types.Symbol) : ∀ (i : CoffIndex.Says) (k : Nat),
    i.syms k (ts ++ [t]) = (i.syms k ts).add (k+ts.length) t.storage_class.val t.section_number.val t.value.val t.sym_type.val (CoffIndex.featured t.name_raw.val) := by
  induction ts with
  | nil => intro i k; rfl
  | cons s ts ih => intro i k; simp only [List.cons_append,CoffIndex.Says.syms,ih,List.length_cons]; rw [show k+1+ts.length = k+(ts.length+1) by omega]

/-- `SymbolIndex::of` goes through all symbols that an iterator yields. -/
theorem of_says {I : Type} (inst : core.iter.traits.collect.IntoIterator I bald_coff_types.Symbol I) {it : I} {ts : List bald_coff_types.Symbol} (all : inst.iteratorInst.Yields it ts) :
    ∀ (k : Std.U32) (x : Indexer), k.val+ts.length+1 < 2^32 → PartialLoop.Gives (SymbolIndex.of_loop inst ⟨⟨k⟩,it⟩ x) fun y => CoffIndex.view y = (CoffIndex.view x).syms k.val ts := by
  have forward (k : Std.U32) (lt : k.val+1 < 2^32) : ∃ n : Std.U32, n.val = k.val+1 ∧
      core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepU32 ⟨k⟩ = ok (some k,⟨n⟩) := by
    refine ⟨UScalar.ofNatCore (k.val+1) (by simpa using lt),by simp,?_⟩
    unfold core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next
    have : k.val+(1#usize).val ≤ UScalar.max .U32 := by
      have : UScalar.max .U32 = 2^32-1 := by simp [UScalar.max,Std.U32.max,Std.U32.numBits]
      rw [this]; show k.val+1 ≤ _; omega
    simp only [core.iter.range.StepU32,core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked]
    rw [dite_eq_left this,bind_ok]; rfl
  induction all with
  | @nil i j stop =>
    intro k x small y run
    obtain ⟨n,_,step⟩ := forward k (by simp at small; omega)
    have body_ : SymbolIndex.of_loop.body inst ⟨⟨k⟩,i⟩ x = ok (.done x) := by
      simp only [SymbolIndex.of_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,stop,bind_ok,bind_tc_ok,uncurry_apply_pair]
    unfold SymbolIndex.of_loop at run
    rw [LoopRounds.last body_] at run
    simp only [Result.ok.injEq] at run
    rw [run]; rfl
  | @cons i j t ts step _ ih =>
    intro k x small y run
    obtain ⟨n,nv,forth⟩ := forward k (by omega)
    have body_ : SymbolIndex.of_loop.body inst ⟨⟨k⟩,i⟩ x = (do let x' ← Indexer.note x k t; ok (.cont (⟨⟨n⟩,j⟩,x'))) := by
      simp only [SymbolIndex.of_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,forth,step,bind_ok,bind_tc_ok,uncurry_apply_pair]
    unfold SymbolIndex.of_loop at run
    rw [loop.eq_1] at run
    obtain ⟨r,once_,run⟩ := PartialLoop.bound run
    dsimp only at once_
    rw [body_] at once_
    obtain ⟨x',noted,once_⟩ := PartialLoop.bound once_
    simp only [Result.ok.injEq] at once_
    subst once_
    rw [ih n x' (by simp at small; omega) y run,CoffIndex.note_says noted,nv]; rfl

/-- In a list whose places ascend, one row more. -/
theorem one_more {r : PeLink.Row} : ∀ {rows : List PeLink.Row}, rows.Pairwise (·.place < ·.place) → r ∈ rows →
    (rows.filter fun x => decide (x.place < r.place+1)) = (rows.filter fun x => decide (x.place < r.place)) ++ [r]
  | x :: rows, asc, hr => by
    obtain ⟨low,asc⟩ := List.pairwise_cons.mp asc
    rcases List.mem_cons.mp hr with rfl | hr
    · have none_ (k : Nat) (le : k ≤ r.place+1) : (rows.filter fun x => decide (x.place < k)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := low y hy; simp; omega
      rw [List.filter_cons_of_pos (by simp),List.filter_cons_of_neg (by simp),none_ _ (Nat.le_refl _),none_ _ (by omega)]; rfl
    · have := low r hr
      rw [List.filter_cons_of_pos (by simp; omega),List.filter_cons_of_pos (by simpa using this),one_more asc hr]; rfl

/-- What the table has where no symbol starts. -/
theorem blank_ : ∃ p, bald_coff_types.Symbol.placeholder = ok p ∧ p.storage_class.val = 0 ∧ p.section_number.val = 0 := by
  exact ⟨_,by unfold bald_coff_types.Symbol.placeholder; rfl,rfl,rfl⟩

/-- Every symbol can be read. -/
theorem Known.reads {data : Slice Std.U8} {h : PeLink.Header} {rows : List PeLink.Row} {s : symbols.Symbols} {old new : List bald_coff_types.SectionHeader}
    (known : Known data h rows s old new) : ∃ g, Reads s h.rows g := by
  obtain ⟨p,blank,_⟩ := blank_
  refine all_known known.len fun i lt => ?_
  by_cases some_ : ∃ r ∈ rows, r.place = i.val
  · obtain ⟨r,hr,is⟩ := some_
    cases kind : r.declares with
    | false => obtain ⟨t,run,_⟩ := known.plain r hr kind i is.symm; exact ⟨t,run⟩
    | true =>
      obtain ⟨j,hj⟩ := List.getElem?_of_mem (List.mem_filter.mpr ⟨hr,kind⟩)
      obtain ⟨⟨t,run,_⟩,_⟩ := known.declares j r hj i is.symm; exact ⟨t,run⟩
  · exact ⟨p,(known.aux i lt fun r hr e => some_ ⟨r,hr,e⟩).trans blank⟩

/-- `Symbols::iter` yields them all. -/
theorem Reads.yields {s : symbols.Symbols} {n : Nat} {g : Nat → bald_coff_types.Symbol} (reads : Reads s n g) : ∃ it, symbols.Symbols.iter s = ok it ∧
    (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      symbols.Symbols.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeSymbol).Yields it ((List.range n).map g) := by
  obtain ⟨l,len,lv⟩ := reads.len
  obtain ⟨xs,yields,are⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize l
  have inside : ∀ x ∈ xs, x.val < n := by
    intro x hx
    have : x.val ∈ xs.map UScalar.val := List.mem_map_of_mem hx
    rw [are] at this
    simp at this; omega
  have syms := mapped yields symbols.Symbols.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeSymbol s (fun i => g i.val) (fun x hx => by
    simp only [symbols.Symbols.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeSymbol.call_mut,reads.at_ x (inside x hx),bind_ok,bind_tc_ok])
  have are' : xs.map (fun i => g i.val) = (List.range n).map g := by
    have := congrArg (List.map g) are
    rw [List.map_map] at this
    rw [List.range_eq_range',← lv]
    exact this
  rw [are'] at syms
  exact ⟨_,by simp only [symbols.Symbols.iter,len,core.iter.traits.iterator.Iterator.map.default,bind_ok,bind_tc_ok],syms⟩

/-- A symbol and its auxiliary records are inside the table. -/
theorem row_inside {b : ByteArray} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {place : Nat}, PeLink.Chain b h place rows → ∀ r ∈ rows, r.place+r.aux < h.rows
  | x :: rows, place, ⟨_,_,is,room,rest⟩, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact row_inside rest r hr

/-- **The index that `Symbols::index` makes lists the same as the one that parsing leaves**, also if a symbol declares a section. -/
theorem index_again {data : Slice Std.U8} {h : PeLink.Header} {rows : List PeLink.Row} {s : symbols.Symbols} {old new : List bald_coff_types.SectionHeader}
    (known : Known data h rows s old new) (chain : PeLink.Chain (bytes data.val) h 0 rows) (few : h.rows+1 < 2^32) :
    PartialLoop.Gives (symbols.Symbols.index.closure.Insts.CoreOpsFunctionFnOnceTupleSymbolIndex.call_once s ()) fun x => CoffIndex.Lists (named data h) rows (shown x) := by
  obtain ⟨p,blank,zero,none_⟩ := blank_
  obtain ⟨g,reads⟩ := known.reads
  have asc := ascending chain
  have below (r : PeLink.Row) (hr : r ∈ rows) : r.place < h.rows := by have := row_inside chain r hr; omega
  -- The rows before `k` give the index of the symbols before `k`.
  have upto : ∀ k ≤ h.rows, CoffIndex.Lists (named data h) (rows.filter fun r => decide (r.place < k)) (CoffIndex.Says.syms {} 0 ((List.range k).map g)) := by
    intro k
    induction k with
    | zero => intro _; simpa [CoffIndex.Says.syms] using CoffIndex.lists_all _ []
    | succ k ih =>
      intro le
      have ih := ih (by omega)
      obtain ⟨i,iv⟩ : ∃ i : Std.Usize, i.val = k := ⟨Usize.ofNatCore k (by scalar_tac),by simp⟩
      have here := reads.at_ i (by omega)
      rw [iv] at here
      rw [List.range_succ,List.map_append,List.map_singleton,syms_more,List.length_map,List.length_range,Nat.zero_add]
      by_cases some_ : ∃ r ∈ rows, r.place = k
      · obtain ⟨r,hr,is⟩ := some_
        have more : (rows.filter fun x => decide (x.place < k+1)) = (rows.filter fun x => decide (x.place < k)) ++ [r] := by
          rw [← is]; exact one_more asc hr
        rw [more]
        have added := ih.step r
        unfold CoffIndex.Says.row at added
        have one {t : bald_coff_types.Symbol} (run : symbols.Symbols.at s i = ok t) : g k = t := by
          have := here.symm.trans run
          simpa using this
        cases kind : r.declares with
        | false =>
          obtain ⟨t,run,same⟩ := known.plain r hr kind i (by omega)
          rw [kind,is] at added
          rw [one run,same.storage,same.sect,same.value,same.type,same.text,is]
          unfold named at added; exact added
        | true =>
          obtain ⟨j,hj⟩ := List.getElem?_of_mem (List.mem_filter.mpr ⟨hr,kind⟩)
          obtain ⟨⟨t,run,u,m,same,moved,mv⟩,_⟩ := known.declares j r hj i (by omega)
          obtain ⟨st,_⟩ : r.storage = 104 ∧ r.sect = 0 := by simpa [PeLink.Row.declares] using kind
          rw [kind] at added
          have nothing (i : CoffIndex.Says) : i.add k u.storage_class.val m.val 0 u.sym_type.val (CoffIndex.featured u.name_raw.val) = i := by
            have : m.val ≠ 0 := by omega
            rw [same.storage,st]; simp [CoffIndex.Says.add,this,show m.val ≠ -1 by omega]
          rw [one run,moved]
          exact (nothing _).symm ▸ added
      · have more : (rows.filter fun x => decide (x.place < k+1)) = rows.filter fun x => decide (x.place < k) :=
          List.filter_congr fun x hx => decide_eq_decide.mpr ⟨fun lt => by have : x.place ≠ k := fun e => some_ ⟨x,hx,e⟩; omega,fun lt => by omega⟩
        rw [more]
        have : g k = p := by
          have := here.symm.trans ((known.aux i (by omega) fun r hr e => some_ ⟨r,hr,by omega⟩).trans blank)
          simpa using this
        rw [this]
        have nothing (i : CoffIndex.Says) (v t : Nat) (b : Bool) : i.add k 0 0 v t b = i := by simp [CoffIndex.Says.add]
        rw [zero,none_,nothing]; exact ih
  -- The iterator yields them all.
  obtain ⟨it,iter,syms⟩ := reads.yields
  unfold symbols.Symbols.index.closure.Insts.CoreOpsFunctionFnOnceTupleSymbolIndex.call_once
  simp only [iter,bind_ok,bind_tc_ok]
  unfold SymbolIndex.of
  refine PartialLoop.Gives.step fun fresh made => PartialLoop.Gives.step fun z zipped => PartialLoop.Gives.step fun last looped => ?_
  have fresh_ : CoffIndex.view fresh = {} := by
    simp only [Indexer.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,bind_ok,bind_tc_ok,Result.ok.injEq] at made
    subst made; simp [CoffIndex.view]
  have zipped : z = ⟨⟨0#u32⟩,it⟩ := by simpa [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default] using zipped.symm
  subst zipped
  have all_ := of_says (core.iter.traits.collect.IntoIterator.Blanket _) syms 0#u32 fresh (by simp; omega) last looped
  intro x done_
  have : shown x = CoffIndex.view last := by
    simp only [Indexer.finish,core.convert.IntoFrom.into,core.convert.FromBoxSliceVec,alloc.vec.FromBoxSliceVec.from,bind_ok,bind_tc_ok,Result.ok.injEq] at done_
    subst done_; rfl
  rw [this,all_,fresh_]
  have all := upto h.rows (Nat.le_refl _)
  rwa [List.filter_eq_self.mpr fun r hr => by simpa using below r hr] at all

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **What Bald's index of the symbols lists**, whenever it is made. -/
theorem index_lists {data : Slice Std.U8} {h : PeLink.Header} {rows : List PeLink.Row} {s : symbols.Symbols} {old new : List bald_coff_types.SectionHeader}
    (known : Known data h rows s old new) (chain : PeLink.Chain (bytes data.val) h 0 rows) (few : h.rows+1 < 2^32) :
    PartialLoop.Gives (symbols.Symbols.impl.index s) fun x => CoffIndex.Lists (named data h) rows (shown x) := by
  intro x run
  unfold symbols.Symbols.impl.index bald_par.Once.get_or_init at run
  -- Debug builds make another one to compare.
  have made (y : SymbolIndex) (none_ : s.index = none) (first : symbols.Symbols.index.closure.Insts.CoreOpsFunctionFnOnceTupleSymbolIndex.call_once s () = ok y) :
    CoffIndex.Lists (named data h) rows (shown y) := index_again known chain few y first
  cases kind : s.index with
  | some z =>
    rw [kind] at run
    repeat (obtain ⟨_,_,run⟩ := PartialLoop.bound run)
    simp_all only [Result.ok.injEq]
    subst_vars
    exact known.index _ kind
  | none =>
    rw [kind] at run
    first
    | exact made x kind run
    | obtain ⟨y,first_,run⟩ := PartialLoop.bound run
      repeat (obtain ⟨_,_,run⟩ := PartialLoop.bound run)
      simp only [Result.ok.injEq] at run
      exact run ▸ made y kind first_

#print axioms finished
#print axioms index_again
#print axioms index_lists
end CoffTable
