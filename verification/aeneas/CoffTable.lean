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
    ∃ v back_, symbols.Symbols.change s = ok (v,back_) ∧ v.val.length = n ∧ (∀ i < n, v.val[i]? = some (g i)) ∧ ∀ w, (back_ w).table = .Changed w := by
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
    refine ⟨v,fun w => ⟨.Changed w,none,none⟩,?_,by rw [vv]; simp,fun i lt => ?_,fun _ => rfl⟩
    · rw [kind] at len' run
      simp only [bald_par.Once.Insts.CoreDefaultDefault.default,symbols.Symbols.iter,len',core.iter.traits.iterator.Iterator.map.default,run,bind_ok,bind_tc_ok]
    · rw [vv,List.getElem?_map,List.getElem?_range' (by omega)]; simp
  | Changed v =>
    refine ⟨v,_,by simp only [bald_par.Once.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok]; rfl,?_,fun i lt => ?_,fun _ => rfl⟩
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
    ∃ t : symbols.Symbols, ParsedHeaders.decode_symbols_loop0_loop0 it s = ok (t.table,t.index,t.comdats) ∧ Reads t n (put g ds) ∧ (ds = [] → t = s)
  | [], it, s, g, all, r, _ => by
    cases all with
    | @nil _ t stop =>
    have stop : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,t) := stop
    refine ⟨s,?_,r,fun _ => rfl⟩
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
      refine changed _ (table _) ?_ fun i hi => ?_
      · rw [wv,List.length_set,len]
      · rw [wv,List.getElem?_set]
        by_cases here : d.1.val = i
        · rw [ite_eq_left here,ite_eq_left (by omega),ite_eq_left here.symm]
        · rw [ite_eq_right here,ite_eq_right fun e => here e.symm]; exact at_ i hi
    obtain ⟨u,run',ru,_⟩ := patched top ds t _ _ rest next fun x hx => inside x (List.mem_cons_of_mem _ hx)
    refine ⟨u,?_,ru,fun e => by cases e⟩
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
  ⟨x.externals.val.map CoffIndex.external,x.weaks.val.map (·.val),x.undefined.val.map (·.val),x.common,x.undefined_locals⟩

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
  /-- The index that parsing leaves. `Symbols::index` makes another later if a symbol declares a section. -/
  index : (∀ r ∈ rows, r.declares = false) → ∃ x : SymbolIndex, s.index = some x ∧ CoffIndex.Lists rows (shown x)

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
    (listed : CoffIndex.view w.index = rows.foldl CoffIndex.Says.row {}) :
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
  obtain ⟨t,run,rt,same⟩ := patched top w.declared.val it s sym all reads (fun d hd => by
    obtain ⟨r,hr,e⟩ := names d hd
    rw [e]; exact (inside r (List.mem_filter.mp hr).1).1)
  have kept (none_ : ∀ r ∈ rows, r.declares = false) : t = s := by
    have empty : rows.filter PeLink.Row.declares = [] := List.filter_eq_nil_iff.mpr fun r hr => by rw [none_ r hr]; simp
    rw [empty] at slots
    refine same ?_
    rcases hd : w.declared.val with _ | ⟨d,ds⟩
    · rfl
    · rw [hd] at slots; cases new <;> exact slots.elim
  refine ⟨t,?_,rt.len,?_,?_,count,?_,fun none_ => ?_,fun none_ => ?_⟩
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
  · rw [kept none_]
    exact ⟨index,rfl,by rw [same_,listed]; exact CoffIndex.lists_all rows⟩

#print axioms finished
end CoffTable
