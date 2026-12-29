import UnwindTable

/-! The regular encoder: its table reads back as the entries that it was
given, and its size is known from their counts. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind_table UnwindBytes UnwindTable
open MachoLink (Unwind)
open MachoLink.Tables (file readUnwind)
open MachoLink.Tables.Unwinding (Stored bytes lsdaFields rowsOf hasLsda load ordered)
namespace UnwindRegular

set_option linter.unusedSimpArgs false

/-- The offsets increase, and none passes the end. -/
def Increasing (finish : Nat) (l : List Item) : Prop :=
  l.Pairwise (fun a b => a.func_off.val < b.func_off.val) ∧ ∀ e ∈ l, e.func_off.val ≤ finish

/-- The check accepts just these. -/
theorem order (es : Slice Item) (finish : Std.U32) : ∃ r, check_order es finish = ok r ∧
    (r = .Ok () ∧ Increasing finish.val es.val ∨ (∃ why, r = .Err why) ∧ ¬ Increasing finish.val es.val) := by
  have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
  have most (x : Std.U32) : x.val < 2^32 := x.hBounds
  -- `next` is one past the last offset, or zero.
  obtain ⟨r,run,is⟩ := each (body := fun p => check_order_loop.body finish p.1 p.2)
    (fun xs (next : Std.U64) => ∃ before, es.val = before ++ xs ∧
      before.Pairwise (fun a b => a.func_off.val < b.func_off.val) ∧ (∀ e ∈ before, e.func_off.val < next.val) ∧
      (next.val = 0 ∨ ∃ e ∈ before, next.val = e.func_off.val + 1))
    (fun r => r = .Ok () ∧ Increasing finish.val es.val ∨ (∃ why, r = .Err why) ∧ ¬ Increasing finish.val es.val)
    (fun it next run h => by
      obtain ⟨before,all,sorted,below,last⟩ := h
      rw [List.append_nil] at all
      obtain ⟨m,add,wadd,is⟩ := Straight.plus64 (core.convert.num.FromU64U32.from finish) 1#u64 (by
        rw [wide]; have := most finish; scalar_tac)
      have is : m.val = finish.val + 1 := by rw [is,wide]; rfl
      by_cases over : next > m
      · have over' : m.val < next.val := over
        refine ⟨_,(Straight.pass run _).trans (by
          simp only [uncurry,lift,step_eq,bind_ok,add,wadd,over,ite_true]; rfl),.inr ⟨⟨_,rfl⟩,?_⟩⟩
        rintro ⟨_,small⟩
        rcases last with zero | ⟨e,mem,is'⟩
        · omega
        · have := small e (by rw [all]; exact mem); omega
      · have over' : ¬ m.val < next.val := over
        refine ⟨_,(Straight.pass run _).trans (by
          simp only [uncurry,lift,step_eq,bind_ok,add,wadd,over,ite_false]),.inl ⟨rfl,by rw [all]; exact sorted,?_⟩⟩
        intro e mem
        have := below e (by rw [← all]; exact mem)
        omega)
    (fun it t x xs next run h => by
      obtain ⟨before,all,sorted,below,last⟩ := h
      obtain ⟨m,add,wadd,is⟩ := Straight.plus64 (core.convert.num.FromU64U32.from x.func_off) 1#u64 (by
        rw [wide]; have := most x.func_off; scalar_tac)
      have is : m.val = x.func_off.val + 1 := by rw [is,wide]; rfl
      by_cases early : core.convert.num.FromU64U32.from x.func_off < next
      · have early' : x.func_off.val < next.val := by
          have : (core.convert.num.FromU64U32.from x.func_off).val < next.val := early
          rwa [wide] at this
        refine .inl ⟨_,(Straight.pass run _).trans (by
          simp only [uncurry,lift,step_eq,bind_ok,early,ite_true]; rfl),.inr ⟨⟨_,rfl⟩,?_⟩⟩
        rintro ⟨whole,_⟩
        rcases last with zero | ⟨e,mem,is'⟩
        · omega
        · rw [all] at whole
          have := (List.pairwise_append.mp whole).2.2 e mem x (by simp)
          omega
      · have early' : ¬ x.func_off.val < next.val := by
          have : ¬ (core.convert.num.FromU64U32.from x.func_off).val < next.val := early
          rwa [wide] at this
        refine .inr ⟨m,(Straight.pass run _).trans (by
          simp only [uncurry,lift,step_eq,bind_ok,early,ite_false,add,wadd]),before ++ [x],by simp [all],?_,?_,?_⟩
        · refine List.pairwise_append.mpr ⟨sorted,by simp,?_⟩
          intro a mem b mem'
          rw [List.mem_singleton.mp mem']
          have := below a mem; omega
        · intro e mem
          rcases List.mem_append.mp mem with mem | mem
          · have := below e mem; omega
          · rw [List.mem_singleton.mp mem]; omega
        · exact .inr ⟨x,by simp,is⟩)
    es.val ⟨es,0⟩ 0#u64 rfl ⟨[],rfl,by simp,by simp,.inl rfl⟩
  exact ⟨r,(Straight.pass (x := (⟨es,0⟩ : Iter _)) rfl _).trans run,is⟩

/-- Increasing 32-bit offsets are few. -/
theorem few {finish : Std.U32} {l : List Item} (h : Increasing finish.val l) : l.length ≤ 2^32 := by
  have := h.1
  have nodup : (l.map fun e => e.func_off.val).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact this.imp fun h => Nat.ne_of_lt h
  have sub : (l.map fun e => e.func_off.val) ⊆ List.range (2^32) := by
    intro x mem
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr e.func_off.hBounds
  have := (List.subperm_of_subset nodup sub).length_le
  simpa using this

/-! Pages -/

theorem entries_value : PAGE_ENTRIES = ok 511#usize := by
  obtain ⟨a,sub,_,isa⟩ := Straight.minusSize 4096#usize 8#usize (by decide)
  have isa : a.val = 4088 := isa
  obtain ⟨b,div,isb⟩ := UScalar.div_spec a (y := 8#usize) (by decide)
  have isb : b.val = 511 := by rw [isb,isa]; rfl
  unfold PAGE_ENTRIES
  refine (Straight.pass sub _).trans (div.trans ?_)
  exact congrArg ok (UScalar.eq_of_val_eq isb)

/-- Counts of at most 511 that make up `n`. -/
def Sums (n : Nat) (l : List write.Page) : Prop :=
  (∀ p ∈ l, ∃ c, p = .Regular c ∧ 0 < c.val ∧ c.val ≤ 511) ∧ (l.map count).sum = n

theorem Sums.divides {common : List Nat} : ∀ {l : List write.Page} {es : List Item}, Sums es.length l → Divides common es l
  | [], es, h => by have := h.2; simp at this; exact this
  | p :: l, es, h => by
    obtain ⟨c,rfl,pos,small⟩ := h.1 p (by simp)
    have total : c.val + (l.map count).sum = es.length := h.2
    refine ⟨pos,by change c.val ≤ _; omega,?_,Sums.divides ⟨fun p m => h.1 p (by simp [m]),?_⟩⟩
    · change ((es.take c.val).map entry).length < 2^16
      simp; omega
    · rw [List.length_drop]; change _ = es.length - c.val; omega

theorem Sums.add {n : Nat} {c : Std.Usize} {l : List write.Page} (h : Sums n l) (pos : 0 < c.val) (small : c.val ≤ 511) :
    Sums (n + c.val) (l ++ [.Regular c]) := by
  refine ⟨?_,by simp [h.2,count]⟩
  intro p mem
  rcases List.mem_append.mp mem with mem | mem
  · exact h.1 p mem
  · exact ⟨c,List.mem_singleton.mp mem,pos,small⟩

theorem Sums.length {n : Nat} {l : List write.Page} (h : Sums n l) : l.length ≤ n := by
  obtain ⟨each,rfl⟩ := h
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨c,rfl,pos,_⟩ := each p (by simp)
    have := ih fun p m => each p (by simp [m])
    simp only [List.length_cons,List.map_cons,List.sum_cons,count]
    omega

/-- Every page but the last is full. -/
theorem regular_pages (n : Std.Usize) : ∃ v, plan.regular_pages n = ok v ∧ Sums n.val v.val ∧
    v.val.length = (n.val + 510) / 511 := by
  have top : n.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨c,ceil,_⟩ := Straight.result (core.num.Usize.div_ceil.spec n 511#usize (by decide))
  obtain ⟨⟨v,rest⟩,run,sums,full,small⟩ := Straight.result (loop.spec_decr_nat
    (body := fun p : alloc.vec.Vec write.Page × Std.Usize => plan.regular_pages_loop.body 511#usize p.1 p.2)
    (measure := fun p => p.2.val)
    (inv := fun p => Sums (n.val - p.2.val) p.1.val ∧ 511 * p.1.val.length = n.val - p.2.val ∧ p.2.val ≤ n.val ∧
      (p.2.val = 0 → n.val = 0))
    (post := fun p => Sums (n.val - p.2.val) p.1.val ∧ 511 * p.1.val.length = n.val - p.2.val ∧ p.2.val ≤ n.val ∧
      (p.2.val = 0 → n.val = 0) ∧ p.2.val ≤ 511)
    (x := (alloc.vec.Vec.with_capacity write.Page c,n)) (fun ⟨v,rest⟩ h => by
      obtain ⟨sums,full,le,zero⟩ := h
      dsimp only at sums full le zero ⊢
      by_cases more : rest > 511#usize
      · have more' : 511 < rest.val := more
        obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec v (write.Page.Regular 511#usize) (by omega))
        obtain ⟨m,sub,wsub,ism⟩ := Straight.minusSize rest 511#usize (Nat.le_of_lt more')
        have ism : m.val = rest.val - 511 := ism
        simp only [plan.regular_pages_loop.body,more,ite_true,lift,step_eq,push,bind_ok,sub,wsub,WP.spec_ok]
        refine ⟨⟨?_,?_,by omega,by omega⟩,by omega⟩
        · rw [isw,show n.val - m.val = n.val - rest.val + (511#usize : Std.Usize).val by
            rw [ism]; change _ = _ + 511; omega]
          exact sums.add (by decide) (by decide)
        · rw [isw,List.length_append]; simp; omega
      · have more' : ¬ 511 < rest.val := more
        simp only [plan.regular_pages_loop.body,more,ite_false,WP.spec_ok]
        exact ⟨sums,full,le,zero,by omega⟩)
    ⟨by simp [Sums,alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],Nat.le_refl _,id⟩)
  dsimp only at sums full small
  obtain ⟨le,zero,small⟩ := small
  have start : plan.regular_pages n = (if rest != 0#usize then alloc.vec.Vec.push v (write.Page.Regular rest) else ok v) :=
    (Straight.pass entries_value _).trans ((Straight.pass ceil _).trans (Straight.pass run _))
  by_cases none : rest = 0#usize
  · have none' : rest.val = 0 := by rw [none]; rfl
    refine ⟨v,by rw [start]; simp [none],?_,by omega⟩
    rwa [none',Nat.sub_zero] at sums
  · have none' : 0 < rest.val := Nat.pos_of_ne_zero fun h => none (UScalar.eq_of_val_eq h)
    obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec v (write.Page.Regular rest) (by omega))
    refine ⟨w,by rw [start]; simp [none,push],?_,by rw [isw,List.length_append]; simp; omega⟩
    rw [isw,show n.val = n.val - rest.val + rest.val by omega]
    exact sums.add none' small

/-! The encoder -/

theorem ordered_rows {base finish : Nat} {names : List Nat} : ∀ {l : List Item} {rows : List Unwind},
    l.Pairwise (fun a b => a.func_off.val < b.func_off.val) → (∀ e ∈ l, e.func_off.val ≤ finish) →
    (l.map entry).mapM (load base names) = .ok rows → ordered (base+finish) rows = true := by
  have start {s : Stored} {u : Unwind} (h : load base names s = .ok u) : u.start = base + s.start := by
    simp only [load] at h
    split at h
    · split at h
      · simp only [MachoLink.Tables.pure_ok,CoreLink.bind_ok] at h
        obtain ⟨_,_,rfl⟩ := h; rfl
      · split at h
        · simp only [MachoLink.Tables.pure_ok,CoreLink.bind_ok] at h
          obtain ⟨_,_,rfl⟩ := h; rfl
        · simp [CoreLink.bind_ok] at h
    · simp at h
  intro l
  induction l with
  | nil => intro rows _ _ h; simp only [List.map_nil,List.mapM_nil,MachoLink.Tables.pure_ok] at h; subst h; rfl
  | cons a l ih =>
    intro rows sorted small h
    simp only [List.map_cons,List.mapM_cons,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at h
    obtain ⟨u,hu,us,hus,rfl⟩ := h
    have rest := ih (List.pairwise_cons.mp sorted).2 (fun e m => small e (by simp [m])) hus
    have su : u.start = base + a.func_off.val := start hu
    cases l with
    | nil =>
      simp only [List.map_nil,List.mapM_nil,MachoLink.Tables.pure_ok] at hus
      subst hus
      have := small a (by simp)
      simp [ordered,su,this]
    | cons b l =>
      simp only [List.map_cons,List.mapM_cons,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at hus
      obtain ⟨v,hv,vs,_,rfl⟩ := hus
      have sv : v.start = base + b.func_off.val := start hv
      have := (List.pairwise_cons.mp sorted).1 b (by simp)
      simp only [ordered,su,sv,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,rest⟩

/-- Each page has some entries, and can hold them. -/
theorem groups_fit {common : List Nat} : ∀ {ps : List write.Page} {es : List Item}, Divides common es ps →
    (∀ e ∈ es, e.lsda_off.isSome = hasLsda e.encoding.val) → ∀ g ∈ cut es ps,
      (∀ r ∈ g.1, r.Fits ∧ r.lsda.isSome = hasLsda r.code) ∧ g.Fits common ∧ g.1 ≠ []
  | [], _, _, _, g, mem => by simp [cut] at mem
  | p :: ps, es, ⟨pos,le,fit,later⟩, flags, g, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨?_,fit,List.ne_nil_of_length_pos (by rw [group_length le]; exact pos)⟩
      intro r inside
      obtain ⟨e,taken,rfl⟩ := List.mem_map.mp inside
      exact ⟨entry_fits e,by simpa [entry] using flags e (List.mem_of_mem_take taken)⟩
    · exact groups_fit later (fun e m => flags e (List.mem_of_mem_drop m)) g mem

/-- What the reference reader finds in a table that the writer made. -/
theorem reads {es : List Item} {common personalities : List Std.U32} {ps : List write.Page} {finish : Std.U32}
    {base : Nat} {rows : List Unwind} (good : Divides (common.map (·.val)) es ps)
    (small : (made es common ps personalities finish).length < 2^32) (sorted : Increasing finish.val es)
    (flags : ∀ e ∈ es, e.lsda_off.isSome = hasLsda e.encoding.val)
    (loaded : (es.map entry).mapM (load base (personalities.map (base + ·.val))) = .ok rows) :
    readUnwind base (file (made es common ps personalities finish)) = .ok ⟨rows,base+finish.val⟩ := by
  have words : ∀ l : List Std.U32, ∀ c ∈ l.map (·.val), c < 2^32 := by
    intro l c mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact v.hBounds
  have names : (personalities.map (·.val)).map (base + ·) = personalities.map (base + ·.val) := by simp [Function.comp_def]
  rw [← names] at loaded
  refine MachoLink.Tables.readUnwind_table small finish.hBounds (words common) (words personalities) ?_
    (by rw [rows_cut good]; exact loaded) (ordered_rows sorted.1 sorted.2 loaded)
  exact fun g mem => ⟨(groups_fit good flags g mem).1,(groups_fit good flags g mem).2.1⟩

/-- The regular table's size. -/
def size (entries lsdas personalities : Nat) : Nat :=
  if entries = 0 then 0 else
    28 + 4 * personalities + 12 * ((entries + 510) / 511 + 1) + 8 * lsdas + 8 * ((entries + 510) / 511) + 8 * entries

theorem regular_bodies : ∀ {ps : List write.Page} {es : List Item}, Sums es.length ps →
    (bodies es ps).length = 8 * ps.length + 8 * es.length
  | [], es, h => by have := h.2; simp at this; simp [bodies,cut,this]
  | p :: ps, es, h => by
    have good : Divides [] es (p :: ps) := h.divides
    obtain ⟨_,fits,fit,_⟩ := good
    obtain ⟨c,rfl,pos,_⟩ := h.1 p (by simp)
    have total : c.val + (ps.map count).sum = es.length := h.2
    have rest := regular_bodies (ps := ps) (es := es.drop c.val) ⟨fun p m => h.1 p (by simp [m]),by
      rw [List.length_drop]; omega⟩
    rw [bodies,cut,List.flatMap_cons,List.length_append,group_size fit fits]
    simp only [bodies] at rest
    simp only [count,rest,List.length_drop,List.length_cons]
    omega

theorem made_length {es : List Item} {ps : List write.Page} {personalities : List Std.U32} {finish : Std.U32}
    (some : es ≠ []) (sums : Sums es.length ps) (pages : ps.length = (es.length + 510) / 511) :
    (made es [] ps personalities finish).length =
      size es.length (es.countP (·.lsda_off.isSome)) personalities.length := by
  have rows := rows_cut (common := []) sums.divides
  have pos : es.length ≠ 0 := by simpa using some
  rw [made,table_length,rows,lsdas_length,cut_length]
  change _ + (bodies es ps).length = _
  rw [regular_bodies sums,size,ite_eq_right pos,pages]
  simp
  omega

/-- A table is refused if an offset does not increase or passes the end, or if
the table needs 4 GiB. The rest are written. -/
theorem regular_written (es : Slice Item) (personalities : Slice Std.U32) (finish : Std.U32) :
    ∃ r, regular es personalities finish = ok r ∧
      ((Increasing finish.val es.val ∧
          size es.val.length (es.val.countP (·.lsda_off.isSome)) personalities.val.length < 2^32 ∧
        ∃ out, r = .Ok out ∧ (es.val = [] → out.val = []) ∧
          (es.val ≠ [] → ∃ ps, Sums es.val.length ps ∧ ps.length = (es.val.length + 510) / 511 ∧
            raw out.val = made es.val [] ps personalities.val finish)) ∨
      ¬ (Increasing finish.val es.val ∧
          size es.val.length (es.val.countP (·.lsda_off.isSome)) personalities.val.length < 2^32) ∧
        ∃ why, r = .Err why) := by
  obtain ⟨r,checked,is⟩ := order es finish
  rcases is with ⟨rfl,sorted⟩ | ⟨⟨why,rfl⟩,unsorted⟩
  · by_cases none : es.val = []
    · refine ⟨.Ok (alloc.vec.Vec.new Std.U8),?_,?_⟩
      · refine (Straight.pass checked _).trans ?_
        simp [core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.is_empty,none]
      · exact .inl ⟨sorted,by simp [none,size],_,rfl,fun _ => rfl,fun h => absurd none h⟩
    · obtain ⟨v,paged,sums,pages⟩ := regular_pages (Slice.len es)
      have len : (Slice.len es).val = es.val.length := by simp
      rw [len] at sums pages
      obtain ⟨r,run,is⟩ := UnwindTable.table_written es (Array.to_slice (Std.Array.empty Std.U32)) (alloc.vec.Vec.deref v)
        personalities finish (by rw [deref_val]; exact sums.divides) (Nat.zero_le _) (few sorted)
      have nothing : (Array.to_slice (Std.Array.empty Std.U32)).val = [] := rfl
      rw [deref_val,nothing,made_length none sums pages] at is
      refine ⟨r,?_,?_⟩
      · refine (Straight.pass checked _).trans ?_
        simp [core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.is_empty,none,lift,paged,run]
      · rcases is with ⟨small,out,rfl,is⟩ | ⟨large,rfl⟩
        · exact .inl ⟨sorted,small,out,rfl,fun h => absurd h none,fun _ => ⟨_,sums,pages,is⟩⟩
        · exact .inr ⟨by omega,_,rfl⟩
  · refine ⟨.Err why,?_,.inr ⟨fun h => unsorted h.1,_,rfl⟩⟩
    refine (Straight.pass checked _).trans ?_
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

/-- The reference reader finds the encoder's entries in what it wrote. -/
theorem regular_reads {es : Slice Item} {personalities : Slice Std.U32} {finish : Std.U32} {out : Bytes} {base : Nat}
    {rows : List Unwind} (run : regular es personalities finish = ok (.Ok out)) (some : es.val ≠ [])
    (flags : ∀ e ∈ es.val, e.lsda_off.isSome = hasLsda e.encoding.val)
    (loaded : (es.val.map entry).mapM (load base (personalities.val.map (base + ·.val))) = .ok rows) :
    readUnwind base (file (raw out.val)) = .ok ⟨rows,base+finish.val⟩ := by
  obtain ⟨r,run',is⟩ := regular_written es personalities finish
  rw [run] at run'
  have e : core.result.Result.Ok out = r := by simpa using run'
  subst e
  rcases is with ⟨sorted,small,o,same,_,pages⟩ | ⟨_,why,bad⟩
  · cases same
    obtain ⟨ps,sums,count,is⟩ := pages some
    rw [is]
    refine reads (common := []) sums.divides ?_ sorted flags loaded
    rw [made_length some sums count]; exact small
  · cases bad

/-- The size computed from the counts is the size of the table. -/
theorem size_run (n l p : Std.Usize) (h : l.val ≤ n.val) : ∃ r, regular_size n l p = ok r ∧
    ((size n.val l.val p.val < 2^32 ∧ ∃ z, r = .Ok z ∧ z.val = size n.val l.val p.val) ∨
      2^32 ≤ size n.val l.val p.val ∧ r = .Err write.TOO_LARGE) := by
  by_cases none : n = 0#usize
  · have none' : n.val = 0 := by rw [none]; rfl
    exact ⟨.Ok 0#u32,by simp [regular_size,none],.inl ⟨by simp [size,none'],_,rfl,by simp [size,none']⟩⟩
  have pos : n.val ≠ 0 := fun h => none (UScalar.eq_of_val_eq h)
  have most : ¬ l > n := by change ¬ n.val < l.val; omega
  have value : size n.val l.val p.val = 28 + 4 * p.val + 12 * ((n.val + 510) / 511 + 1) + 8 * l.val +
      8 * ((n.val + 510) / 511) + 8 * n.val := by rw [size,ite_eq_right pos]
  have top : Std.U32.max = 2^32 - 1 := by scalar_tac
  obtain ⟨r1,run1,ok1,err1⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  obtain ⟨r2,run2,ok2,err2⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec l)
  obtain ⟨r3,run3,ok3,err3⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec p)
  unfold regular_size
  rw [ite_eq_right none,ite_eq_right most]
  by_cases s1 : Std.U32.max < n.val
  · have e := err1 s1
    subst e
    exact ⟨_,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans (Straight.pass run3 _)),.inr ⟨by omega,rfl⟩⟩
  obtain ⟨a,e,isa⟩ := ok1 (by omega)
  subst e
  by_cases s2 : Std.U32.max < l.val
  · have e := err2 s2
    subst e
    exact ⟨_,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans (Straight.pass run3 _)),.inr ⟨by omega,rfl⟩⟩
  obtain ⟨b,e,isb⟩ := ok2 (by omega)
  subst e
  by_cases s3 : Std.U32.max < p.val
  · have e := err3 s3
    subst e
    exact ⟨_,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans (Straight.pass run3 _)),.inr ⟨by omega,rfl⟩⟩
  obtain ⟨c,e,isc⟩ := ok3 (by omega)
  subst e
  have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
  have cast : (UScalar.cast .U32 511#usize).val = 511 := by simp
  obtain ⟨d,ceil,isd⟩ := Straight.result (core.num.U32.div_ceil.spec_bounds a (UScalar.cast .U32 511#usize) (by rw [cast]; decide))
  rw [cast,isa] at isd
  have isd : d.val = (n.val + 510) / 511 := by omega
  obtain ⟨y,laid,_,_,_,isy⟩ := layout 0#u32 c d b
  have isy : y.pages.val = 28 + 4 * p.val + 12 * ((n.val + 510) / 511 + 1) + 8 * l.val := by
    rw [isy,isc,isd,isb]; rfl
  obtain ⟨m1,x1,w1,h1⟩ := Straight.times64 8#u64 (core.convert.num.FromU64U32.from d) (by rw [wide]; scalar_tac)
  have h1 : m1.val = 8 * d.val := by rw [h1,wide]; rfl
  obtain ⟨m2,x2,w2,h2⟩ := Straight.plus64 y.pages m1 (by rw [isy,h1]; scalar_tac)
  obtain ⟨m3,x3,w3,h3⟩ := Straight.times64 8#u64 (core.convert.num.FromU64U32.from a) (by rw [wide]; scalar_tac)
  have h3 : m3.val = 8 * a.val := by rw [h3,wide]; rfl
  obtain ⟨m4,x4,w4,h4⟩ := Straight.plus64 m2 m3 (by rw [h2,h3,isy,h1]; scalar_tac)
  have h4 : m4.val = size n.val l.val p.val := by rw [h4,h2,h3,isy,h1,isa,isd,value]
  obtain ⟨r4,run4,ok4,err4⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec m4)
  by_cases s4 : Std.U32.max < m4.val
  · have e := err4 s4
    subst e
    refine ⟨.Err write.TOO_LARGE,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass run3 _).trans ?_)),
      .inr ⟨by omega,rfl⟩⟩
    dsimp only
    simp only [entries_value,lift,step_eq,bind_ok,ceil,laid,x1,w1,x2,w2,x3,w3,x4,w4,run4]
    exact Straight.pass (x := write.TOO_LARGE) rfl _
  · obtain ⟨z,e,isz⟩ := ok4 (by omega)
    subst e
    refine ⟨.Ok z,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass run3 _).trans ?_)),
      .inl ⟨by omega,z,rfl,by rw [isz,h4]⟩⟩
    dsimp only
    simp only [entries_value,lift,step_eq,bind_ok,ceil,laid,x1,w1,x2,w2,x3,w3,x4,w4,run4]
    rfl

theorem regular_sized {es : Slice Item} {personalities : Slice Std.U32} {finish : Std.U32} {out : Bytes} {n l p : Std.Usize}
    (run : regular es personalities finish = ok (.Ok out)) (hn : n.val = es.val.length)
    (hl : l.val = es.val.countP (·.lsda_off.isSome)) (hp : p.val = personalities.val.length) :
    ∃ z, regular_size n l p = ok (.Ok z) ∧ z.val = out.val.length := by
  obtain ⟨r,run',is⟩ := regular_written es personalities finish
  rw [run] at run'
  have e : core.result.Result.Ok out = r := by simpa using run'
  subst e
  rcases is with ⟨sorted,small,o,same,empty,pages⟩ | ⟨_,why,bad⟩
  · cases same
    obtain ⟨r,sized,is⟩ := size_run n l p (by rw [hn,hl]; exact List.countP_le_length)
    rw [hn,hl,hp] at is
    rcases is with ⟨_,z,rfl,isz⟩ | ⟨large,_⟩
    · refine ⟨z,sized,?_⟩
      by_cases some : es.val = []
      · rw [isz,empty some,some]; rfl
      · obtain ⟨ps,sums,count,is⟩ := pages some
        rw [isz,← raw_length,is,made_length some sums count]
    · omega
  · cases bad

#print axioms regular_written
#print axioms regular_reads
#print axioms regular_sized

end UnwindRegular
