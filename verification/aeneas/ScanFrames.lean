import ScanRows

/-! How GC's scan divides an .eh_frame section: the relocations of each record, the words that it notes
for an FDE, and the symbols that a CIE hands to its FDEs. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows
namespace ScanFrames
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S R : Type}

theorem split {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The first round of a loop with a result. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    (∃ x', body x = ok (.cont x') ∧ loop body x' = ok y) ∨ body x = ok (.done y) := by
  cases first : body x with
  | vis e k => rw [loop.eq_1,first] at h; simp at h
  | div => rw [loop.eq_1,first] at h; simp at h
  | ret c =>
    cases c with
    | cont x' => exact .inl ⟨x',rfl,by rwa [LoopRounds.more first] at h⟩
    | done z => rw [LoopRounds.last first] at h; exact .inr (by rw [ok_injective h])

theorem row_at (row : Row R) {rows : List R} {rs : List bald_elf_abi.Rela} (all : Rows row rows rs) {i : Nat} {x : R}
    (h : rows[i]? = some x) : ∃ r, rs[i]? = some r ∧ row.rela x = ok r := by
  induction all generalizing i with
  | nil => simp at h
  | @cons a b xs bs first _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at h ⊢; exact ⟨b,rfl,h ▸ first⟩
    | succ i => simpa using ih (by simpa using h)

theorem indexed {α : Type} {xs : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize xs i = ok x) : xs.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y there
    rw [ok_injective h] at there
    simpa using there

/-- The next index, with and without overflow checks. -/
theorem next_ (index : Std.Usize) (h : index.val < Std.Usize.max) :
    ∃ up, index + 1#usize = ok up ∧ Std.Usize.wrapping_add index 1#usize = up ∧ up.val = index.val + 1 := by
  obtain ⟨up,plus,wrap,value⟩ := Straight.plusSize index 1#usize (by simp; omega)
  exact ⟨up,plus,wrap,value⟩

/-- The scan skips exactly the relocations below the offset that come first. -/
theorem first_exact (row : Row R) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (offset : Std.Usize) :
    ∀ (n : Nat) (index i : Std.Usize), rows.val.length - index.val = n → index.val ≤ rows.val.length →
      first_from row rows index offset = ok i →
      index.val ≤ i.val ∧ i.val ≤ rows.val.length ∧ (∀ j r, index.val ≤ j → j < i.val → rs[j]? = some r → r.r_offset.val < offset.val) ∧
        ∀ r, rs[i.val]? = some r → offset.val ≤ r.r_offset.val
  | n,index,i,left,inside,run => by
    unfold first_from first_from_loop at run
    have wide : (UScalar.cast .U64 offset : Std.U64).val = offset.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (offset.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by
        change System.Platform.numBits ≤ 64; have := System.Platform.numBits_eq; omega)))
    have size : (Slice.len rows).val = rows.val.length := by simp
    have length : rows.val.length = rs.length := all.length_eq
    have limit : rows.val.length ≤ Std.Usize.max := rows.property
    by_cases more : index.val < rows.val.length
    · rcases round run with ⟨next,body,rest⟩ | body
      · simp only [first_from_loop.body,UScalar.lt_equiv,size,more,ite_true] at body
        obtain ⟨x,here,body⟩ := split body
        obtain ⟨r,reads,body⟩ := split body
        obtain ⟨r',at_,reads'⟩ := row_at row all (indexed here)
        rw [reads] at reads'
        obtain rfl := ok_injective reads'
        simp only [lift,bind_ok,wide] at body
        by_cases below : r.r_offset.val < offset.val
        · simp only [below,ite_true] at body
          obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
          simp only [plus,wrap,lift,bind_ok] at body
          obtain rfl : up = next := ControlFlow.cont.inj (ok_injective body)
          obtain ⟨le,bound,low,high⟩ := first_exact row rows rs all offset (n-1) up i (by omega) (by omega)
            (by unfold first_from first_from_loop; exact rest)
          refine ⟨by omega,bound,fun j q from_ upto hit => ?_,high⟩
          by_cases first : j = index.val
          · subst first
            rw [at_] at hit
            exact Option.some.inj hit ▸ below
          · exact low j q (by omega) upto hit
        · simp only [below,ite_false] at body
          cases ok_injective body
      · simp only [first_from_loop.body,UScalar.lt_equiv,size,more,ite_true] at body
        obtain ⟨x,here,body⟩ := split body
        obtain ⟨r,reads,body⟩ := split body
        obtain ⟨r',at_,reads'⟩ := row_at row all (indexed here)
        rw [reads] at reads'
        obtain rfl := ok_injective reads'
        simp only [lift,bind_ok,wide] at body
        by_cases below : r.r_offset.val < offset.val
        · simp only [below,ite_true] at body
          obtain ⟨up,plus,wrap,-⟩ := next_ index (by omega)
          simp only [plus,wrap,lift,bind_ok] at body
          cases ok_injective body
        · simp only [below,ite_false] at body
          obtain rfl := ControlFlow.done.inj (ok_injective body)
          exact ⟨le_rfl,inside,fun j _ a b => absurd b (by omega),fun q hit => by
            rw [at_] at hit; exact Option.some.inj hit ▸ Nat.le_of_not_lt below⟩
    · have body : first_from_loop.body row rows offset index = ok (.done index) := by
        simp only [first_from_loop.body,UScalar.lt_equiv,size,more,ite_false]
      rw [LoopRounds.last body] at run
      obtain rfl := ok_injective run
      exact ⟨le_rfl,inside,fun j _ a b => absurd b (by omega),fun q hit => by
        have := (List.getElem?_eq_some_iff.mp hit).1; omega⟩
  termination_by n => n
  decreasing_by omega

/-- Where a sink keeps the words about FDEs. -/
structure Stream (sink : Sink S) (words : S → List Nat) : Prop where
  fde : ∀ s w s', sink.fde s w = ok s' → words s' = words s ++ [w.val]
  fdes : ∀ s ws s', sink.fdes s ws = ok s' → words s' = words s ++ ws.val.map (·.val)
  referenced : ∀ s n s', sink.referenced s n = ok s' → words s' = words s
  personality : ∀ s n s', sink.personality s n = ok s' → words s' = words s

/-- The symbols of the relocations in this range. -/
def symbols (rs : List bald_elf_abi.Rela) (start stop : Nat) : List Nat := ((rs.drop start).take (stop - start)).map symbolOf

theorem symbols_next {rs : List bald_elf_abi.Rela} {start stop : Nat} {r} (h : rs[start]? = some r) (more : start < stop) :
    symbols rs start stop = symbolOf r :: symbols rs (start+1) stop := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp h
  unfold symbols
  rw [List.drop_eq_getElem_cons inside,show stop - start = (stop - (start+1)) + 1 by omega,List.take_succ_cons,List.map_cons,is]

private theorem rest_exact (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words) (rows : Slice R)
    (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (stop : Std.Usize) :
    ∀ (n : Nat) (s s' : S) (index : Std.Usize), stop.val - index.val = n → scan_fde_loop0 row sink rows stop s index = ok s' →
      words s' = words s ++ symbols rs index.val stop.val
  | n,s,s',index,left,run => by
    unfold scan_fde_loop0 at run
    have limit : stop.val ≤ Std.Usize.max := by scalar_tac
    by_cases more : index.val < stop.val
    · obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
      rcases round run with ⟨⟨s2,i2⟩,body,rest⟩ | body
      all_goals
        simp only [scan_fde_loop0.body,UScalar.lt_equiv,more,ite_true] at body
        obtain ⟨x,here,body⟩ := split body
        obtain ⟨r,reads,body⟩ := split body
        obtain ⟨r',at_,reads'⟩ := row_at row all (indexed here)
        rw [reads] at reads'
        obtain rfl := ok_injective reads'
        obtain ⟨k,sym,is⟩ := sym_exact r
        rw [sym,bind_ok] at body
        obtain ⟨s1,put,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
      · have both := ControlFlow.cont.inj (ok_injective body)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
        rw [rest_exact row stream rows rs all stop (n-1) s1 s' up (by omega) (by unfold scan_fde_loop0; exact rest),
          stream.fde _ _ _ put,is,value,symbols_next at_ more]
        simp
      · cases ok_injective body
    · have body : scan_fde_loop0.body row sink rows stop s index = ok (.done s) := by
        simp only [scan_fde_loop0.body,UScalar.lt_equiv,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      obtain rfl := ok_injective run
      simp [symbols,show stop.val - index.val = 0 by omega]
  termination_by n => n
  decreasing_by omega

private theorem quiet (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words)
    (obj : bald_input_types.ObjectFile) (first : Std.Usize) (rows : Slice R) (stop : Std.Usize) :
    ∀ (n : Nat) (s s' : S) (index : Std.Usize), stop.val - index.val = n → scan_fde_loop1 row sink obj first rows stop s index = ok s' →
      words s' = words s
  | n,s,s',index,left,run => by
    unfold scan_fde_loop1 at run
    have limit : stop.val ≤ Std.Usize.max := by scalar_tac
    by_cases more : index.val < stop.val
    · obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
      rcases round run with ⟨⟨s2,i2⟩,body,rest⟩ | body
      all_goals
        simp only [scan_fde_loop1.body,UScalar.lt_equiv,more,ite_true] at body
        obtain ⟨x,here,body⟩ := split body
        obtain ⟨r,reads,body⟩ := split body
        obtain ⟨k,sym,body⟩ := split body
        simp only [lift,bind_ok] at body
        obtain ⟨s1,put,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
      · have both := ControlFlow.cont.inj (ok_injective body)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
        rw [quiet row stream obj first rows stop (n-1) s1 s' up (by omega) (by unfold scan_fde_loop1; exact rest)]
        split at put
        · split at put
          · exact stream.referenced _ _ _ put
          · rw [ok_injective put]
        · rw [ok_injective put]
      · cases ok_injective body
    · have body : scan_fde_loop1.body row sink obj first rows stop s index = ok (.done s) := by
        simp only [scan_fde_loop1.body,UScalar.lt_equiv,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      obtain rfl := ok_injective run
      rfl
  termination_by n => n
  decreasing_by omega

/-- An FDE that names just a local function adds no words. All others with a PC contribute their function, the number
of other symbols, their own ones and those of their CIE. -/
theorem fde_exact (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words) (obj : bald_input_types.ObjectFile)
    (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (start stop : Std.Usize) (personality : Slice Std.U32)
    (some_ : start.val < stop.val) (few : stop.val - start.val + personality.val.length < 2^32) {s s' : S}
    (run : scan_fde row sink obj rows start stop personality s = ok s') :
    ∃ r, rs[start.val]? = some r ∧ words s' =
      if stop.val = start.val + 1 ∧ personality.val.length = 0 ∧ symbolOf r < obj.first_global.val then words s
      else words s ++ [symbolOf r,stop.val - start.val - 1 + personality.val.length] ++
      symbols rs (start.val+1) stop.val ++ personality.val.map (·.val) := by
  have limit : stop.val ≤ Std.Usize.max := by scalar_tac
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have length : (Slice.len personality).val = personality.val.length := by simp
  unfold scan_fde at run
  obtain ⟨x,here,run⟩ := split run
  obtain ⟨r,reads,run⟩ := split run
  obtain ⟨r',at_,reads'⟩ := row_at row all (indexed here)
  rw [reads] at reads'
  obtain rfl := ok_injective reads'
  obtain ⟨k,sym,is⟩ := sym_exact r
  rw [sym,bind_ok] at run
  obtain ⟨d,sub,wsub,dv⟩ := Straight.minusSize stop start (by omega)
  obtain ⟨e,sub1,wsub1,ev⟩ := Straight.minusSize d 1#usize (by simp; omega)
  have ev : e.val = d.val - 1 := ev
  obtain ⟨f,add,wadd,fv⟩ := Straight.plusSize e (Slice.len personality) (by omega)
  obtain ⟨up,plus,wrap,value⟩ := next_ start (by omega)
  simp only [sub,wsub,sub1,wsub1,add,wadd,plus,wrap,lift,bind_ok] at run
  obtain ⟨skip,guard,run⟩ := split run
  have skipped : skip = true ↔ stop.val = start.val + 1 ∧ personality.val.length = 0 ∧ symbolOf r < obj.first_global.val := by
    have pc : (UScalar.cast .Usize k : Std.Usize).val = symbolOf r := by rw [← is]; simp
    have zero : f = 0#usize ↔ f.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [zero] at guard
    split at guard
    · obtain rfl := ok_injective guard
      rw [decide_eq_true_eq,UScalar.lt_equiv,pc]
      omega
    · obtain rfl := ok_injective guard
      simp only [Bool.false_eq_true,false_iff]
      omega
  refine ⟨r,at_,?_⟩
  simp only [← skipped]
  split <;> rename_i condition
  · rw [ite_eq_left condition] at run
    rw [ok_injective run]
  rw [ite_eq_right condition] at run
  obtain ⟨s1,one_,run⟩ := split run
  obtain ⟨s2,two,run⟩ := split run
  obtain ⟨s3,rest,run⟩ := split run
  obtain ⟨s4,more,run⟩ := split run
  have count : (UScalar.cast .U32 f : Std.U32).val = stop.val - start.val - 1 + personality.val.length := by
    rw [UScalar.cast_val_eq]
    exact (Nat.mod_eq_of_lt (show f.val < 2^32 by omega)).trans (by omega)
  rw [quiet row stream obj _ rows stop _ _ _ _ rfl run,stream.fdes _ _ _ more,rest_exact row stream rows rs all stop _ _ _ _ rfl rest,
    stream.fde _ _ _ two,stream.fde _ _ _ one_,is,count,value]
  simp

#print axioms first_exact
#print axioms fde_exact
end ScanFrames
