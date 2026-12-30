import MachoInputSections

/-! The symbol table. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_object_checks
open bald_macho_types (Nlist64 SymtabCommand)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
-- Some steps are needed in only one of the two overflow modes.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- The rows of the table, before the one at `i`. -/
structure RowsFrom (d : List Std.U8) (start n i : Nat) (it : core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) bald_macho_read.symbols.closure) : Prop where
  room : start + 16*n ≤ d.length
  stop : it.iter.end.val = n
  begin_ : it.iter.start.val = i
  wide : it.f.1 = false
  data : it.f.2.1.val = d
  first : it.f.2.2.val = start

abbrev rows_next := core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
  (bald_macho_read.symbols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultNlist64Error (σ := σ))

theorem rows_next_ok (pods : Pods σ) {d : List Std.U8} {start n i : Nat} {it it' o} (at_ : RowsFrom d start n i it) (h : rows_next (σ := σ) it = ok (o,it')) :
    (o = none ∧ n ≤ i) ∨ i < n ∧ ((∃ e, o = some (.Err e)) ∨ ∃ y, o = some (.Ok y) ∧ RowOf (field d (start+16*i) 16) y ∧ RowsFrom d start n (i+1) it') := by
  obtain ⟨it,f1,f2,f3⟩ := it
  obtain ⟨room,stop,begin_,rfl,rfl,first⟩ := at_
  unfold rows_next core.iter.adapters.map.Map.next at h
  peel h with x go
  obtain ⟨y,it1⟩ := x
  rcases ParseRun.range_ok go with ⟨rfl,past⟩ | ⟨rfl,lt,stop1,next⟩
  · cases same h
    exact .inl ⟨rfl,by simp only at past stop begin_; omega⟩
  · simp only at lt stop1 next stop begin_ room first
    refine .inr ⟨by omega,?_⟩
    peel h with z run
    obtain ⟨r,f⟩ := z
    cases same h
    unfold bald_macho_read.symbols.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultNlist64Error.call_mut at run
    simp only [Bool.false_eq_true,ite_false] at run
    peel run with a times
    have times : a.val = it.start.val * 16 := by
      have : a.val = it.start.val * (16#usize : Std.Usize).val := by
        first
        | exact ParseRun.times times
        | exact ParseRun.scaled times (Nat.le_trans (by simp; omega) f2.property)
      simpa using this
    peel run with p sum
    have sum : p.val = f3.val + a.val := by sum sum under f2.len
    peel run with r1 read
    cases same run
    cases r with
    | Err e => exact .inl ⟨e,rfl⟩
    | Ok sc =>
      obtain ⟨_,is⟩ := read_ok pods.row read
      refine .inr ⟨sc,rfl,?_,room,by rw [stop1]; exact stop,by simp only; omega,rfl,rfl,first⟩
      rwa [show start+16*i = p.val by omega]

/-- One row after another, from row `i` on. -/
def Rowed (d : List Std.U8) (start n i : Nat) (t t' : List Nlist64) : Prop :=
  ∃ more, t' = t ++ more ∧ more.length = n-i ∧ ∀ (k : Nat) (y : Nlist64), more[k]? = some y → RowOf (field d (start+16*(i+k)) 16) y

theorem rows_loop (pods : Pods σ) {nm : Str} {d : List Std.U8} {start n : Nat} : ∀ (m i : Nat) {it} {t t' : alloc.vec.Vec Nlist64} {o b}, n - i = m →
    RowsFrom d start n i it → read_symbols_loop (σ := σ) it nm t = ok (o,t',b) → (∃ e, o = .Err e) ∨ o = .Ok () ∧ Rowed d start n i t.val t'.val := by
  intro m
  induction m with
  | zero =>
    intro i it t t' o b left at_ h
    unfold read_symbols_loop at h
    rw [loop] at h
    peel h with c step
    unfold read_symbols_loop.body at step
    peel step with x go
    obtain ⟨y,it1⟩ := x
    rcases rows_next_ok pods at_ go with ⟨rfl,_⟩ | ⟨lt,_⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,[],by simp,by simp [left],by simp⟩
    · omega
  | succ m ih =>
    intro i it t t' o b left at_ h
    unfold read_symbols_loop at h
    rw [loop] at h
    peel h with c step
    unfold read_symbols_loop.body at step
    peel step with x go
    obtain ⟨y,it1⟩ := x
    rcases rows_next_ok pods at_ go with ⟨_,past⟩ | ⟨lt,⟨e,rfl⟩ | ⟨y,rfl,is,more⟩⟩
    · omega
    · peel step with cf tried
      rcases branched.mp tried with ⟨_,no,_⟩ | ⟨_,_,rfl⟩
      · cases no
      · dsimp only at step
        peel step with r3 back
        cases same step
        cases same h
        obtain ⟨e,rfl⟩ := residual_is back
        exact .inl ⟨e,rfl⟩
    · peel step with cf tried
      rcases branched.mp tried with ⟨_,same_,rfl⟩ | ⟨_,no,_⟩
      case inr => cases no
      cases same_
      dsimp only at step
      peel step with i1 bits
      have goes : ∀ {step : Result _}, step = ok c → (step = do let t1 ← alloc.vec.Vec.push t y; ok (cont (it1,t1))) →
          (∃ e, o = .Err e) ∨ o = .Ok () ∧ Rowed d start n i t.val t'.val := by
        rintro _ step rfl
        peel step with t1 push
        cases same step
        have push := pushed push
        rcases ih (i+1) (by omega) more h with bad | ⟨none_,more,ht,long,each⟩
        · exact .inl bad
        · refine .inr ⟨none_,y :: more,by rw [ht,push]; simp,by simp; omega,?_⟩
          intro k s1 at_
          cases k with
          | zero => cases at_; exact is
          | succ k => rw [show i+(k+1) = i+1+k by omega]; exact each k s1 (by simpa using at_)
      split at step
      · peel step with i2 both
        peel step with i3 kind
        split at step
        · peel step with a t1
          peel step with a1 t2
          peel step with e t3
          cases same step
          cases same h
          exact .inl ⟨_,rfl⟩
        · exact goes step rfl
      · exact goes step rfl

theorem symbols_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {table : SymtabCommand} {t t' : alloc.vec.Vec Nlist64}
    (h : read_symbols (σ := σ) nm d table false t = ok (.Ok (),t')) :
    table.symoff.val + 16*table.nsyms.val ≤ d.val.length ∧ Rowed d.val table.symoff.val table.nsyms.val 0 t.val t'.val := by
  unfold read_symbols at h
  peel h with n wide
  obtain rfl := same wide
  peel h with s wide1
  obtain rfl := same wide1
  peel h with x open_
  replace h := bind_ok.mp h
  obtain ⟨_,go,h⟩ := h
  rcases branched.mp go with ⟨it,rfl,rfl⟩ | ⟨_,_,rfl⟩
  case inr =>
    dsimp only at h
    peel h with r1 back
    cases same h
    exact (residual_ok back).elim
  unfold bald_macho_read.symbols at open_
  simp only [Bool.false_eq_true,ite_false] at open_
  peel open_ with r2 bound
  pass open_ with e is
  subst is
  obtain ⟨sum,le⟩ := array_ok bound
  rw [widened,widened] at sum
  have room : table.symoff.val + 16*table.nsyms.val ≤ d.val.length := by simp at sum; omega
  refine ⟨room,?_⟩
  peel open_ with m map
  cases same open_
  cases same map
  dsimp only at h
  peel h with t1 reserve
  have reserve : t = t1 := by simpa [alloc.vec.Vec.reserve] using reserve
  subst reserve
  peel h with z run
  obtain ⟨r3,t2,b⟩ := z
  replace h : ok (r3,t2) = ok (core.result.Result.Ok (),t') := by cases b <;> exact h
  rcases rows_loop pods _ 0 rfl ⟨room,by rw [widened],rfl,rfl,rfl,by rw [widened]⟩ run with ⟨e,rfl⟩ | ⟨rfl,added_⟩
  · cases same h
  · cases same h
    exact added_

#print axioms symbols_ok

end MachoInput
