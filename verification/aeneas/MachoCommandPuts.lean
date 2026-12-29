import MachoSegmentWords
import MachoRpath
import MachoLinkLoads
import LoopRounds

/-! What the parts of Bald's writer of load commands leave in the file, if they return: the bytes so far, more behind them, and nothing else changed. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoLink.Loads (fields)
open MachoOctets (octets step)
open MachoWriteAt (word32 word64)
open bald_macho_commands
namespace MachoCommandPuts
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The file `out` was `z`, and holds `done_` in front of the cursor now. -/
structure On (z : List UInt8) (out : Slice Std.U8) (off : Std.Usize) (done_ : List UInt8) : Prop where
  bytes : octets out.val = done_ ++ z.drop done_.length
  cursor : off.val = done_.length
  inside : done_.length ≤ z.length

theorem On.size {z out off d} (h : On z out off d) : out.val.length = z.length := by
  have := congrArg List.length h.bytes
  have := h.inside
  simp at *; omega

theorem On.start (out : Slice Std.U8) : On (octets out.val) out 0#usize [] := ⟨by simp,by simp,by simp⟩

/-- Overwriting what is behind the cursor. -/
theorem On.put {z d} {out' : Slice Std.U8} {off' : Std.Usize} {b : List UInt8} (room : d.length + b.length ≤ z.length)
    (at_ : MachoWriteAt.At out' off' (d ++ b) ((z.drop d.length).drop b.length)) : On z out' off' (d ++ b) :=
  ⟨by rw [at_.1,List.drop_drop,List.length_append],by rw [at_.2],by simpa using room⟩

theorem On.as {z out off d e} (h : On z out off d) (is : d = e) : On z out off e := is ▸ h

/-- A sum in either overflow mode. -/
theorem summed {x y z : Std.Usize} (h : x + y = ok z ∨ Std.Usize.wrapping_add x y = z) : z.val = x.val + y.val ∨ z.val < x.val := by
  have small := y.hBounds
  have := x.hBounds
  rcases h with h | rfl
  · have spec := UScalar.add_equiv x y
    rw [h] at spec
    exact .inl spec.2.1
  · rw [Std.Usize.wrapping_add_val_eq]
    by_cases fits : x.val + y.val < UScalar.size .Usize
    · exact .inl (Nat.mod_eq_of_lt fits)
    · right
      have size : UScalar.size .Usize = 2^UScalarTy.Usize.numBits := by simp [UScalar.size,Usize.size,Usize.numBits]
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

theorem put_did {z out off d} (h : On z out off d) {b : Slice Std.U8} {out' off'} (run : bald_macho_core.put out off b = ok (out',off')) :
    On z out' off' (d ++ octets b.val) := by
  have size := h.size
  have cursor := h.cursor
  have inside := h.inside
  by_cases room : d.length + b.val.length ≤ z.length
  · obtain ⟨e,add,wadd,s,back,c,cut,copied,done_⟩ := MachoWriteAt.copy (rest := z.drop d.length) ⟨h.bytes,cursor⟩ b (by simp; omega)
    have is : bald_macho_core.put out off b = ok (back c,e) := by simp only [bald_macho_core.put,add,wadd,lift,bind_ok,cut,uncurry,copied]
    rw [is] at run
    obtain ⟨rfl,rfl⟩ : back c = out' ∧ e = off' := by simpa using run
    exact .put (by simpa using room) (by simpa using done_)
  · exfalso
    unfold bald_macho_core.put at run
    have top : out.val.length ≤ Std.Usize.max := out.property
    have small := off.hBounds
    have bsmall : b.val.length ≤ Std.Usize.max := b.property
    obtain ⟨e,add,run⟩ := step run
    obtain ⟨⟨s,back⟩,cut,_⟩ := step run
    have e_ : e.val = off.val+b.val.length ∨ e.val < off.val := by
      have := summed (x := off) (y := Slice.len b) (z := e) (by first | exact .inl add | exact .inr (by simpa [lift] using add))
      simpa using this
    have lies : off.val ≤ e.val ∧ e.val ≤ out.val.length := by
      by_contra no
      have : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = fail .panic := by
        change core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _ = _
        unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
        rw [ite_eq_right (by simpa using no)]
      rw [this] at cut
      simp at cut
    omega

/-- Numbers of 32 bits as the fields of a record. -/
def words (l : List Std.U32) : List (Nat × Nat) := l.map fun x => (4,x.val)

theorem fields_append (a b : List (Nat × Nat)) : fields (a ++ b) = fields a ++ fields b := by simp [fields]

/-- What a loop leaves if each round keeps an invariant and gets closer to the end. -/
theorem rounds {α β : Type} {body : α → Result (ControlFlow α β)} {keeps : α → Prop} {left : α → Nat} {post : β → Prop}
    (go : ∀ x y, keeps x → body x = ok (.cont y) → keeps y ∧ left y < left x) (stop : ∀ x r, keeps x → body x = ok (.done r) → post r) :
    ∀ x r, keeps x → loop body x = ok r → post r := by
  intro x
  induction n : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro r k run
    cases first : body x with
    | ret c =>
      cases c with
      | done q =>
        rw [LoopRounds.last first] at run
        obtain rfl : q = r := by simpa using run
        exact stop _ _ k first
      | cont y =>
        rw [LoopRounds.more first] at run
        obtain ⟨k',less⟩ := go _ _ k first
        exact ih (left y) (n ▸ less) y rfl r k' run
    | vis => rw [loop.eq_def,first] at run; simp at run
    | div => rw [loop.eq_def,first] at run; simp at run

/-- A loop that writes the bytes of each item. `it n` is the iterator before item `n`, and `good r out off` says that the loop ended well. -/
theorem each {ι β γ : Type} {z d} {l : List γ} {bytes : γ → List UInt8} {it : Nat → ι} {good : β → Slice Std.U8 → Std.Usize → Prop}
    {body : ι × Slice Std.U8 × Std.Usize → Result (ControlFlow (ι × Slice Std.U8 × Std.Usize) β)}
    (go : ∀ n x o f e y, l[n]? = some x → On z o f e → body (it n,o,f) = ok (.cont y) → y.1 = it (n+1) ∧ On z y.2.1 y.2.2 (e ++ bytes x))
    (quits : ∀ n x o f r o' f', l[n]? = some x → body (it n,o,f) = ok (.done r) → ¬ good r o' f')
    (ends : ∀ o f y, body (it l.length,o,f) ≠ ok (.cont y)) (done_ : ∀ o f r o' f', body (it l.length,o,f) = ok (.done r) → good r o' f' → o' = o ∧ f' = f)
    {out off} (h : On z out off d) {r} (run : loop body (it 0,out,off) = ok r) {out' off'} (well : good r out' off') : On z out' off' (d ++ l.flatMap bytes) := by
  suffices ∀ (left n : Nat) out off d, left+n = l.length → On z out off d → loop body (it n,out,off) = ok r → On z out' off' (d ++ (l.drop n).flatMap bytes) from
    by simpa using this l.length 0 out off d (by simp) h run
  clear h run out off d
  intro left
  induction left with
  | zero =>
    intro n out off d n_ h run
    obtain rfl : n = l.length := by omega
    cases first : body (it l.length,out,off) with
    | ret c =>
      cases c with
      | cont y => exact absurd first (ends _ _ _)
      | done q =>
        rw [LoopRounds.last first] at run
        obtain rfl : q = r := by simpa using run
        obtain ⟨rfl,rfl⟩ := done_ _ _ _ _ _ first well
        simpa using h
    | vis => rw [loop.eq_def,first] at run; simp at run
    | div => rw [loop.eq_def,first] at run; simp at run
  | succ left ih =>
    intro n out off d n_ h run
    have inside : n < l.length := by omega
    have here : l[n]? = some l[n] := List.getElem?_eq_getElem inside
    cases first : body (it n,out,off) with
    | ret c =>
      cases c with
      | cont y =>
        obtain ⟨i,o,f⟩ := y
        rw [LoopRounds.more first] at run
        obtain ⟨rfl,k⟩ := go _ _ _ _ _ _ here h first
        rw [List.drop_eq_getElem_cons inside,List.flatMap_cons,← List.append_assoc]
        exact ih (n+1) o f _ (by omega) k run
      | done q =>
        rw [LoopRounds.last first] at run
        obtain rfl : q = r := by simpa using run
        exact absurd well (quits _ _ _ _ _ _ _ here first)
    | vis => rw [loop.eq_def,first] at run; simp at run
    | div => rw [loop.eq_def,first] at run; simp at run

/-- What a part of the file means for the whole. -/
theorem cut_did {z out off d} (h : On z out off d) {e : Std.Usize} {s : Slice Std.U8} {back : Slice Std.U8 → Slice Std.U8}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = ok (s,back)) :
    off.val ≤ e.val ∧ s.val.length = e.val-off.val ∧ ∀ w : Slice Std.U8, w.val.length = s.val.length → On z (back w) e (d ++ octets w.val) := by
  have size := h.size
  have cursor := h.cursor
  have lies : off.val ≤ e.val ∧ e.val ≤ out.val.length := by
    by_contra no
    have : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = fail .panic := by
      change core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _ = _
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      rw [ite_eq_right (by simpa using no)]
    rw [this] at run
    simp at run
  obtain ⟨⟨s',back'⟩,cut,_,len,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨off,e⟩ out lies.1 lies.2)
  have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = ok (s',back') := cut
  rw [cut] at run
  obtain ⟨rfl,rfl⟩ : s' = s ∧ back' = back := by simpa using run
  have len : s'.val.length = e.val-off.val := len
  refine ⟨lies.1,len,fun w w_ => ⟨?_,by simp; omega,by simp; omega⟩⟩
  rw [put,Slice.setSlice!_val]
  change octets (List.setSlice! out.val off.val w.val) = _
  have fits : min w.val.length (out.val.length-off.val) = w.val.length := by omega
  simp only [List.setSlice!,fits,List.take_length,octets,List.map_append,List.map_take,List.map_drop]
  rw [show out.val.map MachoOctets.octet = _ from h.bytes,cursor,List.take_left' rfl,List.drop_append]
  simp [List.drop_drop]

private theorem quadruple {n m : Std.Usize} (h : 4#usize * n = ok m ∨ Std.Usize.wrapping_mul 4#usize n = m) : m.val ≤ 4*n.val := by
  rcases h with h | rfl
  · have spec := UScalar.mul_equiv 4#usize n
    rw [show UScalar.mul 4#usize n = _ from h] at spec
    exact Nat.le_of_eq spec.2.1
  · rw [Std.Usize.wrapping_mul_val_eq]
    exact Nat.mod_le _ _

private theorem loop_did {l : Slice Std.U32} {field field' : Slice Std.U8} (run : bald_macho_core.put_words_loop l field 0#usize 0#usize = ok field') :
    ∃ at_, On (octets field.val) field' at_ (fields (words l.val)) := by
  unfold bald_macho_core.put_words_loop at run
  have top : l.val.length ≤ Std.Usize.max := l.property
  refine rounds (left := fun x => l.val.length - x.2.2.val)
    (keeps := fun x => x.2.2.val ≤ l.val.length ∧ On (octets field.val) x.1 x.2.1 (fields (words (l.val.take x.2.2.val))))
    (post := fun r => ∃ at_, On (octets field.val) r at_ (fields (words l.val))) ?_ ?_ _ field' ⟨by simp,by simpa [words,fields] using On.start field⟩ run
  · rintro ⟨o,f,i⟩ ⟨o',f',i'⟩ ⟨most,k⟩ body
    dsimp only at *
    unfold bald_macho_core.put_words_loop.body at body
    dsimp only at body
    split at body
    · rename_i less
      have less : i.val < l.val.length := by simpa using less
      obtain ⟨x,at_,body⟩ := step body
      obtain ⟨y,get,y_⟩ := Straight.result (Slice.index_usize_spec l i less)
      rw [get] at at_
      obtain rfl : y = x := by simpa using at_
      simp only [lift,bind_ok] at body
      obtain ⟨⟨o1,f1⟩,one,body⟩ := step body
      obtain ⟨j,add,wadd,j_⟩ := Straight.plusSize i 1#usize (by change i.val+1 ≤ _; omega)
      have j_ : j.val = i.val+1 := j_
      simp only [uncurry,add,wadd,bind_ok] at body
      obtain ⟨rfl,rfl,rfl⟩ : o1 = o' ∧ f1 = f' ∧ j = i' := by simpa using body
      refine ⟨⟨by omega,?_⟩,by omega⟩
      have done_ := put_did k one
      rw [word32] at done_
      refine done_.as ?_
      rw [j_,List.take_succ_eq_append_getElem less,words,words,List.map_append,fields_append]
      have y_ : y = l.val[i.val] := y_
      simp [words,fields,y_]
    · simp at body
  · rintro ⟨o,f,i⟩ o' ⟨most,k⟩ body
    dsimp only at *
    unfold bald_macho_core.put_words_loop.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      simp only [lift,bind_ok] at body
      obtain ⟨⟨_,_⟩,_,body⟩ := step body
      first
      | (simp at body; done)
      | (obtain ⟨_,_,body⟩ := step body; simp at body)
    · rename_i more
      have more : ¬ i.val < l.val.length := by simpa using more
      obtain rfl : o = o' := by simpa using body
      rw [List.take_of_length_le (by omega)] at k
      exact ⟨f,k⟩

theorem fields_words (l : List Std.U32) : (fields (words l)).length = 4*l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [words,fields] at ih ⊢; omega

theorem words_did {z out off d} (h : On z out off d) {l : Slice Std.U32} {out' off'} (run : bald_macho_core.put_words out off l = ok (out',off')) :
    On z out' off' (d ++ fields (words l.val)) := by
  unfold bald_macho_core.put_words at run
  obtain ⟨m,m_,run⟩ := step run
  have m_ := quadruple (n := Slice.len l) (m := m) (by first | exact .inl m_ | exact .inr (by simpa [lift] using m_))
  obtain ⟨e,e_,run⟩ := step run
  have e_ := summed (x := off) (y := m) (z := e) (by first | exact .inl e_ | exact .inr (by simpa [lift] using e_))
  obtain ⟨⟨s,back⟩,cut,run⟩ := step run
  obtain ⟨field,looped,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : back field = out' ∧ e = off' := by simpa using run
  obtain ⟨le_,size,puts⟩ := cut_did h cut
  obtain ⟨at_,done_⟩ := loop_did looped
  have inside := done_.inside
  have same := done_.size
  have long := fields_words l.val
  have len : (Slice.len l).val = l.val.length := by simp
  simp only [octets,List.length_map] at inside same
  have bytes := done_.bytes
  rw [List.drop_eq_nil_of_le (by simp only [octets,List.length_map]; omega),List.append_nil] at bytes
  rw [← bytes]
  exact puts field same

theorem zeros_did {z out off d} (h : On z out off d) {n : Std.Usize} {out' off'} (run : bald_macho_core.put_zeros out off n = ok (out',off')) :
    On z out' off' (d ++ List.replicate n.val 0) := by
  unfold bald_macho_core.put_zeros at run
  obtain ⟨e,e_,run⟩ := step run
  have e_ := summed (x := off) (y := n) (z := e) (by first | exact .inl e_ | exact .inr (by simpa [lift] using e_))
  obtain ⟨⟨s,back⟩,cut,run⟩ := step run
  obtain ⟨w,fill,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : back w = out' ∧ e = off' := by simpa using run
  obtain ⟨le_,size,puts⟩ := cut_did h cut
  obtain ⟨w',fill',_,w_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp [core.clone.CloneU8]))
  rw [fill'] at fill
  obtain rfl : w' = w := by simpa using fill
  have w_ : w'.val = List.replicate s.val.length 0#u8 := w_
  have := puts w' (by rw [w_]; simp)
  rw [w_,size,show e.val-off.val = n.val by omega,octets,List.map_replicate] at this
  exact this

/-! ## Commands with a name -/

theorem got {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h


/-- A `?` on a value and on an error. -/
theorem goes {α : Type} (v : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result α Refused) = ok (.Continue v) := rfl

theorem stops {α : Type} (e : Refused) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Refused) = ok (.Break (.Err e)) := rfl

theorem fails (e : Refused) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame Refused) (.Err e) =
    ok (.Err e) := Straight.pass (x := e) rfl _

theorem string_bytes {s : String} {b : Str} (h : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow s = ok b) :
    octets b.val = s.toByteArray.data.toList := by
  unfold alloc.string.String.Insts.CoreBorrowBorrowStr.borrow at h
  dsimp only at h
  split at h
  · rename_i fits
    have e : Slice.from _ fits = b := got h
    subst e
    simp only [Slice.from_val,octets,List.map_map]
    conv => rhs; rw [← List.map_id s.toByteArray.data.toList]
    exact List.map_congr_left fun c _ => rfl
  · simp at h

theorem sized {head : Std.U32} {len : Std.Usize} {field : Str} {n : Std.U32} (run : string_size head len field = ok (.Ok n)) :
    n.val = MachoLink.Loads.room head.val len.val ∧ len.val < 2^32 := by
  unfold string_size at run
  obtain ⟨r,conv,fits,over⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec len)
  rw [conv] at run
  by_cases small : len.val ≤ Std.U32.max
  · obtain ⟨x,rfl,x_⟩ := fits small
    obtain ⟨o,pad,o_⟩ := MachoRpath.size_exact head x
    simp only [bind_ok,pad] at run
    cases o with
    | none => simp [core.option.Option.ok_or] at run
    | some m =>
      obtain rfl : m = n := by simpa [core.option.Option.ok_or] using run
      exact ⟨by rw [o_,x_]; rfl,by scalar_tac⟩
  · obtain rfl := over (by omega)
    simp at run

/-- The words before a name, the name, and zeros up to the size that the words say. -/
theorem padded_did {z d} {o1 o2 o3 : Slice Std.U8} {f0 f1 f2 f3 : Std.Usize} {o0 : Slice Std.U8} (h : On z o0 f0 d) {l : Slice Std.U32} {name_ : Slice Std.U8} {n : Std.Usize}
    (first : bald_macho_core.put_words o0 f0 l = ok (o1,f1)) (then_ : bald_macho_core.put o1 f1 name_ = ok (o2,f2))
    (last : bald_macho_core.put_zeros o2 f2 n = ok (o3,f3)) {code : Nat} {rest : List (Nat × Nat)}
    (l_ : words l.val = [(4,code),(4,MachoLink.Loads.room (12+MachoLink.Loads.widths rest) name_.val.length),(4,12+MachoLink.Loads.widths rest)] ++ rest)
    (n_ : n.val = MachoLink.Loads.room (12+MachoLink.Loads.widths rest) name_.val.length-(12+MachoLink.Loads.widths rest)-name_.val.length) :
    On z o3 f3 (d ++ MachoLink.Loads.named code rest (octets name_.val)) := by
  refine (zeros_did (put_did (words_did h first) then_) last).as ?_
  rw [l_,n_]
  simp [MachoLink.Loads.named]

theorem small_sum {head n : Std.U32} {len : Std.Usize} (big : head.val + len.val + 9 < 2^32) (c : n.val = len.val) :
    ∃ a b size, head + n = ok a ∧ Std.U32.wrapping_add head n = a ∧ a + 1#u32 = ok b ∧ Std.U32.wrapping_add a 1#u32 = b ∧
      bald_macho_core.align_command_size b = ok size ∧ size.val = MachoLink.Loads.room head.val len.val := by
  obtain ⟨a,add1,wadd1,a_⟩ := Straight.plus32 head n (by scalar_tac)
  obtain ⟨b,add2,wadd2,b_⟩ := Straight.plus32 a 1#u32 (by change _+1 ≤ _; scalar_tac)
  have b_ : b.val = a.val+1 := b_
  obtain ⟨size,align,size_⟩ := MachoRpath.align_exact b (by omega)
  exact ⟨a,b,size,add1,wadd1,add2,wadd2,align,by rw [size_,b_,a_,c]; rfl⟩

theorem rest_size {head : Std.Usize} {n : Std.U32} {len : Std.Usize} (n_ : n.val = MachoLink.Loads.room head.val len.val) :
    ∃ a b, UScalar.cast .Usize n - head = ok a ∧ Std.Usize.wrapping_sub (UScalar.cast .Usize n) head = a ∧ a - len = ok b ∧
      Std.Usize.wrapping_sub a len = b ∧ b.val = MachoLink.Loads.room head.val len.val-head.val-len.val := by
  have wide : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  have ⟨_,past,_⟩ := MachoLink.Loads.room_mod head.val len.val
  obtain ⟨a,sub1,wsub1,a_⟩ := Straight.minusSize (UScalar.cast .Usize n) head (by omega)
  obtain ⟨b,sub2,wsub2,b_⟩ := Straight.minusSize a len (by omega)
  exact ⟨a,b,sub1,wsub1,sub2,wsub2,by omega⟩

/-- What Bald writes for a use of a library. -/
def codeOf (u : bald_macho_core.DylibUse) : Nat :=
  if u.reexport then 0x8000001f else if u.upward then 0x80000023 else if u.weak then 0x80000018 else 0xc

theorem library_did {z out off d} (h : On z out off d) {title : Str} {u : bald_macho_core.DylibUse} {v : Std.U32 × Std.U32} {out' off'}
    (run : bald_macho_core.put_load_dylib_kind out off title u v = ok (out',off')) (small : title.val.length + 40 < 2^32) :
    On z out' off' (d ++ MachoLink.Loads.named (codeOf u) [(4,2),(4,v.2.val),(4,v.1.val)] (octets title.val)) := by
  have cast_ : (UScalar.cast .U32 (Slice.len title) : Std.U32).val = title.val.length := by
    rw [UScalar.cast_val_eq]; simp; omega
  obtain ⟨a,b,size,add1,wadd1,add2,wadd2,align,size_⟩ := small_sum (head := 24#u32) (n := UScalar.cast .U32 (Slice.len title)) (len := Slice.len title)
    (by simp; omega) (by simpa using cast_)
  obtain ⟨e,f,sub1,wsub1,sub2,wsub2,f_⟩ := rest_size (head := 24#usize) (n := size) (len := Slice.len title) size_
  unfold bald_macho_core.put_load_dylib_kind at run
  have run := (Straight.pass (x := (title : Slice Std.U8)) rfl _).symm.trans run
  simp only [lift,bind_ok,add1,wadd1,add2,wadd2,align,sub1,wsub1,sub2,wsub2,uncurry] at run
  obtain ⟨c,code,run⟩ := step run
  have c_ : c.val = codeOf u := by
    revert code
    unfold codeOf
    split
    · intro h; rw [← got h]; simp [bald_macho_types.LC_REEXPORT_DYLIB]
    · split
      · intro h; rw [← got h]; simp [bald_macho_types.LC_LOAD_UPWARD_DYLIB,bald_macho_types.LC_REQ_DYLD]
      · split
        · intro h; rw [← got h]; simp [bald_macho_types.LC_LOAD_WEAK_DYLIB,bald_macho_types.LC_REQ_DYLD]
        · intro h; rw [← got h]; simp [bald_macho_types.LC_LOAD_DYLIB]
  obtain ⟨⟨o1,f1⟩,first,run⟩ := step run
  obtain ⟨⟨o2,f2⟩,then_,last⟩ := step run
  refine padded_did h first then_ last ?_ ?_
  · simp [words,c_,size_,MachoLink.Loads.widths,Array.to_slice]
  · simpa [MachoLink.Loads.widths] using f_

theorem runpath_did {z out off d} (h : On z out off d) {title : Slice Std.U8} {out' off'}
    (run : bald_macho_core.put_rpath out off title = ok (out',off')) (small : title.val.length + 40 < 2^32) :
    On z out' off' (d ++ MachoLink.Loads.named 0x8000001c [] (octets title.val)) := by
  have cast_ : (UScalar.cast .U32 (Slice.len title) : Std.U32).val = title.val.length := by
    rw [UScalar.cast_val_eq]; simp; omega
  obtain ⟨a,b,size,add1,wadd1,add2,wadd2,align,size_⟩ := small_sum (head := 12#u32) (n := UScalar.cast .U32 (Slice.len title)) (len := Slice.len title)
    (by simp; omega) (by simpa using cast_)
  obtain ⟨e,f,sub1,wsub1,sub2,wsub2,f_⟩ := rest_size (head := 12#usize) (n := size) (len := Slice.len title) size_
  unfold bald_macho_core.put_rpath at run
  simp only [lift,bind_ok,add1,wadd1,add2,wadd2,align,sub1,wsub1,sub2,wsub2,uncurry] at run
  obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
  obtain ⟨⟨o2,f2⟩,p2,run⟩ := step run
  obtain ⟨⟨o3,f3⟩,p3,run⟩ := step run
  obtain ⟨⟨o4,f4⟩,p4,run⟩ := step run
  refine (zeros_did (put_did (put_did (put_did (put_did h p1) p2) p3) p4) run).as ?_
  have code : bald_macho_types.LC_RPATH.val = 0x8000001c := by simp [bald_macho_types.LC_RPATH,bald_macho_types.LC_REQ_DYLD]
  have f_ : f.val = MachoLink.Loads.room 12 title.val.length-12-title.val.length := by simpa using f_
  have size_ : size.val = MachoLink.Loads.room 12 title.val.length := by simpa using size_
  rw [word32,word32,word32,code,size_,f_]
  simp [MachoLink.Loads.named,MachoLink.Loads.widths,fields]

theorem name_did {z out off d} (h : On z out off d) {code : Std.U32} {title : Slice Std.U8} {field : Str} {out' off'}
    (run : put_name out off code title field = ok (.Ok (),out',off')) : On z out' off' (d ++ MachoLink.Loads.named code.val [] (octets title.val)) := by
  unfold put_name at run
  obtain ⟨r,size,run⟩ := step run
  cases r with
  | Err e =>
    simp only [stops,fails,bind_ok] at run
    simp at run
  | Ok n =>
    obtain ⟨n_,_⟩ := sized size
    obtain ⟨e,f,sub1,wsub1,sub2,wsub2,f_⟩ := rest_size (head := 12#usize) (n := n) (len := Slice.len title) n_
    simp only [goes,lift,bind_ok,sub1,wsub1,sub2,wsub2,uncurry] at run
    obtain ⟨⟨o1,f1⟩,first,run⟩ := step run
    obtain ⟨⟨o2,f2⟩,then_,run⟩ := step run
    obtain ⟨⟨o3,f3⟩,last,run⟩ := step run
    obtain ⟨-,rfl,rfl⟩ : True ∧ o3 = out' ∧ f3 = off' := by simpa using run
    refine padded_did h first then_ last ?_ ?_
    · simpa [words,MachoLink.Loads.widths,Array.to_slice] using n_
    · simpa [MachoLink.Loads.widths] using f_

#print axioms library_did
#print axioms runpath_did
#print axioms name_did

end MachoCommandPuts
