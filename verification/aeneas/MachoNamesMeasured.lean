import MachoObjectChecks
import LoopRounds
import Straight

/-! What Bald keeps of each symbol's name when it parses an object: the length, the first byte and the hash are those of the name's own bytes. So names with the same bytes have the same hash,
wherever they come from, which the tables of names rely on (`MachoNameNumbers.Named`). -/
open Aeneas Aeneas.Std Result bald_macho_object_checks
open bald_macho_types (Nlist64)
namespace MachoNamesMeasured
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The bytes of the name at an offset of the string table, up to the next NUL. An offset of zero means no name. -/
def text (strings : List Std.U8) (offset : Nat) : List Std.U8 := if offset = 0 then [] else (strings.drop offset).takeWhile (· != 0#u8)

/-- What is kept of a symbol. -/
structure Kept (strings : List Std.U8) (y : Nlist64) (length : Std.U32) (first : Std.U8) (hash : Std.U64) : Prop where
  length : length.val = (text strings y.n_strx.val).length
  first : first = (text strings y.n_strx.val).headD 0#u8
  hash : ∃ s : Slice Std.U8, s.val = text strings y.n_strx.val ∧ bald_name_table.hash_bytes s = ok hash

theorem wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by scalar_tac : x.val < 2^32) (by rcases System.Platform.numBits_eq with e | e <;> simp [e]))

/-- `text_at`. -/
theorem text_is {strings : Slice Std.U8} {start : Std.Usize} (some_ : start.val ≠ 0) (ends : 0#u8 ∈ strings.val.drop start.val) :
    ∃ s : Slice Std.U8, text_at strings start = ok s ∧ s.val = text strings.val start.val := by
  have inside : start.val ≤ strings.val.length := by
    by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at ends; cases ends
  have found : (strings.val.drop start.val).findIdx (· == 0#u8) < (strings.val.drop start.val).length := List.findIdx_lt_length_of_exists ⟨_,ends,by simp⟩
  have drops : (strings.drop start).val = strings.val.drop start.val := by simp
  have zero : (fun a : Std.U8 => !(a != 0#u8)) = fun a => a == 0#u8 := by funext a; simp [bne]
  have cut : (Slice.drop strings start).val.takeWhile (· != 0#u8) = (Slice.drop strings start).val.take ((Slice.drop strings start).val.findIdx (· == 0#u8)) := by
    rw [List.takeWhile_eq_take_findIdx_not,zero]
  rw [← drops] at found
  generalize whole : Slice.drop strings start = rest at *
  have run : memchr_1.memchr.memchr 0#u8 rest = ok (some (Usize.ofNatCore (rest.val.findIdx (· == 0#u8)) (by have := found.le.trans rest.property; scalar_tac))) := by
    unfold memchr_1.memchr.memchr; rw [dite_eq_left found]
  refine ⟨Slice.from (rest.val.take (rest.val.findIdx (· == 0#u8))) (by have := rest.property; rw [List.length_take]; omega),?_,?_⟩
  · unfold text_at
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,inside,ite_true,bind_ok,whole,run,core.option.Option.unwrap,
      core.slice.index.SliceIndexRangeToUsizeSlice.index]
    simp [ofOption,Usize.ofNatCore,List.slice,found.le]
  · rw [Slice.from_val,text,ite_eq_right some_,← drops,cut]

theorem empty_ : (Array.to_slice (Std.Array.empty Std.U8)).val = [] := by
  rw [Array.val_to_slice]; exact List.eq_nil_of_length_eq_zero (Std.Array.empty Std.U8).property

/-- What the names of an object need: each is in the string table, which ends with a NUL and is no longer than its size in the file can say. -/
structure Fine (strings : List Std.U8) (symbols : List Nlist64) : Prop where
  ends : ∀ y ∈ symbols, y.n_strx.val ≠ 0 → 0#u8 ∈ strings.drop y.n_strx.val
  small : strings.length < 2^32
  room : symbols.length + 8 ≤ Std.Usize.max

/-- Each symbol gets a row. -/
theorem loop_is {strings : Slice Std.U8} {symbols : Slice Nlist64} (fine : Fine strings.val symbols.val) (hashes_ : ∀ s : Slice Std.U8, ∃ h, bald_name_table.hash_bytes s = ok h) :
    ∀ (todo : List Nlist64) (i : Nat) (count : Std.Usize) (lens : alloc.vec.Vec Std.U32) (starts : alloc.vec.Vec Std.U8) (hashes : alloc.vec.Vec Std.U64),
      symbols.val.drop i = todo → i ≤ symbols.val.length → count.val = i → lens.val.length = i → starts.val.length = i → hashes.val.length = i →
      (∀ (k : Nat) y, k < i → symbols.val[k]? = some y → ∃ l f h, lens.val[k]? = some l ∧ starts.val[k]? = some f ∧ hashes.val[k]? = some h ∧ Kept strings.val y l f h) →
      ∃ lens' starts' hashes', measure_names_loop strings symbols lens starts hashes ⟨⟨symbols,i⟩,count⟩ = ok (lens',starts',hashes') ∧ lens'.val.length = symbols.val.length ∧
        starts'.val.length = symbols.val.length ∧ hashes'.val.length = symbols.val.length ∧
        ∀ (k : Nat) y, symbols.val[k]? = some y → ∃ l f h, lens'.val[k]? = some l ∧ starts'.val[k]? = some f ∧ hashes'.val[k]? = some h ∧ Kept strings.val y l f h
  | [], i, count, lens, starts, hashes, rest, le, at_, n1, n2, n3, done_ => by
    have past : symbols.val.length ≤ i := by simpa using List.drop_eq_nil_iff.mp rest
    have stop : measure_names_loop.body strings symbols lens starts hashes ⟨⟨symbols,i⟩,count⟩ = ok (.done (lens,starts,hashes)) := by
      simp only [measure_names_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem symbols i rest,bind_ok,uncurry]
    exact ⟨lens,starts,hashes,by rw [measure_names_loop]; exact LoopRounds.last stop,by omega,by omega,by omega,fun k y h => done_ k y (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩
  | y :: todo, i, count, lens, starts, hashes, rest, le, at_, n1, n2, n3, done_ => by
    obtain ⟨next,after,mem⟩ := LoopRounds.item symbols i y todo rest
    have lt : i < symbols.val.length := by by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
    have here : symbols.val[i]? = some y := by have := congrArg (·[0]?) rest; simpa using this
    have room := fine.room
    obtain ⟨c1,e1,e1',cv⟩ := Straight.plusSize count 1#usize (by rw [at_]; simp; omega)
    obtain ⟨c8,e8,e8',c8v⟩ := Straight.plusSize count 8#usize (by rw [at_]; simp; omega)
    obtain ⟨s,named,sv⟩ : ∃ s : Slice Std.U8, (if y.n_strx = 0#u32 then ok (Array.to_slice (Std.Array.empty Std.U8)) else do
        let i1 ← lift (UScalar.cast .Usize y.n_strx); text_at strings i1) = ok s ∧ s.val = text strings.val y.n_strx.val := by
      by_cases z : y.n_strx = 0#u32
      · exact ⟨_,by rw [ite_eq_left z],by rw [z,empty_]; rfl⟩
      · have z' : y.n_strx.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
        obtain ⟨s,run,is⟩ := text_is (strings := strings) (start := UScalar.cast .Usize y.n_strx) (by rw [wide]; exact z') (by rw [wide]; exact fine.ends y mem z')
        exact ⟨s,by rw [ite_eq_right z]; simpa only [lift,bind_ok] using run,by rw [is,wide]⟩
    obtain ⟨h,hash⟩ := hashes_ s
    have quiet : ∀ x : Slice Std.U8, prefetch_text x = ok () := fun x => by
      unfold prefetch_text bald_parallel_write.prefetch_read
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,lift]
      split <;> simp
    obtain ⟨l1,push1,v1⟩ := Straight.result (alloc.vec.Vec.push_spec lens (UScalar.cast .U32 (Slice.len s)) (by omega))
    obtain ⟨l2,push2,v2⟩ := Straight.result (alloc.vec.Vec.push_spec starts (s.val.headD 0#u8) (by omega))
    obtain ⟨l3,push3,v3⟩ := Straight.result (alloc.vec.Vec.push_spec hashes h (by omega))
    have ahead (r : core.ops.range.RangeFrom Std.Usize) : ∃ o x, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) strings r = ok o ∧
        core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o = ok x := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      split
      · exact ⟨_,_,rfl,rfl⟩
      · exact ⟨_,_,rfl,rfl⟩
    obtain ⟨o,get⟩ : ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Nlist64) symbols c8 = ok o := ⟨_,rfl⟩
    have head : core.option.Option.unwrap_or s.val.head? 0#u8 = s.val.headD 0#u8 := by cases s.val <;> rfl
    simp only [lift,bind_ok] at named
    have step : measure_names_loop.body strings symbols lens starts hashes ⟨⟨symbols,i⟩,count⟩ = ok (.cont (l1,l2,l3,⟨⟨symbols,i+1⟩,c1⟩)) := by
      simp only [measure_names_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,next,e1,e1',e8,e8',lift,bind_ok,uncurry,get,named,push1,core.slice.Slice.first,
        core.option.Option.copied,head,push2,hash]
      cases o with
      | none => simp only [bind_ok,uncurry,push3]
      | some z =>
        obtain ⟨_,_,a,b⟩ := ahead { start := UScalar.cast .Usize z.n_strx }
        simp only [a,b,quiet,bind_ok,uncurry,push3]
    obtain ⟨lens',starts',hashes',run,m1,m2,m3,all⟩ := loop_is fine hashes_ todo (i+1) c1 l1 l2 l3 after lt (by rw [cv,at_]; rfl) (by simp [v1,n1]) (by simp [v2,n2]) (by simp [v3,n3]) (fun k z lt' hz => by
      by_cases k_ : k < i
      · obtain ⟨l,f,h,a,b,c,kept⟩ := done_ k z k_ hz
        exact ⟨l,f,h,by rw [v1,List.getElem?_append_left (by omega)]; exact a,by rw [v2,List.getElem?_append_left (by omega)]; exact b,by rw [v3,List.getElem?_append_left (by omega)]; exact c,kept⟩
      · obtain rfl : k = i := by omega
        rw [here] at hz; cases hz
        refine ⟨_,_,_,by rw [v1,List.getElem?_append_right (by omega),n1,Nat.sub_self]; rfl,by rw [v2,List.getElem?_append_right (by omega),n2,Nat.sub_self]; rfl,
          by rw [v3,List.getElem?_append_right (by omega),n3,Nat.sub_self]; rfl,?_,by rw [sv],⟨s,sv,hash⟩⟩
        have short : s.val.length < 2^32 := by
          have := fine.small
          rw [sv,text]; split
          · simp
          · have := (List.takeWhile_sublist (· != 0#u8) (l := strings.val.drop y.n_strx.val)).length_le
            rw [List.length_drop] at this; omega
        rw [UScalar.cast_val_eq,← sv]
        exact Nat.mod_eq_of_lt short)
    exact ⟨lens',starts',hashes',by rw [← run,measure_names_loop,measure_names_loop]; exact LoopRounds.more step,m1,m2,m3,all⟩

/-- **What Bald keeps of each name.** -/
theorem measured {strings : Slice Std.U8} {symbols : Slice Nlist64} (fine : Fine strings.val symbols.val) (hashes : ∀ s : Slice Std.U8, ∃ h, bald_name_table.hash_bytes s = ok h) :
    ∃ names, measure_names strings symbols = ok names ∧ names.lens.val.length = symbols.val.length ∧ names.starts.val.length = symbols.val.length ∧ names.hashes.val.length = symbols.val.length ∧
      ∀ (k : Nat) y, symbols.val[k]? = some y → ∃ l f h, names.lens.val[k]? = some l ∧ names.starts.val[k]? = some f ∧ names.hashes.val[k]? = some h ∧ Kept strings.val y l f h := by
  obtain ⟨lens',starts',hashes',run,m1,m2,m3,all⟩ := loop_is fine hashes symbols.val 0 0#usize (.with_capacity _ (Slice.len symbols)) (.with_capacity _ (Slice.len symbols)) (.new _) rfl (Nat.zero_le _) rfl (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) (by simp) (fun k _ lt => absurd lt (Nat.not_lt_zero k))
  refine ⟨⟨lens',starts',hashes'⟩,?_,m1,m2,m3,all⟩
  simp only [measure_names,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,run,bind_ok,uncurry]

#print axioms measured
end MachoNamesMeasured
