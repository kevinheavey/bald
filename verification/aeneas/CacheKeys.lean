import CacheHead

/-! Parts of the header as the shipped code writes them: the output's identity and the keys of the name hash. -/
open Aeneas Aeneas.Std Result
namespace CacheKeys
open CacheImage CacheClaims CacheFields CacheWrites CacheChecks CacheDigest CacheHead bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Nothing outside of `n` bytes from `a` on changes. -/
def Only (d e : Bytes) (a n : Nat) : Prop := e.length = d.length ∧ ∀ k m, k + m ≤ a ∨ a + n ≤ k → part e k m = part d k m

theorem only_put (d x : Bytes) (a : Nat) (room : a + x.length ≤ d.length) : Only d (put d a x) a x.length :=
  ⟨put_length _ _ _,fun k m h => part_other d a x k m room h⟩

/-! ### The output's identity -/

private theorem enumerated {T : Type} {n : Std.Usize} (x : T) (l : List T) (c : Std.Usize) (small : c.val + 1 ≤ Std.Usize.max) : ∃ e : Std.Usize, e.val = c.val + 1 ∧
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorIntoIterArray T n) ⟨⟨x :: l⟩,c⟩ = ok (some (c,x),⟨⟨l⟩,e⟩) := by
  obtain ⟨e,add,wadd,ev⟩ := Straight.plusSize c 1#usize (by scalar_tac)
  exact ⟨e,ev,by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorIntoIterArray,core.array.iter.IntoIter.next,add]⟩

private theorem word_step (b : Std.Array Std.U8 80#usize) (x : Std.U64) (l : List Std.U64) (c : Std.Usize) (small : c.val < 5) : ∃ (e : Std.Usize) (b' : Std.Array Std.U8 80#usize),
    e.val = c.val + 1 ∧ b'.val = put b.val (8 * c.val) (le64 x) ∧
      bald_cache_output_identity.CacheOutputIdentity.encode_loop.body ⟨⟨x :: l⟩,c⟩ b = ok (.cont (⟨⟨l⟩,e⟩,b')) := by
  obtain ⟨e,ev,next⟩ := enumerated (n := 5#usize) x l c (by scalar_tac)
  obtain ⟨k,mul,wmul,kv⟩ := Straight.timesSize c 8#usize (by scalar_tac)
  have wmul : lift (Std.Usize.wrapping_mul c 8#usize) = ok k := congrArg ok wmul
  have kv : k.val = c.val * 8 := kv
  have bl : (Std.Array.to_slice b).val.length = 80 := by simp
  obtain ⟨r,store,rv⟩ := put64 (Std.Array.to_slice b) k x (by omega)
  have rl : r.val.length = 80 := by rw [rv,put_length,bl]
  refine ⟨e,Std.Array.from_slice b r,ev,?_,?_⟩
  · rw [Std.Array.from_slice_val b r rl,rv,kv,Nat.mul_comm]; simp
  · unfold bald_cache_output_identity.CacheOutputIdentity.encode_loop.body
    follow [↓known next,Std.Array.to_slice_mut,↓known mul,↓known wmul,↓known store]

private theorem words_stored (b : Std.Array Std.U8 80#usize) (v0 v1 v2 v3 v4 : Std.U64) : ∃ b' : Std.Array Std.U8 80#usize,
    bald_cache_output_identity.CacheOutputIdentity.encode_loop ⟨⟨[v0,v1,v2,v3,v4]⟩,0#usize⟩ b = ok b' ∧
      b'.val = put (put (put (put (put b.val 0 (le64 v0)) 8 (le64 v1)) 16 (le64 v2)) 24 (le64 v3)) 32 (le64 v4) := by
  obtain ⟨c1,b1,e1,w1,r1⟩ := word_step b v0 [v1,v2,v3,v4] 0#usize (by decide)
  have e1 : c1.val = 1 := e1
  obtain ⟨c2,b2,e2,w2,r2⟩ := word_step b1 v1 [v2,v3,v4] c1 (by omega)
  obtain ⟨c3,b3,e3,w3,r3⟩ := word_step b2 v2 [v3,v4] c2 (by omega)
  obtain ⟨c4,b4,e4,w4,r4⟩ := word_step b3 v3 [v4] c3 (by omega)
  obtain ⟨c5,b5,e5,w5,r5⟩ := word_step b4 v4 [] c4 (by omega)
  refine ⟨b5,?_,by rw [w5,w4,w3,w2,w1,e4,e3,e2,e1]; rfl⟩
  have stop : bald_cache_output_identity.CacheOutputIdentity.encode_loop.body ⟨⟨[]⟩,c5⟩ b5 = ok (.done b5) := by
    simp [bald_cache_output_identity.CacheOutputIdentity.encode_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorIntoIterArray,core.array.iter.IntoIter.next]
  rw [bald_cache_output_identity.CacheOutputIdentity.encode_loop,loop.eq_def]; simp only [r1,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r2,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r3,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r4,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r5,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]

/-- The 80 bytes for the output. -/
theorem output_exact (o : bald_cache_output_identity.CacheOutputIdentity) : ∃ b, bald_cache_output_identity.CacheOutputIdentity.encode o = ok b ∧
    (List.range 5).map (fun k => num b.val (8 * k) 8) = [o.size.val,o.mtime_ns.val,o.ctime_ns.val,o.inode.val,o.device.val] ∧
      DigestAt (part b.val 40 40) (o.digest.map digestOf) := by
  obtain ⟨g,enc,gv⟩ := CacheDigest.digest_written o.digest
  have gl : g.val.length = 40 := by simp
  have zl : (Std.Array.repeat 80#usize 0#u8).val.length = 80 := by simp
  obtain ⟨⟨t,back⟩,cut,_,tl,set⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨40#usize⟩
    (Std.Array.repeat 80#usize 0#u8).to_slice (by simp))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t g.to_slice (by rw [tl]; simp))
  subst same
  have bv : (back g.to_slice).val = put (List.replicate 80 0#u8) 40 g.val := by rw [set]; simp [put]
  have bl : (back g.to_slice).val.length = 80 := by rw [bv,put_length]; simp
  have cut : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) (Std.Array.repeat 80#usize 0#u8) ⟨40#usize⟩ =
      ok (t,fun x => Std.Array.from_slice (Std.Array.repeat 80#usize 0#u8) (back x)) := by
    unfold core.array.Array.index_mut
    simp only [core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,cut,bind_ok,bind_tc_ok]
  obtain ⟨r,run,rv⟩ := words_stored (Std.Array.from_slice (Std.Array.repeat 80#usize 0#u8) (back g.to_slice)) o.size o.mtime_ns o.ctime_ns o.inode o.device
  rw [Std.Array.from_slice_val _ _ bl,bv] at rv
  refine ⟨r,?_,?_,?_⟩
  · unfold bald_cache_output_identity.CacheOutputIdentity.encode
    follow [↓known cut,↓known enc,↓known copy,core.array.iter.IntoIter.into_iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    exact run
  · rw [rv]
    simp (disch := first | (simp only [put_length,List.length_replicate]; decide) | decide) only [List.range,List.range.loop,List.map_cons,List.map_nil,num_self64,num_other64]
  · rw [rv]
    have room : ∀ x : Std.U64, (le64 x).length = 8 := le64_length
    rw [part_other _ _ _ _ _ (by simp [put_length,room]) (by rw [room]; omega),part_other _ _ _ _ _ (by simp [put_length,room]) (by rw [room]; omega),
      part_other _ _ _ _ _ (by simp [put_length,room]) (by rw [room]; omega),part_other _ _ _ _ _ (by simp [put_length,room]) (by rw [room]; omega),
      part_other _ _ _ _ _ (by simp [put_length,room]) (by rw [room]; omega)]
    have := part_self (List.replicate 80 0#u8) 40 g.val (by simp)
    rw [gl] at this
    rw [this]; exact gv

/-! ### The keys -/

private theorem next_some (s : Slice Std.U64) (i : Nat) (c c' : Std.Usize) (here : i < s.val.length) (add : c + 1#usize = ok c') :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) ⟨⟨s,i⟩,c⟩ = ok (some (c,s.val[i]),⟨⟨s,i+1⟩,c'⟩) := by
  have h : i < s.len.val := here
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_left h,bind_ok,bind_tc_ok,add]
  rfl
private theorem next_none (s : Slice Std.U64) (i : Nat) (c : Std.Usize) (over : ¬ i < s.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) ⟨⟨s,i⟩,c⟩ = ok (none,⟨⟨s,i⟩,c⟩) := by
  have h : ¬ i < s.len.val := over
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_right h,bind_ok,bind_tc_ok]
  rfl

theorem key_loop (words : Std.Array Std.U64 1026#usize) : ∀ (r i : Nat) (c : Std.Usize) (d : Slice Std.U8), i + r = 1026 → c.val = i → 8456 ≤ d.val.length →
    ∃ e, CacheHeader.encode_prefix_loop ⟨⟨words.to_slice,i⟩,c⟩ d = ok e ∧ Only d.val e.val (248 + 8 * i) (8 * r) ∧
      part e.val (248 + 8 * i) (8 * r) = (words.val.drop i).flatMap le64 := by
  have wl : words.val.length = 1026 := by simp
  intro r
  induction r with
  | zero =>
    intro i c d total _ long
    refine ⟨d,?_,⟨rfl,fun _ _ _ => rfl⟩,?_⟩
    · have stop : CacheHeader.encode_prefix_loop.body ⟨⟨words.to_slice,i⟩,c⟩ d = ok (.done d) := by
        unfold CacheHeader.encode_prefix_loop.body
        follow [↓known (next_none words.to_slice i c (by simp; omega))]
      rw [CacheHeader.encode_prefix_loop,loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [part,Stub.field]
  | succ r ih =>
    intro i c d total cv long
    have here : i < words.val.length := by omega
    obtain ⟨c',add,_,cv'⟩ := Straight.plusSize c 1#usize (by scalar_tac)
    obtain ⟨k,mul,wmul,kv⟩ := Straight.timesSize c 8#usize (by scalar_tac)
    have kv : k.val = c.val * 8 := kv
    obtain ⟨m,sum,wsum,mv⟩ := Straight.plusSize HEADER_LEN k (by simp only [global_simps]; scalar_tac)
    have mv : m.val = 248 + 8 * i := by rw [mv,kv]; simp only [global_simps,UScalar.ofNatCore_val_eq]; omega
    have wmul : lift (Std.Usize.wrapping_mul c 8#usize) = ok k := congrArg ok wmul
    have wsum : lift (Std.Usize.wrapping_add HEADER_LEN k) = ok m := congrArg ok wsum
    obtain ⟨e,store,ev⟩ := put64 d m words.val[i] (by omega)
    have el : e.val.length = d.val.length := by rw [ev,put_length]
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U64) ⟨⟨words.to_slice,i⟩,c⟩ =
        ok (some (c,words.val[i]),⟨⟨words.to_slice,i+1⟩,c'⟩) := by
      have := next_some words.to_slice i c c' (by simp; omega) add
      simpa only [Std.Array.val_to_slice] using this
    have step : CacheHeader.encode_prefix_loop.body ⟨⟨words.to_slice,i⟩,c⟩ d = ok (.cont (⟨⟨words.to_slice,i+1⟩,c'⟩,e)) := by
      unfold CacheHeader.encode_prefix_loop.body
      follow [↓known next,↓known mul,↓known wmul,↓known sum,↓known wsum,↓known store]
    obtain ⟨f,rest,⟨fl,keep⟩,is⟩ := ih (i+1) c' e (by omega) (by rw [cv',cv]; rfl) (by omega)
    have room : m.val + (le64 words.val[i]).length ≤ d.val.length := by rw [le64_length]; omega
    refine ⟨f,?_,⟨by rw [fl,el],fun a n apart => ?_⟩,?_⟩
    · rw [CacheHeader.encode_prefix_loop,loop.eq_def]; simp only [step,bind_ok,bind_tc_ok]; exact rest
    · rw [keep a n (by omega),ev,part_other _ _ _ _ _ room (by rw [le64_length]; omega)]
    · rw [List.drop_eq_getElem_cons here,List.flatMap_cons,← is,show 8 * (r + 1) = 8 + 8 * r by omega,← part_join,keep _ _ (by omega),ev,← mv]
      have := part_self d.val m.val (le64 words.val[i]) room
      rw [le64_length] at this
      rw [this,show m.val + 8 = 248 + 8 * (i + 1) by omega]

theorem churn_written (c : recorded.StrictChurn) : ∃ v, recorded.StrictChurn.encode c = ok v ∧ v.val = match c with | none => 0 | some c => c.inner.val.val := by
  cases c with
  | none => exact ⟨0#u64,by simp [recorded.StrictChurn.encode,core.option.Option.map_or],rfl⟩
  | some c => exact ⟨c.inner.val,by simp [recorded.StrictChurn.encode,core.option.Option.map_or,P.Insts.CoreOpsFunctionFnOnceTupleNonZeroT.call_once,core.num.nonzero.NonZero.get],rfl⟩

/-- All of the keys. -/
theorem keys_exact (words : Std.Array Std.U64 1026#usize) (d : Slice Std.U8) (long : 8456 ≤ d.val.length) :
    ∃ e, CacheHeader.encode_prefix_loop ⟨⟨words.to_slice,0⟩,0#usize⟩ d = ok e ∧ Only d.val e.val 248 8208 ∧ keys e.val = words.val.flatMap le64 := by
  obtain ⟨e,run,rest,is⟩ := key_loop words 1026 0 0#usize d (Nat.zero_add _) rfl long
  exact ⟨e,run,rest,by rw [List.drop_zero] at is; exact is⟩

#print axioms output_exact
#print axioms keys_exact
end CacheKeys
