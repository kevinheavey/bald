import MachoRelocField
import LinkFields
import LoopRounds
import Straight
import MachoLinkInThreads

/-! **The offsets of thread-local descriptors.** `offsets` changes the third word of each record, if it is an address in the initial data. -/
open Aeneas Aeneas.Std Result bald_macho_reloc_field
namespace MachoDescriptors
set_option linter.unusedSimpArgs false

/-- The number in `n` bytes from `p`. -/
def word (l : List Std.U8) (p n : Nat) : Nat := Stub.unsigned (Stub.field l p n)

/-- `b` is `a`, but the word of `n` bytes at `p` is less by `first` if it is from `first` to `last`. -/
def Lowers (first last p n : Nat) (a b : List Std.U8) : Prop :=
  if first ≤ word a p n ∧ word a p n ≤ last then ∃ bs : List Std.U8, bs.length = n ∧ Stub.unsigned bs = word a p n-first ∧ b = a.setSlice! p bs else b = a

theorem inside (N : Std.Usize) (out : Slice Std.U8) (p : Std.Usize) (room : p.val+N.val ≤ out.val.length) :
    ∃ a back, field Unit N out p = ok (.Ok a,back) ∧ Stub.unsigned a.val = word out.val p.val N.val ∧
      back (.Ok a) = out ∧ ∀ b, (back (.Ok b)).val = out.val.setSlice! p.val b.val := by
  have small : N.val ≤ (out.drop p).val.length := by simp; omega
  have start : p ≤ out.length := by simp only [Slice.length]; omega
  refine ⟨_,_,by
    simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
      core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte]; rfl,?_,?_,?_⟩
  · simp [word,Stub.field]
  · apply Slice.ext
    simp
  · intro b
    have nb : b.val.length = N.val := by simp
    have fits : N.val+(out.val.length-(p.val+N.val)) = out.val.length-p.val := by omega
    have all : min N.val (out.val.length-p.val) = N.val := by omega
    have whole : List.take N.val b.val = b.val := List.take_of_length_le (by omega)
    simp [List.setSlice!,fits,all,whole]

theorem outside (N : Std.Usize) (out : Slice Std.U8) (p : Std.Usize) (room : ¬p.val+N.val ≤ out.val.length) :
    ∃ back, field Unit N out p = ok (.Err (.Outside N),back) ∧ ∀ r, back r = out := by
  by_cases start : p ≤ out.length
  · have small : ¬N.val ≤ (out.drop p).val.length := by
      have : p.val ≤ out.val.length := start
      simp; omega
    refine ⟨_,by
      simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
        core.slice.Slice.first_chunk_mut,start,small,bind_ok,uncurry,↓reduceIte,↓reduceDIte]; rfl,?_⟩
    intro r
    apply Slice.ext
    simp
  · refine ⟨_,by
      simp only [field,core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut,
        start,bind_ok,uncurry,↓reduceIte]; rfl,?_⟩
    intro r
    rfl

/-- One record of a 64-bit image. -/
theorem offset64_is (out : Slice Std.U8) (p : Std.Usize) (first last : Std.U64) :
    (p.val+8 ≤ out.val.length ∧ ∃ after, descriptor.offset64 out p first last = ok (.Ok (),after) ∧ Lowers first.val last.val p.val 8 out.val after.val) ∨
    (¬p.val+8 ≤ out.val.length ∧ ∃ e, descriptor.offset64 out p first last = ok (.Err e,out)) := by
  by_cases room : p.val+8 ≤ out.val.length
  · refine .inl ⟨room,?_⟩
    obtain ⟨a,back,run,old,same,put⟩ := inside 8#usize out p room
    have old : Stub.unsigned a.val = word out.val p.val 8 := old
    have value : (core.num.U64.from_le_bytes a).val = word out.val p.val 8 := (Stub.word64 a).trans old
    unfold Lowers
    rw [← value]
    by_cases low : first ≤ core.num.U64.from_le_bytes a
    · by_cases high : core.num.U64.from_le_bytes a ≤ last
      · obtain ⟨z,sub,sub',vz⟩ := Straight.minus64 (core.num.U64.from_le_bytes a) first low
        refine ⟨back (.Ok (core.num.U64.to_le_bytes z)),?_,?_⟩
        · simp only [descriptor.offset64,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch_mut,lift,low,high,ite_true,sub,sub']
        · rw [ite_eq_left ⟨low,high⟩]
          exact ⟨_,by simp,by rw [LeFields.value64,vz],put _⟩
      · refine ⟨out,?_,by rw [ite_eq_right fun h => high h.2]⟩
        simp only [descriptor.offset64,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch_mut,lift,low,high,ite_true,ite_false,same]
    · refine ⟨out,?_,by rw [ite_eq_right fun h => low h.1]⟩
      simp only [descriptor.offset64,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch_mut,lift,low,ite_false,same]
  · obtain ⟨back,run,same⟩ := outside 8#usize out p room
    refine .inr ⟨room,.Outside 8#usize,?_⟩
    simp [descriptor.offset64,run,core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,same]

/-- What became of record `t` of `a` in `b`. -/
def Lowered (first last : Nat) (a b : List Std.U8) (t : Nat) : Prop :=
  if first ≤ word a (24*t+16) 8 ∧ word a (24*t+16) 8 ≤ last then word b (24*t+16) 8 = word a (24*t+16) 8-first else Stub.field b (24*t+16) 8 = Stub.field a (24*t+16) 8

private theorem set_get (a bs : List Std.U8) (p j : Nat) (room : p+bs.length ≤ a.length) : (a.setSlice! p bs)[j]? = if p ≤ j ∧ j < p+bs.length then bs[j-p]? else a[j]? := by
  have cut : bs.length ⊓ (a.length-p) = bs.length := by omega
  unfold List.setSlice!
  simp only [cut,List.take_length]
  rw [List.getElem?_append,List.getElem?_append,List.length_append,List.length_take]
  have : p ⊓ a.length = p := by omega
  rw [this]
  by_cases low : j < p
  · rw [ite_eq_left (by omega),ite_eq_left low,ite_eq_right (by omega),List.getElem?_take_of_lt low]
  · by_cases mid : j < p+bs.length
    · rw [ite_eq_left mid,ite_eq_right low,ite_eq_left ⟨by omega,mid⟩]
    · rw [ite_eq_right mid,ite_eq_right (by omega),List.getElem?_drop]
      congr 1; omega

private theorem fields {a b : List Std.U8} {p n : Nat} (same : ∀ j, p ≤ j → j < p+n → b[j]? = a[j]?) : Stub.field b p n = Stub.field a p n := by
  unfold Stub.field
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_take]
  split
  · rw [List.getElem?_drop,List.getElem?_drop]; exact same _ (by omega) (by omega)
  · rfl

private theorem ends (first last : Std.U64) (i : Nat) (cur : Slice Std.U8) (p : Std.Usize) (at_ : p.val = 24*i+16) (small : cur.val.length+24 ≤ Std.Usize.max) (past : ¬p < cur.len) :
    ∃ b after, descriptor.offsets_loop true cur first last 8#usize p = ok (b,after) ∧ after.val.length = cur.val.length ∧ (b = true ↔ ∃ k ≥ i, cur.val.length = 24*k) ∧
      (∀ j, j < 24*i ∨ j%24 < 16 → after.val[j]? = cur.val[j]?) ∧ (∀ t ≥ i, 24*t+24 ≤ cur.val.length → Lowered first.val last.val cur.val after.val t) := by
  have len : cur.len.val = cur.val.length := by simp
  have past' : cur.val.length ≤ p.val := by have : ¬p.val < cur.len.val := past; omega
  obtain ⟨two,mul,mul',v2⟩ := Straight.timesSize 2#usize 8#usize (by scalar_tac)
  have v2 : two.val = 16 := v2
  obtain ⟨z,add,add',vz⟩ := Straight.plusSize cur.len two (by rw [len,v2]; omega)
  refine ⟨decide (p = z),cur,LoopRounds.last ?_,rfl,?_,fun _ _ => rfl,fun t ge fits => by omega⟩
  · simp only [descriptor.offsets_loop.body,past,ite_false,mul,mul',add,add',lift,bind_ok]
  · rw [decide_eq_true_iff]
    constructor
    · intro e
      have := congrArg UScalar.val e
      exact ⟨i,Nat.le_refl _,by omega⟩
    · rintro ⟨k,ge,e⟩
      exact UScalar.eq_of_val_eq (by omega)

private theorem loop_is (first last : Std.U64) : ∀ (m i : Nat) (cur : Slice Std.U8) (p : Std.Usize), p.val = 24*i+16 → cur.val.length ≤ 24*(i+m) → cur.val.length+24 ≤ Std.Usize.max →
    ∃ b after, descriptor.offsets_loop true cur first last 8#usize p = ok (b,after) ∧ after.val.length = cur.val.length ∧ (b = true ↔ ∃ k ≥ i, cur.val.length = 24*k) ∧
      (∀ j, j < 24*i ∨ j%24 < 16 → after.val[j]? = cur.val[j]?) ∧ (∀ t ≥ i, 24*t+24 ≤ cur.val.length → Lowered first.val last.val cur.val after.val t) := by
  intro m
  induction m with
  | zero =>
    intro i cur p at_ size small
    have done_ : ¬p < cur.len := by
      change ¬p.val < cur.val.length; omega
    exact ends first last i cur p at_ small done_
  | succ m ih =>
    intro i cur p at_ size small
    by_cases past : p < cur.len
    swap
    · exact ends first last i cur p at_ small past
    obtain ⟨three,mul,mul',v3⟩ := Straight.timesSize 3#usize 8#usize (by scalar_tac)
    have v3 : three.val = 24 := v3
    have len : cur.len.val = cur.val.length := by simp
    have past' : p.val < cur.val.length := len ▸ past
    rcases offset64_is cur p first last with ⟨room,mid,run,lowers⟩ | ⟨room,e,run⟩
    · obtain ⟨z,add,add',vz⟩ := Straight.plusSize p three (by omega)
      have same : mid.val.length = cur.val.length ∧ ∀ j, ¬(p.val ≤ j ∧ j < p.val+8) → mid.val[j]? = cur.val[j]? := by
        unfold Lowers at lowers
        split at lowers
        · obtain ⟨bs,eight,_,is⟩ := lowers
          exact ⟨by rw [is]; simp,fun j out => by rw [is,set_get _ _ _ _ (by omega),eight,ite_eq_right out]⟩
        · rw [lowers]; exact ⟨rfl,fun _ _ => rfl⟩
      obtain ⟨b,after,more,size',whole,rest,all⟩ := ih (i+1) mid z (by omega) (by omega) (by omega)
      refine ⟨b,after,(LoopRounds.more ?_).trans more,size'.trans same.1,?_,fun j h => ?_,fun t ge fits => ?_⟩
      · simp only [descriptor.offsets_loop.body,past,ite_true,run,bind_ok,uncurry,core.result.Result.is_err,Bool.false_eq_true,ite_false,mul,mul',add,add',lift]
      · rw [whole,same.1]
        constructor
        · rintro ⟨k,ge,e⟩; exact ⟨k,by omega,e⟩
        · rintro ⟨k,ge,e⟩
          exact ⟨k,by omega,e⟩
      · rw [rest j (by omega),same.2 j (by omega)]
      · rcases Nat.eq_or_lt_of_le ge with rfl | gt
        · -- This record: nothing later changes it.
          have kept : Stub.field after.val (24*i+16) 8 = Stub.field mid.val (24*i+16) 8 := fields fun j lo hi => rest j (.inl (by omega))
          unfold Lowered word
          rw [kept,← at_]
          unfold Lowers word at lowers
          split at lowers
          · rename_i h
            obtain ⟨bs,eight,value,is⟩ := lowers
            rw [ite_eq_left h,← value]
            congr 1
            apply List.ext_getElem?
            intro j
            unfold Stub.field
            rw [List.getElem?_take,is]
            split
            · rw [List.getElem?_drop,set_get _ _ _ _ (by omega),ite_eq_left ⟨by omega,by omega⟩]
              congr 1; omega
            · exact (List.getElem?_eq_none (by omega)).symm
          · rename_i h
            rw [ite_eq_right h,lowers]
        · have := all t gt (by omega)
          have kept : Stub.field mid.val (24*t+16) 8 = Stub.field cur.val (24*t+16) 8 := fields fun j lo hi => same.2 j (by omega)
          unfold Lowered word at this ⊢
          rwa [kept] at this
    · refine ⟨false,cur,LoopRounds.last ?_,rfl,⟨nofun,?_⟩,fun _ _ => rfl,fun t ge fits => by omega⟩
      · simp only [descriptor.offsets_loop.body,past,ite_true,run,bind_ok,uncurry,core.result.Result.is_err]
      · rintro ⟨k,ge,e⟩; omega

/-- **All descriptors of a section** of a 64-bit image, whose variables' initial data is from `first` to `last`. Bald refuses a last one that is cut off. -/
theorem offsets_is (out : Slice Std.U8) (first last : Std.U64) (small : out.val.length+24 ≤ Std.Usize.max) :
    ∃ b after, descriptor.offsets true out first last = ok (b,after) ∧ (b = true ↔ 24 ∣ out.val.length) ∧ after.val.length = out.val.length ∧
      (∀ j, j%24 < 16 → after.val[j]? = out.val[j]?) ∧ ∀ t, 24*t+24 ≤ out.val.length → Lowered first.val last.val out.val after.val t := by
  obtain ⟨two,mul,mul',v2⟩ := Straight.timesSize 2#usize 8#usize (by scalar_tac)
  have v2 : two.val = 16 := v2
  obtain ⟨b,after,run,size,whole,rest,all⟩ := loop_is first last out.val.length 0 out two (by omega) (by omega) small
  refine ⟨b,after,?_,?_,size,fun j h => rest j (.inr h),fun t => all t (Nat.zero_le _)⟩
  · simp only [descriptor.offsets,ite_true,bind_ok,mul,mul',lift]; exact run
  · rw [whole]
    exact ⟨fun ⟨k,_,e⟩ => ⟨k,e⟩,fun ⟨k,e⟩ => ⟨k,Nat.zero_le _,e⟩⟩

/-! ### In the claim's words -/

open LinkBytes
open MachoLink.InPlace (After Inner lowered piece piece_get piece_size)

private theorem byte (l : List Std.U8) (j : Nat) : (bytes l).data[j]? = l[j]?.map raw := by simp [bytes]

private theorem number (l : List Std.U8) (p : Nat) (room : p+8 ≤ l.length) : CoreLink.field (bytes l) p 8 = .ok (word l p 8) := LinkFields.field_unsigned l p 8 room

/-- The bytes of a word are those of its number. -/
private theorem spelled (l : List Std.U8) (p i : Nat) (room : p+8 ≤ l.length) (small : i < 8) : (bytes l).data[p+i]? = (CoreLink.le 8 (word l p 8)).data[i]? := by
  have eight : (Stub.field l p 8).length = 8 := by simp [Stub.field]; omega
  have same := LinkFields.fixed (Stub.field l p 8)
  rw [eight] at same
  rw [MachoLink.InPlace.le_fixed]
  unfold word
  rw [← same,byte,byte]
  unfold Stub.field
  rw [List.getElem?_take,ite_eq_left small,List.getElem?_drop]

/-- **A piece with descriptors** holds what the claim wants, once Bald has made offsets of the addresses in its third words. -/
theorem descriptors_filled {data : ByteArray} {outs : List MachoLink.Reloc.Output} {now next : Slice Std.U8} {first last : Std.U64} {b : Bool} {k n : Nat}
    (run : descriptor.offsets true now first last = ok (b,next)) (small : now.val.length+24 ≤ Std.Usize.max) (room : k+n ≤ now.val.length)
    (records : 24 ∣ k ∧ 24 ∣ n) (filled : After data outs (piece (bytes now.val) k n))
    (apart : outs.Pairwise fun o o' => ∀ j, ¬(MachoLink.InPlace.Covers o j ∧ MachoLink.InPlace.Covers o' j))
    (own : ∀ ps, .store ps ∈ outs → ps.Pairwise fun p q => ∀ j, ¬(MachoLink.InPlace.Patch.On p j ∧ MachoLink.InPlace.Patch.On q j))
    /- Addresses in the initial data are in the third words, and there is nothing else like them there. -/
    (thirds : ∀ at_ a, Inner first.val last.val outs at_ a → at_%24 = 16)
    (others : ∀ t, 24*t+24 ≤ n → first.val ≤ word now.val (k+(24*t+16)) 8 → word now.val (k+(24*t+16)) 8 ≤ last.val → ∃ a, Inner first.val last.val outs (24*t+16) a) :
    After data (outs.map (lowered first.val last.val)) (piece (bytes next.val) k n) := by
  obtain ⟨b',after,run',-,size,rest,all⟩ := offsets_is now first last small
  cases (show (b',after) = (b,next) by simpa using run'.symm.trans run)
  have small1 : (bytes now.val).size = now.val.length := by simp
  have small2 : (bytes next.val).size = now.val.length := by simp [size]
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := records
  have limit : (last.val : Int) < 2^64 := by have : last.bv.toNat < 2^64 := last.bv.isLt; change (last.bv.toNat : Int) < _; omega
  -- A word of a record in the piece.
  have entry {at_ : Nat} {a : Int} (i : Inner first.val last.val outs at_ a) : ∃ t, at_ = 24*t+16 ∧ t < v ∧ (word now.val (24*u+at_) 8 : Int) = a := by
    obtain ⟨auth,mem,lo,hi⟩ := id i
    obtain ⟨fits,holds⟩ := filled.pointers _ mem
    rw [piece_size (by rw [small1]; exact room)] at fits
    have fits : at_+8 ≤ 24*v := fits
    have third := thirds at_ a i
    have := holds a rfl
    change CoreLink.field _ at_ 8 = _ at this
    rw [MachoLink.InPlace.field_piece (by rw [small1]; exact room) fits,number _ _ (by omega)] at this
    refine ⟨at_/24,by omega,by omega,?_⟩
    rw [Except.ok.inj this,BitVec.toNat_ofInt]
    omega
  refine filled.lowered apart own (by rw [piece_size (by rw [small2]; exact room),piece_size (by rw [small1]; exact room)]) (fun at_ a i j lo hi => ?_) (fun j out => ?_)
  · obtain ⟨t,rfl,lt,is⟩ := entry i
    obtain ⟨_,_,low,high⟩ := i
    have done_ := all (u+t) (by omega)
    unfold Lowered at done_
    rw [show 24*(u+t)+16 = 24*u+(24*t+16) by omega,ite_eq_left ⟨by omega,by omega⟩] at done_
    rw [piece_get,ite_eq_left (by omega),show 24*u+j = 24*u+(24*t+16)+(j-(24*t+16)) by omega,spelled _ _ _ (by omega) (by omega),done_]
    congr 3
    rw [← is]
    omega
  · rw [piece_get,piece_get]
    split
    · rename_i lt
      rw [byte,byte]
      congr 1
      by_cases third : (24*u+j)%24 < 16
      · exact rest _ third
      · have done_ := all (u+j/24) (by omega)
        unfold Lowered at done_
        have eq_ : 24*(u+j/24)+16 = 24*u+(24*(j/24)+16) := by omega
        rw [eq_] at done_
        split at done_
        · rename_i h
          obtain ⟨a,i⟩ := others (j/24) (by omega) h.1 h.2
          exact absurd ⟨by omega,by omega⟩ (out _ a i)
        · have := congrArg (fun l => l[24*u+j-(24*u+(24*(j/24)+16))]?) done_
          unfold Stub.field at this
          simp only [List.getElem?_take,List.getElem?_drop] at this
          rw [ite_eq_left (by omega),ite_eq_left (by omega),show 24*u+(24*(j/24)+16)+(24*u+j-(24*u+(24*(j/24)+16))) = 24*u+j by omega] at this
          exact this
    · rfl

#print axioms offsets_is
#print axioms descriptors_filled
end MachoDescriptors
