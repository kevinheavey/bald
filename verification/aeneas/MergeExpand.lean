import MergeOrder

/-! A table in input order, from the results in shard order. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_merge_types
variable {σ : Type} [Foreign σ]

/-- Row k of a table comes from the result of fragment k. -/
def RowOf {n : Std.Usize} {T : Type} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (results : List T)
    (expand : OrderedFrag → T → Result MergeFrag) (k : Nat) (f : FragStage) (row : MergeFrag) : Prop :=
  ∃ o t off, expand o t = ok row ∧ results[o.record.val]? = some t ∧ o.shard.val = g f ∧ o.in_off.val = startOf st k ∧ o.len = f.len ∧
    sec.offsets.val[g f]? = some off ∧ o.record.val = off.val + before g st (g f) k

abbrev Rows := core.slice.iter.IterMut MergeFrag → core.slice.iter.IterMut MergeFrag

theorem expand_sound {T T2 : Type} {n : Std.Usize} (inst : core.ops.function.Fn T2 (OrderedFrag × T) MergeFrag)
    (storage : bald_input_storage.LinkStorage) (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (good : GoodScan sec st g)
    (results : Slice T) (expand : T2) :
    Gives (expand_table inst storage sec results expand) fun r => r.1.val.length = st.length ∧
      ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row, r.1.val[k]? = some row ∧
        RowOf sec st g results.val (fun o t => inst.call expand (o,t)) k f row := by
  unfold expand_table
  refine Gives.step fun _ equal => ?_
  have equal := same_length _ _ _ equal
  rw [good.size] at equal
  simp only [bald_input_storage.LinkStorage.slice_zeroed,core.slice.Slice.iter_mut,bind_ok]
  dsimp only [uncurry]
  refine Gives.step fun fragments started => ?_
  have started := walk_start sec st g fragments started
  refine Gives.step fun back ran => Gives.ret ?_
  dsimp only
  generalize zero : (Slice.from (List.replicate (Slice.len results).val (default : MergeFrag)) _ : Slice MergeFrag) = rows at ran
  have zeros : rows.val.length = st.length := by rw [← zero]; simp [equal]
  clear zero
  let Written (k : Nat) (back : Rows) : Prop := ∀ im, im.slice.val.length = st.length → (back im).slice.val.length = st.length ∧
    (∀ (j : Nat) (f : FragStage), j < k → st[j]? = some f → ∃ row, (back im).slice.val[j]? = some row ∧
      RowOf sec st g results.val (fun o t => inst.call expand (o,t)) j f row) ∧
    ∀ j, k ≤ j → (back im).slice.val[j]? = im.slice.val[j]?
  unfold expand_table_loop at ran
  refine Gives.loops (post := fun r => r.slice.val.length = st.length ∧ ∀ (k : Nat) (f : FragStage), st[k]? = some f →
      ∃ row, r.slice.val[k]? = some row ∧ RowOf sec st g results.val (fun o t => inst.call expand (o,t)) k f row)
    (fun x : core.slice.iter.IterMut MergeFrag × Rows × InOrder n => ∃ k, k ≤ st.length ∧
      x.1.slice.val.length = st.length ∧ x.1.i = k ∧ Written k x.2.1 ∧ Walk sec st g k x.2.2) ?_
    ⟨0,Nat.zero_le _,zeros,rfl,fun im len => ⟨len,fun j f lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩,started⟩ back ran
  rintro ⟨iter,back,walker⟩ ⟨k,within,len,pos,waits,walk⟩
  dsimp only at len pos waits walk
  dsimp only [uncurry]
  unfold expand_table_loop.body
  refine Gives.step fun x next => ?_
  obtain ⟨y,run,same,nothing,cases_⟩ := Straight.result (core.slice.iter.IteratorIterMut.next.spec iter)
  rw [next] at run
  have : x = y := by simpa using run
  subst this
  obtain ⟨o,iter1,next_back⟩ := x
  dsimp only at same nothing cases_
  cases o with
  | none =>
    have over : st.length ≤ k := by rw [← len,← pos]; exact cases_.1
    obtain rfl : k = st.length := le_antisymm within over
    dsimp only
    refine Gives.ret ?_
    dsimp only
    rw [nothing]
    obtain ⟨len_,done_,_⟩ := waits iter1 (by rw [same]; exact len)
    exact ⟨len_,fun j f at_ => done_ j f (List.getElem?_eq_some_iff.mp at_).1 at_⟩
  | some old =>
    obtain ⟨lt,_,fwd,write⟩ := cases_
    have lt : k < st.length := by rw [← len,← pos]; exact lt
    have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem lt
    refine Gives.step fun x taken => ?_
    obtain ⟨walk1,o,eq,shard,in_off,length,off,off_,record⟩ := (walk_next good walk x taken).2 _ at_
    obtain ⟨o1,walker1⟩ := x
    dsimp only at eq walk1
    subst eq
    dsimp only
    refine Gives.step fun t got_ => Gives.step fun row made => Gives.ret ?_
    have got_ := at_slice t got_
    refine ⟨k+1,lt,by dsimp only; rw [same]; exact len,by dsimp only; omega,?_,walk1⟩
    intro im im_
    dsimp only
    rw [write]
    obtain ⟨len_,done_,rest_⟩ := waits { im with slice := im.slice.setAtNat iter.i row } (by simpa [Slice.setAtNat] using im_)
    refine ⟨len_,fun j f less at' => ?_,fun j more => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
      · exact done_ j f less at'
      · rw [at_] at at'
        cases at'
        refine ⟨row,?_,o,t,off,made,got_,shard,in_off,length,off_,record⟩
        rw [rest_ _ (le_refl _)]
        simp [Slice.setAtNat,pos,im_,lt]
    · rw [rest_ j (by omega)]
      have : iter.i ≠ j := by omega
      simp [Slice.setAtNat,List.getElem?_set,this]

theorem result_owned : DEDUP_OWNED = ok 2147483648#u32 := by unfold DEDUP_OWNED; rfl

/-- A compact result of a fragment, moved to the shard's place. -/
theorem rebased_sound {shards : Std.Usize} (o : OrderedFrag) (word : Std.U32) (bases : Array Std.U32 shards) (out : Nat) (owned : Bool)
    (small : out < 2^31) (tag : word.val = out + if owned then 2^31 else 0) (base : Std.U32) (at_ : bases.val[o.shard.val]? = some base)
    (room : out + base.val < 2^32) :
    Gives (rebased o word bases) fun row => row.in_off = o.in_off ∧ row.len = o.len ∧ row.out_off.val = out + base.val ∧ row.owned = owned := by
  unfold rebased
  simp only [result_owned,lift,bind_ok]
  refine Gives.step fun i got_ => ?_
  have got_ := at_array i got_
  rw [at_] at got_
  cases got_
  have high : (word &&& 2147483648#u32).val = if owned then 2^31 else 0 := by
    rw [UScalar.val_and,show (2147483648#u32 : Std.U32).val = 2^31 from rfl,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq,tag]
    cases owned
    · have : ¬(out + 0) / 2^31 % 2 = 1 := by omega
      simp [this]
      omega
    · have : (out + 2^31) / 2^31 % 2 = 1 := by omega
      simp only [ite_true,this,decide_true,Bool.toNat_true,Nat.one_mul]
  have low : (word &&& ~~~2147483648#u32).val = out := by
    have : (~~~2147483648#u32 : Std.U32).val = 2^31 - 1 := by decide +kernel
    rw [UScalar.val_and,this,Nat.and_two_pow_sub_one_eq_mod,tag]
    split <;> omega
  obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 (word &&& ~~~2147483648#u32) base (by scalar_tac)
  simp only [run,wraps,bind_ok]
  refine Gives.ret ⟨rfl,rfl,by dsimp only; rw [sum,low],?_⟩
  dsimp only
  have : (word &&& 2147483648#u32) = 0#u32 ↔ owned = false := by
    rw [UScalar.eq_equiv,high]
    cases owned <;> simp
  cases owned <;> simp [this]

/-- An exact result of a fragment. The caller adds the shard's place. -/
theorem exact_sound (o : OrderedFrag) (word : ExactResult) (out : Nat) (owned : Bool) (small : out < 2^32)
    (tag : word.1.val = out + if owned then 2^32 else 0) (shard : o.shard.val < 256) :
    Gives (exact_fragment o word) fun row => row.in_off = o.in_off ∧ row.len = o.len ∧ row.out_off.val = out ∧ row.owned = owned ∧
      row.shard.val = o.shard.val := by
  unfold exact_fragment ExactResult.fragment core.sync.atomic.AtomicU64Align8U64.load
  have small32 : 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 := ⟨by decide,by decide⟩
  simp only [lift,bind_ok,Straight.shr word.1 32#i32 small32,Straight.shrU64 word.1 32#i32 small32]
  refine Gives.ret ⟨rfl,rfl,?_,?_,?_⟩
  · dsimp only
    rw [UScalar.cast_val_eq,tag]
    show (out + if owned then 2^32 else 0) % 2^32 = out
    split <;> omega
  · have value : (⟨word.1.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = if owned then 1 else 0 := by
      show (word.1.bv >>> (32#i32 : Std.I32).toNat).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      show word.1.val / 2^32 = _
      rw [tag]
      split <;> omega
    dsimp only
    generalize (⟨word.1.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64) = high at value ⊢
    have : high = 0#u64 ↔ owned = false := by
      rw [UScalar.eq_equiv,value]
      cases owned <;> simp
    cases owned <;> simp [this]
  · dsimp only
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt shard

#print axioms expand_sound
#print axioms rebased_sound
#print axioms exact_sound
end bald_layout_bin_merge_dedup
