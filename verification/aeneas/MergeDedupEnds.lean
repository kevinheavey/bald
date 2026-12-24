import MergeHashed
import MergeProbe

/-! That the merge of one section's fragments by their hashes returns. A result
word belongs to the caller, and the model of its write says what the word ends up
as. So the statement is that there are result words for which the merge returns. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table
variable {σ : Type} [Foreign σ]

/-- One round of a loop that goes on. -/
theorem _root_.PartialLoop.Ends.next {α β : Type} {body : α → Result (ControlFlow α β)} {post : β → Prop} {x y : α}
    (run : body x = ok (cont y)) (rest : Ends (loop body y) post) : Ends (loop body x) post := by
  rw [loop.eq_1]; simpa [run] using rest

theorem _root_.PartialLoop.Ends.last {α β : Type} {body : α → Result (ControlFlow α β)} {post : β → Prop} {x : α} {y : β}
    (run : body x = ok (done y)) (is : post y) : Ends (loop body x) post := by
  rw [loop.eq_1]; exact ⟨y,by simp [run],is⟩

theorem element_at {T : Type} (s : Slice T) (k : Nat) {x : T} (at_ : s.val[k]? = some x) :
    core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = ok (some x,⟨s,k+1⟩) := by
  obtain ⟨⟨o,⟨s',i⟩⟩,run⟩ := element_returns (⟨s,k⟩ : core.slice.iter.Iter T)
  obtain ⟨keep,stop,go⟩ := next_element _ run
  dsimp only at keep stop go
  cases o with
  | none => have := (stop rfl).1; have := (List.getElem?_eq_some_iff.mp at_).1; omega
  | some y =>
    obtain ⟨here,fwd⟩ := go y rfl
    rw [at_] at here
    cases here
    rw [run,keep,fwd]

theorem element_end {T : Type} (s : Slice T) (k : Nat) (over : s.val.length ≤ k) :
    core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = ok (none,⟨s,k⟩) := by
  obtain ⟨⟨o,rest⟩,run⟩ := element_returns (⟨s,k⟩ : core.slice.iter.Iter T)
  obtain ⟨keep,stop,go⟩ := next_element _ run
  dsimp only at keep stop go
  cases o with
  | none => rw [run,(stop rfl).2]
  | some y => have := (List.getElem?_eq_some_iff.mp (go y rfl).1).1; omega

theorem pair_at {A B : Type} (a : Slice A) (b : Slice B) (k : Nat) {x : A} {y : B} (ax : a.val[k]? = some x) (by_ : b.val[k]? = some y) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter A)
      (core.iter.traits.iterator.IteratorSliceIter B) ⟨⟨a,k⟩,⟨b,k⟩⟩ = ok (some (x,y),⟨⟨a,k+1⟩,⟨b,k+1⟩⟩) := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [element_at a k ax,element_at b k by_,bind_ok,uncurry]

theorem pair_end {A B : Type} (a : Slice A) (b : Slice B) (k : Nat) (over : a.val.length ≤ k) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter A)
      (core.iter.traits.iterator.IteratorSliceIter B) ⟨⟨a,k⟩,⟨b,k⟩⟩ = ok (none,⟨⟨a,k⟩,⟨b,k⟩⟩) := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [element_end a k over,bind_ok,uncurry]

/-- A sink that takes n more fragments. -/
def Accepts {S : Type} (sinks : Sink S) (open_ : S → Nat → Prop) : Prop :=
  (∀ s n, open_ s (n+1) → open_ s n) ∧ ∀ s n a b c, open_ s (n+1) → Ends (sinks.push s a b c) fun s' => open_ s' n

/-- Each fragment of the scan has a length, and its bytes are in the section. -/
def Cuts (data : Slice Std.U8) (long : Slice LongFrag) (size : FragScan → Nat) (own : List FragScan) : Prop :=
  ∀ f ∈ own, ∃ l, FragScan.len f long = ok l ∧ 0 < l.val ∧ l.val ≤ size f ∧ f.in_off.val + l.val ≤ data.val.length

theorem cut_ends {data : Slice Std.U8} {f : FragScan} {l : Std.U32} (inside : f.in_off.val + l.val ≤ data.val.length) :
    ∃ s frag, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data { start := UScalar.cast .Usize f.in_off } = ok s ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := UScalar.cast .Usize l } = ok frag := by
  have one : (UScalar.cast .Usize f.in_off : Std.Usize).val ≤ data.val.length := by rw [small_size]; omega
  obtain ⟨s,first,rest⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data
      { start := UScalar.cast .Usize f.in_off } = ok s ∧ s.val = data.val.drop f.in_off.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · exact ⟨_,rfl,by simp [small_size]⟩
    · rename_i no; exact absurd (by simpa [UScalar.le_equiv] using one) no
  have two : (UScalar.cast .Usize l : Std.Usize).val ≤ s.val.length := by rw [small_size,rest,List.length_drop]; omega
  obtain ⟨frag,second⟩ : Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := UScalar.cast .Usize l }) := by
    unfold Returns
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
    split
    · exact ⟨_,rfl⟩
    · rename_i no; exact absurd (by simpa [UScalar.le_equiv] using two) no
  exact ⟨s,frag,first,second⟩

theorem tag_returns (out : Std.U64) (owned : Bool) : Returns (dedup_result out owned) := by
  have tag : DEDUP_OWNED = ok 2147483648#u32 := by unfold DEDUP_OWNED; rfl
  unfold dedup_result
  simp only [tag,bind_ok,lift]
  cases owned <;> simp only [bind_ok,Bool.false_eq_true,ite_true,ite_false] <;> exact ⟨_,rfl⟩

/-- What a table needs so that n more fragments can be looked up. -/
structure Open (t : Table) (n : Nat) : Prop where
  sound : Tidy t.slots t.occupied.val t.used.val
  least : 4 ≤ t.slots.val.length
  few : t.used.val < t.slots.val.length
  room : 2 * t.slots.val.length < Std.Usize.max
  limit : 6 * (t.used.val + n) + 8 < Std.Usize.max

/-- Words that nobody changes any more. The model makes the result words this way. -/
def Settled {W : Type} (cells : List (W × (W → W))) : Prop := ∀ c ∈ cells, c = (c.1,fun _ => c.1)

theorem Settled.cons {W : Type} (w : W) {rest : List (W × (W → W))} (all : Settled rest) : Settled ((w,fun _ => w) :: rest) := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl | mem
  · rfl
  · exact all c mem

theorem hashed_runs {S : Type} (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_) (hashable : Hashable (σ := σ))
    (check scanned : Bool) (own : Slice FragScan) (long : Slice LongFrag) (data : Slice Std.U8) (align : Std.U64)
    (size : FragScan → Nat) (cuts : Cuts data long size own.val) (pow : ∃ k, align.val = 2^k) (many : own.val.length + 8 ≤ Std.Usize.max)
    (later B : Nat) (big : B ≤ 2^63) :
    ∀ (n k : Nat) (t : Table) (top : Std.U64) (sink : S), k + n = own.val.length → Open t (n + later) →
      top.val + left_over size align.val own.val k < B → open_ sink (n + later) →
      ∃ ws : List Cell, ws.length = n ∧ Settled ws ∧ ∀ output : Slice Cell, output.val.length = own.val.length → output.val.drop k = ws →
        ∀ it, it.iter = ⟨⟨own,k⟩,⟨output,k⟩⟩ → it.count.val = k →
          Ends (dedup_hashed_loop check scanned sinks it data t top sink own long align) fun r => Open r.1 later ∧ r.2.1.val < B ∧ open_ r.2.2 later
  | 0, k, t, top, sink, all, tab, budget, more => by
    rw [Nat.zero_add] at tab more
    refine ⟨[],rfl,fun _ h => (List.not_mem_nil h).elim,fun output same _ it place number => ?_⟩
    unfold dedup_hashed_loop
    refine Ends.last (y := (t,top,sink)) ?_ ⟨tab,by dsimp only; omega,more⟩
    dsimp only [uncurry]
    unfold dedup_hashed_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
    rw [place]
    have stop := pair_end own output k (by omega)
    simp only [stop,bind_ok,uncurry]
  | n+1, k, t, top, sink, all, tab, budget, more => by
    rw [Nat.add_right_comm] at more
    have lt : k < own.val.length := by omega
    have at_ : own.val[k]? = some own.val[k] := List.getElem?_eq_getElem lt
    generalize own.val[k] = scan at at_
    obtain ⟨l,len,long_,fits,inside⟩ := cuts scan (List.mem_of_getElem? at_)
    have left := left_step (size := size) (align := align.val) at_
    have some_ : 0 < align.val := by obtain ⟨n,eq⟩ := pow; rw [eq]; positivity
    obtain ⟨s,frag,one_,two_⟩ := cut_ends inside
    obtain ⟨_,length⟩ := cut_out data s frag scan l long len one_ two_
    obtain ⟨id,named⟩ : Returns (if scanned = true then FragScan.impl.id scan else do
        let i3 ← merge_hash2 frag
        FragScan.identity i3 l) := by
      split
      · exact ⟨_,rfl⟩
      · obtain ⟨h2,run⟩ := hashable.2 frag
        obtain ⟨i,run'⟩ := identity_returns h2 l
        exact ⟨i,by simp only [run,run',bind_ok]⟩
    obtain ⟨⟨⟨out,owned⟩,table1,top1⟩,insert,sound1,least1,few1,room1,used1⟩ := get_or_insert_ends check t scan.h id frag align top
      tab.sound tab.least tab.few tab.room (by have := tab.limit; omega) pow (by unfold Fits; omega)
    dsimp only at sound1 least1 few1 room1 used1
    have l64 : (UScalar.cast .U64 (Slice.len frag)).val = l.val := by
      have : (Slice.len frag).val = l.val := by simpa using length
      rw [UScalar.cast_val_eq,this]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have budget1 : top1.val + left_over size align.val own.val (k+1) < B := by
      rcases get_or_insert_sound check t scan.h id frag align top some_ (fun _ => True) (fun _ _ _ => trivial) _ insert with ⟨_,end_,_⟩ | ⟨_,upped,sum,_⟩
      · dsimp only at end_
        subst end_
        omega
      · dsimp only at upped sum
        obtain ⟨above,near,_⟩ := align_up_exact top align pow (by omega) out upped
        have sum := sum.val (by rw [l64]; omega)
        rw [l64] at sum
        omega
    obtain ⟨sink1,sent,more1⟩ : Ends (if owned = true then sinks.push sink scan.in_off l (UScalar.cast .U32 out) else ok sink) fun s =>
        open_ s (n + later) := by
      split
      · exact takes.2 _ _ _ _ _ more
      · exact Ends.ret (takes.1 _ _ more)
    obtain ⟨word,tag⟩ := tag_returns out owned
    have tab1 : Open table1 (n + later) := ⟨sound1,least1,few1,room1,by have := tab.limit; omega⟩
    obtain ⟨ws,size_,fixed,rest⟩ := hashed_runs sinks takes hashable check scanned own long data align size cuts pow many later B big n (k+1) table1 top1 sink1
      (by omega) tab1 budget1 more1
    refine ⟨(word,fun _ => word) :: ws,by rw [List.length_cons,size_],fixed.cons word,fun output same is it place number => ?_⟩
    have lt' : k < output.val.length := by omega
    rw [List.drop_eq_getElem_cons lt'] at is
    obtain ⟨head,tail⟩ := List.cons.inj is
    have at' : output.val[k]? = some (word,fun _ => word) := by rw [List.getElem?_eq_getElem lt',head]
    have eight : (8#usize : Std.Usize).val = 8 := rfl
    have one : (1#usize : Std.Usize).val = 1 := rfl
    obtain ⟨c,run1,wraps1,sum1⟩ := Straight.plusSize it.count 1#usize (by omega)
    obtain ⟨i,run2,wraps2,_⟩ := Straight.plusSize it.count 8#usize (by omega)
    have ran := rest output same tail ⟨⟨⟨own,k+1⟩,⟨output,k+1⟩⟩,c⟩ rfl (by dsimp only; omega)
    unfold dedup_hashed_loop at ran ⊢
    refine Ends.next (y := (⟨⟨⟨own,k+1⟩,⟨output,k+1⟩⟩,c⟩,table1,top1,sink1)) ?_ ran
    dsimp only [uncurry]
    unfold dedup_hashed_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
    rw [place]
    have here := pair_at own output k at_ at'
    simp only [here,run1,run2,wraps2,lift,bind_ok,uncurry]
    obtain ⟨o1,got_⟩ : Returns (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice FragScan) own i) := ⟨_,rfl⟩
    have wrote : publish (word,fun _ => word) word = ok () := by simp [publish]
    simp only [got_,len,one_,two_,named,insert,sent,tag,wrote,bind_ok,uncurry]
    cases o1 <;> simp [prefetch_fragment]

theorem align_fixed {check : Bool} {align : Std.U64} (one : check = false → align.val = 1) (some_ : check = true → 1 < align.val) :
    fragment_align check align = ok align := by
  unfold fragment_align
  cases check
  · have : align = 1#u64 := UScalar.eq_of_val_eq (one rfl)
    subst this
    simp [massert]
  · have : align > 1#u64 := by rw [gt_iff_lt,UScalar.lt_equiv]; exact some_ rfl
    simp [massert,this]

theorem lengths_same {A B : Type} (a : Slice A) (b : Slice B) (same : b.val.length = a.val.length) : massert (Slice.len a = Slice.len b) = ok () :=
  Straight.holds _ (UScalar.eq_of_val_eq (by simp [same]))

theorem pair_starts {A B : Type} (a : Slice A) (b : Slice B) : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter A)
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B) ⟨a,0⟩ b = ok ⟨⟨a,0⟩,⟨b,0⟩⟩ := by
  have made := core.iter.traits.iterator.Iterator.zip.trait_default.spec (core.iter.traits.iterator.IteratorSliceIter A)
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter B) ⟨a,0⟩ b
      ⟨⟨b,0⟩,by simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]⟩
  obtain ⟨w,run,_⟩ := Straight.result made
  rw [run,start_pair _ _ w run]

/-- The merge of a section's fragments in one shard returns, for the result words that it writes. The table and the sink
can then take `later` fragments of other sections. -/
theorem dedup_hashed_ends {S : Type} (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_) (hashable : Hashable (σ := σ))
    (check scanned : Bool) (own : Slice FragScan) (long : Slice LongFrag) (data : Slice Std.U8) (t : Table) (align start : Std.U64) (sink : S)
    (size : FragScan → Nat) (cuts : Cuts data long size own.val) (pow : ∃ k, align.val = 2^k) (one : check = false → align.val = 1)
    (some_ : check = true → 1 < align.val) (many : own.val.length + 8 ≤ Std.Usize.max) (later : Nat)
    (tab : Open t (own.val.length + later)) (budget : start.val + left_over size align.val own.val 0 < 2^63) (more : open_ sink (own.val.length + later)) :
    ∃ output : Slice Cell, output.val.length = own.val.length ∧ Settled output.val ∧
      Ends (dedup_hashed check scanned sinks (own,long) data t output align start sink) fun r =>
        Open r.1 later ∧ r.2.1.val ≤ start.val + left_over size align.val own.val 0 ∧ open_ r.2.2 later := by
  obtain ⟨ws,size_,fixed,runs⟩ := hashed_runs sinks takes hashable check scanned own long data align size cuts pow many later
    (start.val + left_over size align.val own.val 0 + 1) (by omega) own.val.length 0 t start sink (Nat.zero_add _) tab (by omega) more
  obtain ⟨output,is⟩ : ∃ output : Slice Cell, output.val = ws := ⟨Slice.from ws (by rw [size_]; exact own.property),by simp⟩
  have same : output.val.length = own.val.length := by rw [is]; exact size_
  refine ⟨output,same,by rw [is]; exact fixed,?_⟩
  obtain ⟨e,begun,place,zero⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (core.iter.traits.iterator.IteratorSliceIter FragScan)
      (core.iter.traits.iterator.IteratorSliceIter Cell)) ⟨⟨own,0⟩,⟨output,0⟩⟩)
  have first : core.slice.Slice.iter own = ok ⟨own,0⟩ := rfl
  unfold dedup_hashed
  dsimp only [uncurry]
  simp only [align_fixed one some_,lengths_same own output same,first,pair_starts,begun,bind_ok]
  exact (runs output same is e place (by rw [zero]; rfl)).imp fun r ⟨tab,top,more⟩ => ⟨tab,by omega,more⟩

#print axioms dedup_hashed_ends
#print axioms hashed_runs
end bald_layout_bin_merge_dedup
