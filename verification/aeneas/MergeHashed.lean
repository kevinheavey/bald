import MergeBook
import MergeLongTable

/-! One section's fragments in one shard, merged by their hashes. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table
variable {σ : Type} [Foreign σ]

abbrev Hashes := Std.U64 × Std.U64

/-- The second hash of a fragment with its length. -/
def Names (scanned : Bool) (f : FragScan) (bytes : List Std.U8) (len : Nat) (id : Std.U64) : Prop :=
  if scanned then id = f.id else
    ∃ (s : Slice Std.U8) (h : Std.U64) (l : Std.U32), s.val = bytes ∧ l.val = len ∧ merge_hash2 s = ok h ∧ FragScan.identity h l = ok id

/-- The result of a fragment gives the place of an entry with its hashes. -/
def Placed (scanned : Bool) (data : Slice Std.U8) (long : Slice LongFrag) (align : Nat) (e : Owned Hashes) (f : FragScan)
    (word : Nat) (owned : Bool) : Prop :=
  ∃ bytes, Covers data long f bytes ∧ e.len = bytes.length ∧ e.key.1 = f.h ∧ Names scanned f bytes bytes.length e.key.2 ∧
    e.out % align = 0 ∧ e.out < 2^31 ∧ word = e.out + if owned then 2^31 else 0

/-- The table knows only kept fragments. -/
def Known (kept : List (Owned Hashes)) (s : Slot) : Prop :=
  ∃ e ∈ kept, s.hash = e.key.1 ∧ s.hash2 = e.key.2 ∧ s.len.val = e.len ∧ s.out.val = e.out

abbrev Cell := core.sync.atomic.Atomic Std.U32 (core.sync.atomic.private.Align4 Std.U32)

theorem dedup_hashed_sound {S : Type} (sinks : Sink S) (check scanned : Bool) (own : Slice FragScan) (long : Slice LongFrag)
    (data : Slice Std.U8) (t : Table) (output : Slice Cell) (align start : Std.U64) (sink : S)
    (size : FragScan → Nat) (sized : ∀ f ∈ own.val, ∀ l, FragScan.len f long = ok l → 0 < l.val ∧ l.val ≤ size f)
    (pow : ∃ k, align.val = 2^k) (one : check = false → align.val = 1)
    (kept : List (Owned Hashes)) (before_ : start.val ≤ 2^31 → Book kept start.val ∧ Among (Known kept) t.slots)
    (room : start.val + left_over size align.val own.val 0 < 2^63) :
    Gives (dedup_hashed check scanned sinks (own,long) data t output align start sink) fun r =>
      start.val ≤ r.2.1.val ∧ r.2.1.val ≤ start.val + left_over size align.val own.val 0 ∧ (r.2.1.val ≤ 2^31 →
        ∃ after, Merged (Placed scanned data long align.val) own.val (output.val.map fun w => w.1.val) kept after own.val.length ∧
          Book after r.2.1.val ∧ Among (Known after) r.1.slots) := by
  unfold dedup_hashed
  dsimp only
  refine Gives.step fun al fixed => ?_
  have al_ : align = al := fixed_align check align al one fixed
  subst al_
  refine Gives.step fun _ equal => ?_
  have equal := same_length own output _ equal
  refine Gives.step fun a first => Gives.step fun z second => Gives.step fun it third => ?_
  have first := start_slice own a first
  have second := start_pair a output z second
  have third := start_count _ z it third
  refine Gives.step fun r ran => Gives.ret ?_
  let words := output.val.map fun w => w.1.val
  let budget := start.val + left_over size align.val own.val 0
  let Inv (x : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter FragScan)
      (core.slice.iter.Iter Cell)) × Slots × alloc.vec.Vec Std.U64 × Std.Usize × Std.U64 × S) : Prop :=
    ∃ k, x.1.iter = ⟨⟨own,k⟩,⟨output,k⟩⟩ ∧ k ≤ own.val.length ∧ start.val ≤ x.2.2.2.2.1.val ∧
      x.2.2.2.2.1.val + left_over size align.val own.val k ≤ budget ∧ (x.2.2.2.2.1.val ≤ 2^31 → ∃ after,
        Merged (Placed scanned data long align.val) own.val words kept after k ∧ Book after x.2.2.2.2.1.val ∧
        Among (Known after) x.2.1)
  let Post (r : Slots × alloc.vec.Vec Std.U64 × Std.Usize × Std.U64 × S) : Prop :=
    start.val ≤ r.2.2.2.1.val ∧ r.2.2.2.1.val ≤ budget ∧ (r.2.2.2.1.val ≤ 2^31 →
      ∃ after, Merged (Placed scanned data long align.val) own.val words kept after own.val.length ∧
        Book after r.2.2.2.1.val ∧ Among (Known after) r.1)
  have begins : Inv (it,t.slots,t.occupied,t.used,start,sink) :=
    ⟨0,by rw [third,second,first],Nat.zero_le _,le_refl _,le_refl _,fun fits => ⟨kept,⟨List.suffix_refl _,
      fun _ lt => absurd lt (Nat.not_lt_zero _),fun e me => .inl me⟩,(before_ fits).1,(before_ fits).2⟩⟩
  refine Gives.loops (post := Post) Inv ?_ begins r ran
  rintro ⟨iter,now,bits,used,top,out_⟩ ⟨k,place,within,later,spent,good⟩
  dsimp only at place later spent good
  dsimp only [uncurry]
  unfold dedup_hashed_loop.body
  refine Gives.step fun x next => ?_
  obtain ⟨o,next,mapped⟩ := counted x next
  rw [place] at next
  obtain ⟨stop,go⟩ := next_pair (by exact equal) rfl _ next
  obtain ⟨p,iter1⟩ := x
  dsimp only at mapped
  subst mapped
  cases p with
  | none =>
    have : k = own.val.length := le_antisymm within (stop rfl)
    subst this
    exact Gives.ret ⟨later,(Nat.le_add_right ..).trans spent,good⟩
  | some p =>
    obtain ⟨index,scan,slot⟩ := p
    obtain ⟨at_,at',keep,keep',fwd,fwd'⟩ := go _ rfl
    dsimp only at at_ at' keep keep' fwd fwd'
    have forward : iter1.iter = ⟨⟨own,k+1⟩,⟨output,k+1⟩⟩ := by
      obtain ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,_⟩ := iter1
      simp_all
    have word : words[k]? = some slot.1.val := by simp [words,at']
    simp only [lift,bind_ok]
    maybe_add
    refine Gives.step fun o1 _ => Gives.step fun iter2 same => ?_
    have same : iter2 = iter1 := by
      cases o1 with
      | none => simpa [eq_comm] using same
      | some n =>
        simpa [prefetch_fragment,eq_comm] using same
    subst same
    refine Gives.step fun l len => ?_
    refine Gives.step fun s one_ => Gives.step fun frag two_ => ?_
    obtain ⟨covers,length⟩ := cut_out data s frag scan l long len one_ two_
    refine Gives.step fun id named => ?_
    have names : Names scanned scan frag.val frag.val.length id := by
      cases scanned
      · rw [ite_eq_right (by simp)] at named
        obtain ⟨h2,hashed,named⟩ := bound named
        exact ⟨frag,h2,l,rfl,length.symm,hashed,named⟩
      · have : scan.id = id := by simpa [FragScan.impl.id] using named
        exact this.symm
    have ⟨long_,fits⟩ := sized scan (List.mem_of_getElem? at_) l len
    have left := left_step (size := size) (align := align.val) at_
    refine Gives.step fun got_ insert => ?_
    have some_ : 0 < align.val := by obtain ⟨n,eq⟩ := pow; rw [eq]; positivity
    have sound (entries : Slot → Prop) (h : Among entries now) :=
      get_or_insert_sound check ⟨now,bits,used,()⟩ scan.h id frag align top some_ entries h got_ insert
    obtain ⟨⟨out,owned⟩,table,local1⟩ := got_
    dsimp only at sound ⊢
    refine Gives.step fun sink1 _ => Gives.step fun i4 tag => Gives.step fun _ put => ?_
    have put : slot.1 = i4 := by
      by_contra no
      have : (if slot.1 = i4 then ok () else fail .undef : Result Unit) = ok _ := put
      simp [no] at this
    have l64 : (UScalar.cast .U64 (Slice.len frag)).val = l.val := by
      have : (Slice.len frag).val = l.val := by simpa using length
      rw [UScalar.cast_val_eq,this]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    -- The end of the shard never moves back, whether the entries are sound or not.
    have moves : top.val ≤ local1.val ∧ local1.val + left_over size align.val own.val (k+1) ≤ budget := by
      rcases sound (fun _ => True) (fun _ _ _ => trivial) with ⟨_,end_,_⟩ | ⟨_,upped,sum,_⟩
      · subst end_
        exact ⟨le_refl _,by omega⟩
      · obtain ⟨above,near,_⟩ := align_up_exact top align pow (by omega) out upped
        have sum := sum.val (by rw [l64]; omega)
        rw [l64] at sum
        exact ⟨by omega,by omega⟩
    refine Gives.ret ⟨k+1,forward,(List.getElem?_eq_some_iff.mp at_).1,later.trans moves.1,moves.2,fun fits_ => ?_⟩
    dsimp only at fits_ ⊢
    obtain ⟨after,merged,booked,known⟩ := good (moves.1.trans fits_)
    have done_ (e : Owned Hashes) (len_ : e.len = l.val) (key : e.key = (scan.h,id)) (even : e.out % align.val = 0)
        (at_out : e.out = out.val) (small : out.val < 2^31) :
        Placed scanned data long align.val e scan slot.1.val owned := by
      have value := tagged out owned small i4 tag
      exact ⟨frag.val,covers,by rw [len_,length],by rw [key],by rw [key]; exact names,even,by omega,by rw [put,value,at_out]⟩
    rcases sound (Known after) known with ⟨old,end_,among',s,⟨e,me,k1,k2,k3,k4⟩,serves,out_eq⟩ | ⟨new,upped,sum,among'⟩
    · subst old end_
      have spot : e.out = out.val := by rw [← k4,out_eq]
      have even : e.out % align.val = 0 := by
        cases check
        · rw [one rfl]; exact Nat.mod_one _
        · rw [← k4]; exact even_out pow (serves.aligned rfl)
      have small := booked.below e me
      have len_ : e.len = l.val := by rw [← k3,serves.len,length]
      exact ⟨after,merged.same me at_ word (done_ e len_ (Prod.ext (by rw [← k1,serves.hash]) (by rw [← k2,serves.hash2])) even spot (by omega)),
        booked,among'⟩
    · subst new
      obtain ⟨above,near,even⟩ := align_up_exact top align pow (by omega) out upped
      have sum := sum.val (by rw [l64]; omega)
      rw [l64] at sum
      let e : Owned Hashes := ⟨(scan.h,id),l.val,out.val⟩
      refine ⟨e :: after,merged.new e at_ word (done_ e rfl rfl even rfl (by omega)),booked.add e above (by dsimp only [e]; omega),?_⟩
      refine among'.imp fun s hs => ?_
      rcases hs with ⟨x,mx,rest⟩ | rfl
      · exact ⟨x,List.mem_cons_of_mem _ mx,rest⟩
      · refine ⟨e,List.mem_cons_self ..,rfl,rfl,?_,?_⟩
        · have : (Slice.len frag).val = l.val := by simpa using length
          simp only [fresh,UScalar.cast_val_eq,this,e]
          exact Nat.mod_eq_of_lt (by scalar_tac)
        · simp only [fresh,UScalar.cast_val_eq,e]
          exact Nat.mod_eq_of_lt (by show out.val < 2^32; omega)

#print axioms dedup_hashed_sound
end bald_layout_bin_merge_dedup
