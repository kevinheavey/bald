import MergeBook

/-! One section's fragments in one shard, merged by their bytes. The hash table
is behind a trait, and HonestTable says what the proof needs of it. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core
variable {σ : Type} [Foreign σ]

abbrev Bytes := List Std.U8

/-- These bytes start here in the section. -/
def StartsAt (data : Slice Std.U8) (start : Nat) (frag : Slice Std.U8) : Prop :=
  frag.val = (data.val.drop start).take frag.val.length

/-- What the table of the exact loop does. `knows t b o` says that the table
has an entry with these bytes at this place, which it keeps in 32 bits. -/
structure HonestTable {T : Type} (inst : ExactTable T) (data : Slice Std.U8) (knows : T → Bytes → Nat → Prop) : Prop where
  place : ∀ t h start (frag : Slice Std.U8) (align top : Std.U64), StartsAt data start.val frag →
    Gives (inst.place t h start frag align top) fun r =>
      (r.1.2 = false ∧ (∃ o : Std.U32, r.1.1 = UScalar.cast .U64 o ∧ knows t frag.val o.val ∧ o.val &&& (align.val - 1) = 0) ∧
        ∀ b o, knows r.2 b o → knows t b o) ∨
      (r.1.2 = true ∧ bald_arithmetic.align_up_pow2 top align = ok r.1.1 ∧
        ∀ b o, knows r.2 b o → knows t b o ∨ (b = frag.val ∧ o = (UScalar.cast .U32 r.1.1 : Std.U32).val))

theorem narrowed (o : Std.U32) : (UScalar.cast .U32 (UScalar.cast .U64 o : Std.U64) : Std.U32).val = o.val := by
  have small : o.val < 2^32 := o.hBounds
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
  show o.val % 2^64 % 2^32 = o.val
  omega

/-- The result of a fragment gives the place of an entry with its bytes. -/
def PlacedExact (data : Slice Std.U8) (long : Slice LongFrag) (align : Nat) (e : Owned Bytes) (f : FragScan)
    (word : Nat) (owned : Bool) : Prop :=
  Covers data long f e.key ∧ e.len = e.key.length ∧ e.out % align = 0 ∧ e.out < 2^32 ∧
    word = e.out + if owned then 2^32 else 0

theorem shifted_one (owned : Bool) :
    (⟨(core.convert.num.FromU64Bool.from owned).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.U64).val = if owned then 2^32 else 0 := by
  cases owned <;> decide +kernel

theorem or_high (n : Nat) (small : n < 2^32) : n ||| 2^32 = n + 2^32 := by
  have joined := Nat.two_pow_add_eq_or_of_lt small 1
  rw [Nat.mul_one] at joined
  rw [Nat.or_comm,← joined,Nat.add_comm]

theorem set_result (slot : ExactResult) (out : Std.U32) (owned : Bool) :
    Gives (ExactResult.set slot out owned) fun _ => slot.1.val = out.val + if owned then 2^32 else 0 := by
  intro u ran
  have small : out.val < 2^32 := out.hBounds
  have small32 : 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 := ⟨by decide,by decide⟩
  have both := And.intro (Straight.shl (core.convert.num.FromU64Bool.from owned) 32#i32 small32)
    (Straight.shlU64 (core.convert.num.FromU64Bool.from owned) 32#i32 small32)
  have high := shifted_one owned
  generalize (⟨(core.convert.num.FromU64Bool.from owned).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.U64) = top at both high
  unfold ExactResult.set at ran
  simp only [lift,bind_ok,both.1,both.2] at ran
  have same : slot.1 = core.convert.num.FromU64U32.from out ||| top := by
    unfold core.sync.atomic.AtomicU64Align8U64.store at ran
    by_contra no
    simp [no] at ran
  rw [same,UScalar.val_or,high,show (core.convert.num.FromU64U32.from out).val = out.val by simp]
  cases owned
  · exact Nat.or_zero _
  · exact or_high out.val small

theorem at_first {α : Type} {v : Slice α} : Gives (Slice.index_usize v 0#usize) fun x => v.val[0]? = some x := by
  intro x ran
  simp only [Slice.index_usize] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

set_option hygiene false in
/-- Runs one probe and what follows it. -/
macro "merge_probe" : tactic => `(tactic| (
  refine Gives.step fun got_ ran => ?_
  obtain ⟨⟨at_place,owned⟩,table1⟩ := got_
  try simp only [lift,bind_ok]
  refine Gives.step fun ends pushed => ?_
  obtain ⟨top1,sink1⟩ := ends
  try simp only [bind_ok]
  have stay : owned = false → top1 = top := by
    rintro rfl
    simp only [Bool.false_eq_true,ite_false,ok.injEq,Prod.mk.injEq] at pushed
    exact pushed.1.symm
  have more : owned = true → Sum at_place (UScalar.cast .U64 l) top1 := by
    rintro rfl
    simp only [ite_true] at pushed
    first
      | obtain ⟨t2,added,pushed⟩ := bound pushed
        obtain ⟨_,_,pushed⟩ := bound pushed
        simp only [ok.injEq,Prod.mk.injEq] at pushed
        exact Or.inl (by rw [← pushed.1]; exact added)
      | obtain ⟨_,_,pushed⟩ := bound pushed
        simp only [ok.injEq,Prod.mk.injEq] at pushed
        exact Or.inr pushed.1))

theorem dedup_exact_sound {T S : Type} (inst : ExactTable T) (sinks : Sink S) (check : Bool) (own : Slice FragScan)
    (long : Slice LongFrag) (data : Slice Std.U8) (knows : T → Bytes → Nat → Prop) (honest : HonestTable inst data knows) (t : T)
    (output : Slice ExactResult) (align start : Std.U64) (sink : S)
    (size : FragScan → Nat) (sized : ∀ f ∈ own.val, ∀ l, FragScan.len f long = ok l → 0 < l.val ∧ l.val ≤ size f)
    (pow : ∃ k, align.val = 2^k) (one : check = false → align.val = 1)
    (kept : List (Owned Bytes)) (before_ : start.val < 2^32 → Book kept start.val ∧
      ∀ b o, knows t b o → ∃ e ∈ kept, e.key = b ∧ e.out = o ∧ e.len = b.length)
    (room : start.val + left_over size align.val own.val 0 < 2^63) :
    Gives (dedup_exact check inst sinks (own,long) data t output align start sink) fun r =>
      start.val ≤ r.2.1.val ∧ r.2.1.val ≤ start.val + left_over size align.val own.val 0 ∧ (r.2.1.val < 2^32 →
        ∃ after, Merged (PlacedExact data long align.val) own.val (output.val.map fun w => w.1.val) kept after own.val.length ∧
          Book after r.2.1.val ∧ ∀ b o, knows r.1 b o → ∃ e ∈ after, e.key = b ∧ e.out = o ∧ e.len = b.length) := by
  unfold dedup_exact
  dsimp only
  refine Gives.step fun al fixed => ?_
  have al_ : align = al := fixed_align check align al one fixed
  subst al_
  refine Gives.step fun _ equal => ?_
  have equal := same_length own output _ equal
  refine Gives.step fun a first => Gives.step fun z second => ?_
  have first := start_slice own a first
  have second := start_pair a output z second
  let words := output.val.map fun w => w.1.val
  let budget := start.val + left_over size align.val own.val 0
  let Knows (t : T) (after : List (Owned Bytes)) : Prop := ∀ b o, knows t b o → ∃ e ∈ after, e.key = b ∧ e.out = o ∧ e.len = b.length
  let Last (last : Option (Std.U8 × Std.U32)) (after : List (Owned Bytes)) : Prop :=
    ∀ b o, last = some (b,o) → ∃ e ∈ after, e.key = [b] ∧ e.out = o.val ∧ e.len = 1 ∧ e.out % align.val = 0
  let Inv (x : core.iter.adapters.zip.Zip (core.slice.iter.Iter FragScan) (core.slice.iter.Iter ExactResult) × T × Std.U64 × S ×
      Option (Std.U8 × Std.U32)) : Prop :=
    ∃ k, x.1 = ⟨⟨own,k⟩,⟨output,k⟩⟩ ∧ k ≤ own.val.length ∧ start.val ≤ x.2.2.1.val ∧
      x.2.2.1.val + left_over size align.val own.val k ≤ budget ∧ (x.2.2.1.val < 2^32 → ∃ after,
        Merged (PlacedExact data long align.val) own.val words kept after k ∧ Book after x.2.2.1.val ∧
        Knows x.2.1 after ∧ Last x.2.2.2.2 after)
  let Post (r : T × Std.U64 × S) : Prop :=
    start.val ≤ r.2.1.val ∧ r.2.1.val ≤ budget ∧ (r.2.1.val < 2^32 →
      ∃ after, Merged (PlacedExact data long align.val) own.val words kept after own.val.length ∧
        Book after r.2.1.val ∧ Knows r.1 after)
  have begins : Inv (z,t,start,sink,none) :=
    ⟨0,by rw [second,first],Nat.zero_le _,le_refl _,le_refl _,fun fits => ⟨kept,⟨List.suffix_refl _,
      fun _ lt => absurd lt (Nat.not_lt_zero _),fun e me => .inl me⟩,(before_ fits).1,(before_ fits).2,fun _ _ no => by cases no⟩⟩
  refine Gives.loops (post := Post) Inv ?_ begins
  rintro ⟨iter,table,top,out_,last⟩ ⟨k,place,within,later,spent,good⟩
  dsimp only at place later spent good
  dsimp only [uncurry]
  unfold dedup_exact_loop.body
  refine Gives.step fun x next => ?_
  rw [place] at next
  obtain ⟨stop,go⟩ := next_pair (by exact equal) rfl _ next
  obtain ⟨p,iter1⟩ := x
  cases p with
  | none =>
    have : k = own.val.length := le_antisymm within (stop rfl)
    subst this
    exact Gives.ret ⟨later,(Nat.le_add_right ..).trans spent,fun fits => by
      obtain ⟨after,merged,booked,knowing,_⟩ := good fits
      exact ⟨after,merged,booked,knowing⟩⟩
  | some p =>
    obtain ⟨scan,slot⟩ := p
    obtain ⟨at_,at',keep,keep',fwd,fwd'⟩ := go _ rfl
    dsimp only at at_ at' keep keep' fwd fwd'
    have forward : iter1 = ⟨⟨own,k+1⟩,⟨output,k+1⟩⟩ := by
      obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := iter1
      simp_all
    have word : words[k]? = some slot.1.val := by simp [words,at']
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    refine Gives.step fun l len => ?_
    have ⟨long_,fits⟩ := sized scan (List.mem_of_getElem? at_) l len
    have left := left_step (size := size) (align := align.val) at_
    have some_ : 0 < align.val := by obtain ⟨n,eq⟩ := pow; rw [eq]; positivity
    simp only [lift,bind_ok]
    refine Gives.step fun s one_ => Gives.step fun frag two_ => ?_
    obtain ⟨covers,length⟩ := cut_out data s frag scan l long len one_ two_
    have cut : StartsAt data scan.in_off.val frag := by
      unfold StartsAt
      obtain ⟨m,len',_,eq⟩ := covers
      have : l = m := by simpa [len] using len'
      rw [length,this]
      exact eq
    -- What one probe of the table adds.
    have probe (at_place : Std.U64) (owned : Bool) (table1 : T)
        (ran : inst.place table scan.h scan.in_off frag align top = ok ((at_place,owned),table1))
        (top1 : Std.U64) (more : owned = true → Sum at_place (UScalar.cast .U64 l) top1) (stay : owned = false → top1 = top)
        (put : slot.1.val = (UScalar.cast .U32 at_place : Std.U32).val + if owned then 2^32 else 0) :
        top.val ≤ top1.val ∧ top1.val + left_over size align.val own.val (k+1) ≤ budget ∧
        ∀ after, Merged (PlacedExact data long align.val) own.val words kept after k → Book after top.val → Knows table after →
          top1.val < 2^32 → ∃ after', after <:+ after' ∧ Merged (PlacedExact data long align.val) own.val words kept after' (k+1) ∧
            Book after' top1.val ∧ Knows table1 after' ∧
              ∀ b, frag.val[0]? = some b → l.val = 1 → Last (some (b,UScalar.cast .U32 at_place)) after' := by
      have l64 : (UScalar.cast .U64 l).val = l.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have done := honest.place _ _ _ _ _ _ cut _ ran
      have ends : owned = true → top.val ≤ at_place.val ∧
          at_place.val < top.val + align.val ∧ at_place.val % align.val = 0 ∧ top1.val = at_place.val + l.val := fun new => by
        subst new
        rcases done with ⟨no,_⟩ | ⟨_,up,_⟩
        · cases no
        obtain ⟨above,near,even⟩ := align_up_exact top align pow (by omega) at_place up
        have sum := (more rfl).val (by rw [l64]; omega)
        rw [l64] at sum
        exact ⟨above,near,even,sum⟩
      refine ⟨?_,?_,fun after merged booked knowing small_ => ?_⟩
      · cases owned
        · rw [stay rfl]
        · obtain ⟨_,_,_,_⟩ := ends rfl; omega
      · cases owned
        · rw [stay rfl]; omega
        · obtain ⟨_,_,_,_⟩ := ends rfl; omega
      have single (b : Std.U8) (here : frag.val[0]? = some b) (is : l.val = 1) : frag.val = [b] := by
        rw [is] at length
        obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp length
        rw [eq] at here ⊢
        simpa using here
      rcases done with ⟨no,⟨o,is_,old,aligned⟩,less⟩ | ⟨yes,_,less⟩
      · dsimp only at no is_ old aligned less
        subst no
        subst is_
        rw [narrowed] at put
        obtain rfl := stay rfl
        obtain ⟨e,me,key,spot,len_⟩ := knowing _ _ old
        have small := booked.below e me
        have even : e.out % align.val = 0 := by rw [spot]; exact even_out pow aligned
        refine ⟨after,List.suffix_refl _,merged.same me at_ word (owned := false) ⟨by rw [key]; exact covers,by rw [len_,key],even,by omega,by rw [put,spot]⟩,
          booked,fun b o h => knowing b o (less b o h),fun b here is c o same => ?_⟩
        cases same
        exact ⟨e,me,by rw [key,single b here is],by rw [narrowed]; exact spot,by rw [len_,single b here is]; rfl,even⟩
      · dsimp only at yes less
        subst yes
        obtain ⟨above,near,even,sum⟩ := ends rfl
        have cast : (UScalar.cast .U32 at_place : Std.U32).val = at_place.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by show at_place.val < 2^32; omega)
        let e : Owned Bytes := ⟨frag.val,l.val,(UScalar.cast .U32 at_place : Std.U32).val⟩
        refine ⟨e :: after,List.suffix_cons ..,merged.new e at_ word ⟨covers,length.symm,by dsimp only [e]; rw [cast]; exact even,
          by dsimp only [e]; omega,put⟩,booked.add e (by dsimp only [e]; omega) (by dsimp only [e]; omega),fun b o h => ?_,
          fun b here is c o same => ?_⟩
        · rcases less b o h with old | ⟨rfl,rfl⟩
          · obtain ⟨x,mx,rest⟩ := knowing b o old
            exact ⟨x,List.mem_cons_of_mem _ mx,rest⟩
          · exact ⟨e,List.mem_cons_self ..,rfl,rfl,length.symm⟩
        · cases same
          exact ⟨e,List.mem_cons_self ..,by dsimp only [e]; rw [single b here is],rfl,is,by dsimp only [e]; rw [cast]; exact even⟩
    have kept_last {after' : List (Owned Bytes)} {after : List (Owned Bytes)} (lasts : Last last after)
        (more : after <:+ after') : Last last after' := fun b o eq => by
      obtain ⟨e,me,rest⟩ := lasts b o eq
      exact ⟨e,more.subset me,rest⟩
    have at_byte : ∀ b, Slice.index_usize frag 0#usize = ok b → frag.val[0]? = some b := fun b ran => at_first b ran
    split
    · rename_i single
      have single : l.val = 1 := by rw [single]; rfl
      split
      · merge_probe
        refine Gives.step fun last1 seen => Gives.step fun u put => ?_
        obtain ⟨b,here,seen⟩ := bound seen
        have seen : some (b,UScalar.cast .U32 at_place) = last1 := by simpa using seen
        subst seen
        obtain ⟨grows,spent',then_⟩ := probe at_place owned table1 ran top1 more stay (set_result slot _ owned u put)
        refine Gives.ret ⟨k+1,forward,inside,later.trans grows,spent',fun fits => ?_⟩
        obtain ⟨after,merged,booked,knowing,_⟩ := good (Nat.lt_of_le_of_lt grows fits)
        obtain ⟨after',_,merged,booked,knowing,last_⟩ := then_ after merged booked knowing fits
        exact ⟨after',merged,booked,knowing,last_ b (at_byte b here) single⟩
      · rename_i pair
        obtain ⟨byte,before⟩ := pair
        refine Gives.step fun b here => ?_
        split
        · rename_i same
          subst same
          refine Gives.step fun u put => Gives.ret ?_
          have put := set_result slot before false u put
          refine ⟨k+1,forward,inside,later,by dsimp only; omega,fun fits => ?_⟩
          obtain ⟨after,merged,booked,knowing,lasts⟩ := good fits
          obtain ⟨e,me,key,spot,len_,even⟩ := lasts b before rfl
          have here := at_byte b here
          have small := booked.below e me
          rw [single] at length
          obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp length
          have : c = b := by rw [eq] at here; simpa using here
          subst this
          refine ⟨after,merged.same me at_ word (owned := false)
            ⟨by rw [key,← eq]; exact covers,by rw [len_,key]; rfl,even,by dsimp only at fits; omega,by rw [put,spot]⟩,booked,knowing,lasts⟩
        · merge_probe
          refine Gives.step fun u put => ?_
          obtain ⟨grows,spent',then_⟩ := probe at_place owned table1 ran top1 more stay (set_result slot _ owned u put)
          refine Gives.ret ⟨k+1,forward,inside,later.trans grows,spent',fun fits => ?_⟩
          obtain ⟨after,merged,booked,knowing,_⟩ := good (Nat.lt_of_le_of_lt grows fits)
          obtain ⟨after',_,merged,booked,knowing,last_⟩ := then_ after merged booked knowing fits
          exact ⟨after',merged,booked,knowing,last_ b (at_byte b here) single⟩
    · merge_probe
      refine Gives.step fun u put => ?_
      obtain ⟨grows,spent',then_⟩ := probe at_place owned table1 ran top1 more stay (set_result slot _ owned u put)
      refine Gives.ret ⟨k+1,forward,inside,later.trans grows,spent',fun fits => ?_⟩
      obtain ⟨after,merged,booked,knowing,lasts⟩ := good (Nat.lt_of_le_of_lt grows fits)
      obtain ⟨after',more_,merged,booked,knowing,_⟩ := then_ after merged booked knowing fits
      exact ⟨after',merged,booked,knowing,kept_last lasts more_⟩

#print axioms dedup_exact_sound
end bald_layout_bin_merge_dedup
