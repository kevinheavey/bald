import RankFits

/-! GNU ld's order without a script puts writable sections after all others that a link loads. The unwind tables and initialized
thread-local data share a rank. The third part of the key, 8 for thread-local data and less for the tables, separates them. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order bald_layout_merge_types
namespace WritableLast
open SectionKeys RelroOrder
variable {σ : Type} [Foreign σ]
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The ranks on both sides. -/
structure Sides (s : OutputSection) : Prop where
  low : memory s → s.flags &&& 1#u64 = 0#u64 → s.rank.val ≤ 28 ∨ unwind_place false s.name ≠ ok none
  high : memory s → s.flags &&& 1#u64 ≠ 0#u64 → 29 ≤ s.rank.val ∧ (s.rank.val = 29 → s.flags &&& 1024#u64 ≠ 0#u64)

/-- The number of the first key of a writable section: `(29 * 4,false,8)`. -/
def border : Nat := (116 * 2) * 256 + 8

def Early (r : Result (Option (Std.U32 × Std.U8))) : Prop := ∃ o, r = ok o ∧ ∀ r t, o = some (r,t) → r = 29#u32 ∧ t.val ≤ 5

theorem early (n : Slice Std.U8) (lld : Bool) : Early (unwind_place lld n) := by
  have no : Early (ok none) := ⟨_,rfl,fun _ _ h => by cases h⟩
  have yes (t : Std.U8) (h : t.val ≤ 5) : Early (ok (some (UNWIND,t))) :=
    ⟨_,rfl,fun _ _ e => by simp only [Option.some.injEq,Prod.mk.injEq] at e; rw [← e.1,← e.2]; exact ⟨by simp only [global_simps],h⟩⟩
  have test : ∀ {k : Std.Usize} (x : Array Std.U8 k) (f : Bool → Result (Option (Std.U32 × Std.U8))) (_ : ∀ b, Early (f b)),
      Early (do let s ← lift (Array.to_slice x)
                  let b ← unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call lld n s; f b) := by
    intro k x f rest
    unfold unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call
    simp only [lift,bind_ok,core.slice.Slice.starts_with_u8]
    exact rest _
  have match_ : ∀ {k : Std.Usize} (x : Array Std.U8 k) (m : Std.Usize) (f : Std.I32 → Result (Option (Std.U32 × Std.U8)))
      (_ : Slice.len n = m) (_ : k.val = m.val) (_ : ∀ i, Early (f i)),
      Early (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch n s m; f i) := by
    intro k x m f a b rest
    have a' : n.length = m.val := by rw [← a]; simp
    obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec n (Array.to_slice x) m (by omega) (by simp [b]))
    rw [lift,bind_ok,run,bind_ok]
    exact rest i
  have either : ∀ {c : Prop} [Decidable c] {x y : Result (Option (Std.U32 × Std.U8))} (_ : c → Early x) (_ : ¬c → Early y),
      Early (if c then x else y) := by
    intro c _ x y yes no; split
    · exact yes ‹_›
    · exact no ‹_›
  change Early _
  unfold unwind_place
  repeat' first
    | exact no
    | exact yes _ (by decide)
    | refine either (fun _ => ?_) (fun _ => ?_)
    | refine match_ _ _ _ (by assumption) rfl (fun i => ?_)
    | refine test _ _ (fun i => ?_)
    | split

private theorem bit (f : Std.U64) {n : Nat} (m : Std.U64) (is : m.val = 2^n) : f &&& m ≠ 0#u64 ↔ f.val.testBit n = true := by
  rw [ne_eq,UScalar.eq_equiv,UScalar.val_and,is]
  show ¬ f.val &&& 2^n = 0 ↔ _
  rw [Nat.and_two_pow]; cases f.val.testBit n <;> simp

private theorem read_only (f : Std.U64) : f &&& 3#u64 = 2#u64 ↔ f.val.testBit 0 = false ∧ f.val.testBit 1 = true := by
  rw [UScalar.eq_equiv,UScalar.val_and]
  show f.val &&& 3 = 2 ↔ _
  rw [(RankFits.bits f.val).2.2.2.2.1]
  cases f.val.testBit 0 <;> cases f.val.testBit 1 <;> decide

private theorem loads {f : Std.U64} (a : f &&& 2#u64 ≠ 0#u64) (w : f &&& 1#u64 = 0#u64) : f &&& 3#u64 = 2#u64 :=
  (read_only f).mpr ⟨by
    cases h : f.val.testBit 0 with
    | false => rfl
    | true => exact absurd w ((bit f (n := 0) 1#u64 rfl).mpr h),(bit f (n := 1) 2#u64 rfl).mp a⟩

private theorem writes {f : Std.U64} (w : f &&& 1#u64 ≠ 0#u64) : ¬ f &&& 3#u64 = 2#u64 := fun h => by
  have := ((read_only f).mp h).1
  rw [(bit f (n := 0) 1#u64 rfl).mp w] at this; cases this

theorem key_side (total : Total σ) (s : OutputSection) (sides : Sides s) (sound : Sound s) (m : memory s)
    (named : s.flags &&& 1#u64 ≠ 0#u64 → Named s) :
    ∃ k, key_for false s 62#u16 = ok k ∧ (s.flags &&& 1#u64 = 0#u64 → num k < border) ∧ (s.flags &&& 1#u64 ≠ 0#u64 → border ≤ num k) := by
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  have mask' : (2#u64 ||| 1024#u64 : Std.U64) = 1026#u64 := by decide
  have other : ¬ (62#u16 = bald_elf_types.EM_AARCH64) := by simp only [global_simps]; decide
  have cast_ : (core.convert.num.FromU32U16.from s.rank).val = s.rank.val := by simp
  obtain ⟨t,tie⟩ := gnu_tie_total total s (core.convert.num.FromU32U16.from s.rank)
  by_cases w : s.flags &&& 1#u64 = 0#u64
  · -- A read-only section has bytes in the file.
    have stored : ¬ s.sh_type = bald_elf_types.SHT_NOBITS := by
      simp only [global_simps]; exact fun z => sound.writable m z w
    have orph : gnu_nobits_orphan s = ok false := by unfold gnu_nobits_orphan; rw [ite_eq_right stored]
    have flag : (decide (s.sh_type = bald_elf_types.SHT_NOBITS)) = false := by simpa using stored
    have low := sides.low m w
    obtain ⟨o,seek,is⟩ := early s.name false
    have finish (v : Std.U32) (u : Std.U8) (h : v.val ≤ 28 ∨ v.val = 29 ∧ u.val ≤ 5) :
        ∃ x, bald_layout_default_names.small_rank s.name 62#u16 false v = ok x ∧ num (x,false,u) < border := by
      obtain ⟨x,run,c⟩ := small_gnu s.name v (by omega)
      refine ⟨x,run,?_⟩
      have : u.val < 256 := by scalar_tac
      unfold num border
      simp only [Bool.toNat_false]
      omega
    unfold key_for key
    simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte,loads m w,seek,flag,ite_eq_right other]
    cases o with
    | none =>
      obtain ⟨x,run,lt⟩ := finish (core.convert.num.FromU32U16.from s.rank) t (.inl (by rw [cast_]; exact low.resolve_right fun no => no seek))
      exact ⟨_,by simp only [bind_ok,uncurry,run],fun _ => lt,fun no => absurd w no⟩
    | some p =>
      obtain ⟨v,u⟩ := p
      obtain ⟨rfl,five⟩ := is v u rfl
      obtain ⟨x,run,lt⟩ := finish 29#u32 u (.inr ⟨rfl,five⟩)
      exact ⟨_,by simp only [bind_ok,uncurry,run],fun _ => lt,fun no => absurd w no⟩
  · obtain ⟨k,run,is⟩ := key_place total s (named w) w
    refine ⟨k,run,fun h => absurd h w,fun _ => ?_⟩
    obtain ⟨high,tls⟩ := sides.high m w
    by_cases e : s.rank.val = 29
    · by_cases orph : orphan s
      · have : k.1.val = 160 := by rw [is]; unfold place; rw [ite_eq_left orph]
        unfold num border; omega
      -- Initialized thread-local data.
      have place_ : k.1.val = 116 := by rw [is]; unfold place; rw [ite_eq_right orph,e]
      have eight : gnu_tie s (core.convert.num.FromU32U16.from s.rank) = ok 8#u8 := by
        have ne : ¬ core.convert.num.FromU32U16.from s.rank = 27#u32 := fun h => by
          have := congrArg UScalar.val h; rw [cast_,e] at this; exact absurd this (by decide)
        unfold gnu_tie abi_tie_rank
        simp only [alloc_flag,tls_flag,lift,bind_ok,ite_eq_right m]
        simp [ne,tls e]
      have tail : k.2.2 = 8#u8 := by
        have orph' : gnu_nobits_orphan s = ok false := by
          obtain ⟨b,h⟩ : ∃ b, gnu_nobits_orphan s = ok b := by
            obtain ⟨b,named⟩ := ScriptNames.total s.name
            unfold gnu_nobits_orphan
            simp only [alloc_flag,tls_flag,lift,bind_ok,mask',named]
            split <;> (try split) <;> exact ⟨_,rfl⟩
          cases b with
          | false => exact h
          | true => exact absurd h orph
        obtain ⟨x,go,-⟩ := small_gnu s.name (core.convert.num.FromU32U16.from s.rank) (by rw [cast_]; omega)
        unfold key_for key at run
        simp only [alloc_flag,write_flag,lift,bind_ok,mask,eight,orph',Bool.false_eq_true,↓reduceIte,ite_eq_right (writes w),
          ite_eq_right other,uncurry,go,Result.ok.injEq] at run
        rw [← run]
      unfold num border; rw [place_,tail]; simp only [UScalar.ofNatCore_val_eq]; omega
    · have : 120 ≤ k.1.val := by
        rw [is]; unfold place; split <;> omega
      unfold num border; omega

/-- **A loaded section after a writable one is writable too.** -/
theorem written_last (total : Total σ) (secs : Slice OutputSection) (order out : Slice OutputSectionId)
    (ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ Ranked s ∧ Sound s ∧ Usual s)
    (named : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 ≠ 0#u64 → Named s)
    (sides : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → Sides s)
    (run : sort false secs order none 62#u16 = ok out) :
    out.val.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
      memory s → memory t → s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 := by
  obtain ⟨key,out',is,go,eq⟩ := SectionOrder.keyed_some (K := Key)
    (sort.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32BoolU8 false)
    (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) ((secs,62#u16) : Slice OutputSection × Std.U16) order num
    (fun i k => ∀ s, secs.val[i.val]? = some s → memory s → (s.flags &&& 1#u64 = 0#u64 → num k < border) ∧
      (s.flags &&& 1#u64 ≠ 0#u64 → border ≤ num k)) (fun i h => by
      obtain ⟨s,hs,r,o,u⟩ := ready i h
      obtain ⟨j,isJ,seek⟩ := SectionOrder.at_index secs i s hs
      obtain ⟨k,run,m⟩ : ∃ k, key_for false s 62#u16 = ok k ∧ (memory s → (s.flags &&& 1#u64 = 0#u64 → num k < border) ∧
          (s.flags &&& 1#u64 ≠ 0#u64 → border ≤ num k)) := by
        by_cases m : memory s
        · obtain ⟨k,run,p⟩ := key_side total s (sides i h s hs) o m (named i h s hs)
          exact ⟨k,run,fun _ => p⟩
        · obtain ⟨k,run,-⟩ := gnu_key total s r o u
          exact ⟨k,run,fun h => absurd h m⟩
      refine ⟨k,?_,fun s' h' => by rw [hs] at h'; cases h'; exact m⟩
      exact (Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans rfl))) num_cmp
  obtain rfl : out' = out := by simpa using go.symm.trans run
  rw [eq]
  have by_ := List.pairwise_mergeSort (le := fun a b => decide (num (key a) ≤ num (key b)))
    (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) order.val
  have mem : ∀ a ∈ order.val.mergeSort fun a b => decide (num (key a) ≤ num (key b)), a ∈ order.val := fun a h => (List.mergeSort_perm _ _).subset h
  refine by_.imp_of_mem fun {a b} ma mb le s t hs ht ms mt ws no => ?_
  have x := (is a (mem a ma) s hs ms).2 ws
  have y := (is b (mem b mb) t ht mt).1 no
  simp only [decide_eq_true_eq] at le
  omega

#print axioms written_last

/-! # The ranks -/

open NameTests Relr.Dynamic.Merge

/-- The names whose own rank is that of the unwind tables. -/
def frames : List Name := [str ".eh_frame_hdr",str ".eh_frame"]

theorem framed (n : Slice Std.U8) (h : bytes n ∈ frames) : unwind_place false n ≠ ok none := by
  suffices g : Gives (fun o => o ≠ none) (unwind_place false n) by
    obtain ⟨o,run,is⟩ := g; rw [run]; exact fun e => is (by simpa using e)
  have size_ := size n
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at h
  unfold unwind_place
  rcases h with e|e
  · have e : bytes n = [46,101,104,95,102,114,97,109,101,95,104,100,114] := by rw [e]; decide
    rw [e] at size_
    simp only [lift,bind_ok]
    repeat' first
      | exact ⟨_,rfl,by simp⟩
      | refine Gives.word _ _ _ (by assumption) rfl (fun _ => ?_) (fun _ _ no => absurd e no)
      | (split <;> first | (exfalso; simp only [List.length_cons,List.length_nil] at size_; scalar_tac) | skip)
  · have e : bytes n = [46,101,104,95,102,114,97,109,101] := by rw [e]; decide
    rw [e] at size_
    simp only [lift,bind_ok]
    repeat' first
      | exact ⟨_,rfl,by simp⟩
      | refine Gives.word _ _ _ (by assumption) rfl (fun _ => ?_) (fun _ _ no => absurd e no)
      | (split <;> first | (exfalso; simp only [List.length_cons,List.length_nil] at size_; scalar_tac) | skip)

private theorem among_rows {n : Name} {d : Nat} {rs : List (Name × Bool × Nat)} {P : Nat → Prop} (base : P d)
    (all : ∀ r ∈ rs, P r.2.2 ∨ r.2.1 = false ∧ r.1 ∈ frames) : P (Rust.ranked n d rs) ∨ n ∈ frames := by
  unfold Rust.ranked
  cases f : rs.find? fun (s,starts,_) => if starts then s.isPrefixOf n else n == s with
  | none => exact .inl base
  | some r =>
    rcases all r (List.mem_of_find?_eq_some f) with p|⟨whole,m⟩
    · exact .inl p
    · have hit := List.find?_some f
      obtain ⟨w,b,v⟩ := r
      simp only at whole m hit; subst whole
      simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq] at hit
      exact .inr (hit ▸ m)

/-- The ranks of ordinary sections are on these sides. -/
theorem sides {now : Bool} {s : LoadStage.Step.Section} (o : RankFits.Ordinary now s) : Sides (OrderStage.sorted s) := by
  obtain ⟨b0,b1,b2,b10,b3,-,big⟩ := RankFits.bits s.flags.val
  have rank_ : s.rank.val = RankFits.ranking now s := o.ranked
  constructor
  · intro m w
    have a : s.flags.val.testBit 1 = true := (bit s.flags (n := 1) 2#u64 rfl).mp m
    have w : s.flags.val.testBit 0 = false := by
      cases h : s.flags.val.testBit 0 with
      | false => rfl
      | true => exact absurd w ((bit s.flags (n := 0) 1#u64 rfl).mpr h)
    have ro : Rust.ro (bytes s.name) ≤ 28 ∨ bytes s.name ∈ frames := among_rows (P := (· ≤ 28)) (by decide) (by decide)
    have rx : Rust.rx (bytes s.name) ≤ 28 ∨ bytes s.name ∈ frames := among_rows (P := (· ≤ 28)) (by decide) (by decide)
    by_cases f : bytes s.name ∈ frames
    · exact .inr (framed s.name f)
    refine .inl (show s.rank.val ≤ 28 from ?_)
    have ro := ro.resolve_right f
    have rx := rx.resolve_right f
    have low : Rust.rank (bytes s.name) s.flags.val s.sh_type.val ≤ 28 := by
      unfold Rust.rank
      rw [b0,b1,b2,big,a,w]
      cases s.flags.val.testBit 2 <;> cases s.flags.val.testBit 10 <;> cases s.flags.val.testBit 28 <;> simp <;> omega
    rw [rank_]; unfold RankFits.ranking RankLink.linked
    rw [b3,w,a,ite_eq_right (by simp),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact low
  · intro m w
    have a : s.flags.val.testBit 1 = true := (bit s.flags (n := 1) 2#u64 rfl).mp m
    have w : s.flags.val.testBit 0 = true := (bit s.flags (n := 0) 1#u64 rfl).mp w
    have zero : 30 ≤ Rust.zero (bytes s.name) ∨ bytes s.name ∈ frames := among_rows (P := (30 ≤ ·)) (by decide) (by decide)
    have rw_ : 30 ≤ Rust.rw (bytes s.name) ∨ bytes s.name ∈ frames := among_rows (P := (30 ≤ ·)) (by decide) (by decide)
    have zero : 30 ≤ Rust.zero (bytes s.name) := zero.elim id fun m => by
      simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with e|e <;> rw [e] <;> decide
    have rw_ : 30 ≤ Rust.rw (bytes s.name) := rw_.elim id fun m => by
      simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with e|e <;> rw [e] <;> decide
    have both : 29 ≤ s.rank.val ∧ (s.rank.val = 29 → s.flags.val.testBit 10 = true) := by
      rw [rank_]; unfold RankFits.ranking
      rw [RankFits.rank_is _ _ _ _ w]
      unfold RankFits.rank RankFits.kind
      simp only [a]
      generalize RelroNames.plts.contains (bytes s.name) = p
      generalize RelroNames.tables.contains (bytes s.name) = q
      generalize RankLink.slots.contains (bytes s.name) = k
      generalize (bytes s.name == str ".bss") = b
      generalize Rust.zero (bytes s.name) = x at *
      generalize Rust.rw (bytes s.name) = y at *
      cases s.flags.val.testBit 2 <;> cases s.flags.val.testBit 10 <;> cases s.flags.val.testBit 28 <;> cases (s.sh_type.val == 8) <;>
        cases now <;> cases k <;> cases p <;> cases q <;> cases b <;> simp <;> (repeat' split) <;> omega
    exact ⟨both.1,fun e => (bit s.flags (n := 10) 1024#u64 rfl).mpr (both.2 e)⟩

#print axioms sides
end WritableLast
