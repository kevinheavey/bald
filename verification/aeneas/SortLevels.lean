import WritableLast
import Phases

/-! GNU ld's order without a script sorts loaded sections into six levels. Inside a level all need the same permissions, and nothing with
bytes in the file follows zero-filled memory. So a LOAD can end only between levels. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order bald_layout_merge_types
namespace SortLevels
open SectionKeys RelroOrder WritableLast
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false

/-- Read-only data before the code, code, other read-only data, then what RELRO can protect, `.bss` and what precedes it, and large data. -/
noncomputable def level (s : OutputSection) : Nat :=
  if s.flags &&& 1#u64 ≠ 0#u64 then if place s ≤ 136 then 3 else if place s ≤ 160 then 4 else 5
  else if s.flags &&& 4#u64 ≠ 0#u64 then 1 else if s.rank.val ≤ 19 then 0 else 2

/-- Zero-filled memory that is not thread-local. -/
def Tail (s : OutputSection) : Prop := s.sh_type = 8#u32 ∧ s.flags &&& 1024#u64 = 0#u64

/-- Where the ranks of loaded sections lie. -/
structure Ranges (s : OutputSection) : Prop where
  read : memory s → s.flags &&& 1#u64 = 0#u64 → s.flags &&& 4#u64 = 0#u64 → s.rank.val ≤ 15 ∨ 27 ≤ s.rank.val ∧ s.rank.val ≤ 29
  code : memory s → s.flags &&& 1#u64 = 0#u64 → s.flags &&& 4#u64 ≠ 0#u64 → 20 ≤ s.rank.val ∧ s.rank.val ≤ 26
  stored : memory s → s.flags &&& 1#u64 ≠ 0#u64 → ¬Tail s → s.rank.val ≤ 37 ∨ s.rank.val = 40 ∨ s.rank.val = 41
  zero : memory s → s.flags &&& 1#u64 ≠ 0#u64 → Tail s → s.rank.val = 34 ∨ s.rank.val = 40 ∨ s.rank.val = 42

/-- What is named like an unwind table is ordinary read-only data, and the parts of `.plt` are code. -/
structure Fair (s : OutputSection) : Prop where
  tables : memory s → s.flags &&& 1#u64 = 0#u64 → unwind_place false s.name ≠ ok none → s.flags &&& 4#u64 = 0#u64 ∧ 27 ≤ s.rank.val
  parts : bald_layout_default_names.plt_parts s.name ≠ ok none → memory s ∧ s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 ≠ 0#u64 ∧ s.sh_type ≠ 8#u32

/-- The keys of a level lie between these. -/
def floor : Nat → Nat
  | 0 => 0
  | 1 => 80 * 512
  | 2 => 108 * 512
  | 3 => border
  | 4 => 137 * 512
  | _ => 161 * 512
def ceiling : Nat → Nat
  | 0 => 80 * 512
  | 1 => 108 * 512
  | 2 => border
  | 3 => 137 * 512
  | 4 => 161 * 512
  | _ => 200 * 512
/-- Where the zero-filled memory of a writable level starts. -/
def shore : Nat → Nat
  | 3 => 273 * 256
  | 4 => 321 * 256
  | _ => 337 * 256

/-- What the number of a key says about the section. -/
structure Tells (s : OutputSection) (n : Nat) : Prop where
  low : floor (level s) ≤ n
  high : n < ceiling (level s)
  dry : s.flags &&& 1#u64 ≠ 0#u64 → (Tail s ↔ shore (level s) ≤ n)

theorem level_lt (s : OutputSection) : level s < 6 := by unfold level; repeat' split <;> try omega

theorem level_writes (u : OutputSection) : u.flags &&& 1#u64 ≠ 0#u64 ↔ 3 ≤ level u := by
  unfold level
  by_cases w : u.flags &&& 1#u64 = 0#u64
  · rw [ite_eq_right (not_not.mpr w)]
    refine ⟨fun no => absurd w no,fun h => ?_⟩
    split at h
    · omega
    split at h <;> omega
  · rw [ite_eq_left w]
    refine ⟨fun _ => ?_,fun _ => w⟩
    split
    · omega
    split <;> omega

theorem level_code {u : OutputSection} (w : u.flags &&& 1#u64 = 0#u64) : u.flags &&& 4#u64 ≠ 0#u64 ↔ level u = 1 := by
  unfold level
  rw [ite_eq_right (not_not.mpr w)]
  by_cases x : u.flags &&& 4#u64 = 0#u64
  · rw [ite_eq_right (not_not.mpr x)]
    refine ⟨fun no => absurd x no,fun h => ?_⟩
    split at h <;> omega
  · rw [ite_eq_left x]; exact ⟨fun _ => rfl,fun _ => x⟩

/-- The first two parts of the key of a writable section. -/
theorem key_pair (total : Total σ) (s : OutputSection) (n : Named s) (writes : s.flags &&& 1#u64 ≠ 0#u64) :
    ∃ k, key_for false s 62#u16 = ok k ∧ k.1.val = place s ∧ k.2.1 = decide (s.sh_type = 8#u32) := by
  obtain ⟨k,run,is⟩ := key_place total s n writes
  refine ⟨k,run,is,?_⟩
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  have mask' : (2#u64 ||| 1024#u64 : Std.U64) = 1026#u64 := by decide
  have other : ¬ (62#u16 = bald_elf_types.EM_AARCH64) := by simp only [global_simps]; decide
  have no : ¬ s.flags &&& 3#u64 = 2#u64 := fun h => by
    have a := congrArg UScalar.val h
    rw [UScalar.val_and] at a
    have a : s.flags.val &&& 3 = 2 := a
    refine writes (UScalar.eq_of_val_eq ?_)
    rw [UScalar.val_and]
    show s.flags.val &&& 1 = 0
    rw [(RankFits.bits s.flags.val).2.2.2.2.1] at a
    rw [(RankFits.bits s.flags.val).1]
    revert a; cases s.flags.val.testBit 0 <;> cases s.flags.val.testBit 1 <;> decide
  obtain ⟨t,tie⟩ := gnu_tie_total total s (core.convert.num.FromU32U16.from s.rank)
  obtain ⟨b,named⟩ := ScriptNames.total s.name
  obtain ⟨o,orph⟩ : ∃ o, gnu_nobits_orphan s = ok o := by
    unfold gnu_nobits_orphan
    simp only [alloc_flag,tls_flag,lift,bind_ok,mask',named]
    split <;> (try split) <;> exact ⟨_,rfl⟩
  have cast_ : (core.convert.num.FromU32U16.from s.rank).val = s.rank.val := by simp
  obtain ⟨x,go,-⟩ := small (n := s.name) (r := core.convert.num.FromU32U16.from s.rank) (by rw [cast_]; exact n.rank) n.parts
    (fun h => n.foreign (by rw [← cast_]; exact h))
  obtain ⟨y,go',-⟩ := small (n := s.name) (r := 40#u32) (by decide) n.parts (fun h => absurd h (by decide))
  unfold key_for key at run
  simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte,ite_eq_right no,ite_eq_right other] at run
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,go,go',Result.ok.injEq] at run <;> rw [← run] <;> simp [global_simps]

/-- A writable section is an orphan only if it is zero-filled. -/
theorem orphan_tail {s : OutputSection} (h : orphan s) : Tail s := by
  have mask' : (2#u64 ||| 1024#u64 : Std.U64) = 1026#u64 := by decide
  unfold orphan gnu_nobits_orphan at h
  by_cases z : s.sh_type = bald_elf_types.SHT_NOBITS
  · rw [ite_eq_left z] at h
    simp only [alloc_flag,tls_flag,lift,bind_ok,mask'] at h
    by_cases f : s.flags &&& 1026#u64 = 2#u64
    · refine ⟨by rw [z]; simp only [global_simps],?_⟩
      have a := congrArg UScalar.val f
      rw [UScalar.val_and] at a
      have a : s.flags.val &&& 1026 = 2 := a
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      show s.flags.val &&& 1024 = 0
      have b := congrArg (·.testBit 10) a
      simp only [Nat.testBit_and,show Nat.testBit 1026 10 = true by decide,show Nat.testBit 2 10 = false by decide,Bool.and_true] at b
      rw [(RankFits.bits s.flags.val).2.2.2.1,b]; rfl
    · rw [ite_eq_right f] at h; simp at h
  · rw [ite_eq_right z] at h; simp at h

theorem key_tells (total : Total σ) (s : OutputSection) (sides : Sides s) (banded : Ranked s) (r : Ranges s) (fair : Fair s) (sound : Sound s) (m : memory s)
    (named : s.flags &&& 1#u64 ≠ 0#u64 → Named s) : ∃ k, key_for false s 62#u16 = ok k ∧ Tells s (num k) := by
  by_cases w : s.flags &&& 1#u64 = 0#u64
  · obtain ⟨k,run,below,-⟩ := key_side total s sides sound m named
    have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
    have other : ¬ (62#u16 = bald_elf_types.EM_AARCH64) := by simp only [global_simps]; decide
    have stored : ¬ s.sh_type = bald_elf_types.SHT_NOBITS := by
      simp only [global_simps]; exact fun z => sound.writable m z w
    have orph : gnu_nobits_orphan s = ok false := by unfold gnu_nobits_orphan; rw [ite_eq_right stored]
    have cast_ : (core.convert.num.FromU32U16.from s.rank).val = s.rank.val := by simp
    obtain ⟨t,tie⟩ := gnu_tie_total total s (core.convert.num.FromU32U16.from s.rank)
    have reads : s.flags &&& 3#u64 = 2#u64 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      show s.flags.val &&& 3 = 2
      have a : s.flags.val.testBit 0 = false := by
        have := congrArg UScalar.val w
        rw [UScalar.val_and] at this
        have this : s.flags.val &&& 1 = 0 := this
        rw [(RankFits.bits s.flags.val).1] at this
        cases h : s.flags.val.testBit 0 with
        | false => rfl
        | true => rw [h] at this; exact absurd this (by decide)
      have b : s.flags.val.testBit 1 = true := by
        by_contra no
        refine m (UScalar.eq_of_val_eq ?_)
        rw [UScalar.val_and]
        show s.flags.val &&& 2 = 0
        rw [(RankFits.bits s.flags.val).2.1]; simp [no]
      rw [(RankFits.bits s.flags.val).2.2.2.2.1,a,b]; decide
    -- The first part of the key is four times a rank.
    have first (x : s.flags &&& 4#u64 = 0#u64) : ∃ v, k.1.val = v * 4 ∧ (v = s.rank.val ∨ v = 29 ∧ unwind_place false s.name ≠ ok none) := by
      have parts : bald_layout_default_names.plt_parts s.name = ok none := by_contra fun h => (fair.parts h).2.2.1 x
      obtain ⟨o,seek,is⟩ := WritableLast.early s.name false
      have low : s.rank.val ≤ 29 := by
        by_cases x : s.flags &&& 4#u64 = 0#u64
        · have := r.read m w x; omega
        · have := r.code m w x; omega
      cases o with
      | none =>
        obtain ⟨x,go,e⟩ := small (n := s.name) (r := core.convert.num.FromU32U16.from s.rank) (by rw [cast_]; omega) parts
          (fun h => by rw [cast_] at h; omega)
        unfold key_for key at run
        simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte,reads,seek,ite_eq_right other,uncurry,go,
          Result.ok.injEq] at run
        exact ⟨_,by rw [← run]; exact e.trans (by rw [cast_]),.inl rfl⟩
      | some p =>
        obtain ⟨v,u⟩ := p
        obtain ⟨rfl,-⟩ := is v u rfl
        obtain ⟨x,go,e⟩ := small (n := s.name) (r := 29#u32) (by decide) parts (fun h => absurd h (by decide))
        unfold key_for key at run
        simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte,reads,seek,ite_eq_right other,uncurry,go,
          Result.ok.injEq] at run
        exact ⟨29,by rw [← run]; exact e,.inr ⟨rfl,by rw [seek]; simp⟩⟩
    -- `.plt.got` and `.plt.sec` lie beside `.plt`.
    have first_code (x : s.flags &&& 4#u64 ≠ 0#u64) : 80 ≤ k.1.val ∧ k.1.val ≤ 107 := by
      have range := r.code m w x
      obtain ⟨o,seek,is⟩ := WritableLast.early s.name false
      cases o with
      | some p => exact absurd (fair.tables m w (by rw [seek]; simp)).1 x
      | none =>
        obtain ⟨y,go,which⟩ := small_gnu s.name (core.convert.num.FromU32U16.from s.rank) (by rw [cast_]; omega)
        rw [cast_] at which
        unfold key_for key at run
        simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte,reads,seek,ite_eq_right other,uncurry,go,
          Result.ok.injEq] at run
        rw [← run]
        show 80 ≤ y.val ∧ y.val ≤ 107
        omega
    have below := below w
    have t : k.2.2.val < 256 := by scalar_tac
    have b : k.2.1.toNat ≤ 1 := by cases k.2.1 <;> decide
    have lv : level s = if s.flags &&& 4#u64 ≠ 0#u64 then 1 else if s.rank.val ≤ 19 then 0 else 2 := by
      unfold level; rw [ite_eq_right (not_not.mpr w)]
    by_cases x : s.flags &&& 4#u64 = 0#u64
    · obtain ⟨v,is,which⟩ := first x
      have nk : num k = (v * 4 * 2 + k.2.1.toNat) * 256 + k.2.2.val := by unfold num; rw [is]
      have r' := r.read m w x
      rw [ite_eq_right (not_not.mpr x)] at lv
      have v_ : (s.rank.val ≤ 19 → v ≤ 15) ∧ (¬ s.rank.val ≤ 19 → 27 ≤ v) := by
        rcases which with h|⟨h,h'⟩
        · omega
        · have := (fair.tables m w h').2; omega
      by_cases early_ : s.rank.val ≤ 19
      · rw [ite_eq_left early_] at lv
        have := v_.1 early_
        exact ⟨k,run,by rw [lv]; exact Nat.zero_le _,by rw [lv,nk]; simp only [ceiling]; omega,fun no => absurd w no⟩
      · rw [ite_eq_right early_] at lv
        have := v_.2 early_
        exact ⟨k,run,by rw [lv,nk]; simp only [floor]; omega,by rw [lv]; exact below,fun no => absurd w no⟩
    · have r' := first_code x
      have nk : num k = (k.1.val * 2 + k.2.1.toNat) * 256 + k.2.2.val := rfl
      rw [ite_eq_left x] at lv
      exact ⟨k,run,by rw [lv,nk]; simp only [floor]; omega,by rw [lv,nk]; simp only [ceiling]; omega,fun no => absurd w no⟩
  · obtain ⟨k,run,is,flag⟩ := key_pair total s (named w) w
    have t : k.2.2.val < 256 := by scalar_tac
    have high := sides.high m w
    have own : s.rank.val ≤ 42 := by
      by_cases z : Tail s
      · have := r.zero m w z; omega
      · have := r.stored m w z; omega
    -- What the place says.
    have spot : (Tail s → (place s = 136 ∨ place s = 160 ∨ place s = 168) ∧ k.2.1.toNat = 1) ∧
        (¬Tail s → (place s ≤ 148 ∨ place s = 160 ∨ place s = 164) ∧ 116 ≤ place s ∧ (k.2.1.toNat = 1 → place s = 120)) := by
      refine ⟨fun z => ⟨?_,by rw [flag,z.1]; decide⟩,fun z => ?_⟩
      · unfold place; split
        · omega
        · have := r.zero m w z; omega
      · unfold place; rw [ite_eq_right fun o => z (orphan_tail o)]
        have := r.stored m w z
        refine ⟨by omega,by omega,fun e => ?_⟩
        have kind : s.sh_type = 8#u32 := by
          rw [flag] at e; by_contra no; simp [no] at e
        have := banded.threads ⟨m,kind,fun h => z ⟨kind,h⟩⟩
        rw [this]; rfl
    have b : k.2.1.toNat ≤ 1 := by cases k.2.1 <;> decide
    have bottom : border ≤ num k := by
      obtain ⟨k',run',-,h⟩ := key_side total s sides sound m named
      obtain rfl : k = k' := by simpa using run.symm.trans run'
      exact h w
    refine ⟨k,run,?_⟩
    have lv : level s = if place s ≤ 136 then 3 else if place s ≤ 160 then 4 else 5 := by unfold level; rw [ite_eq_left w]
    by_cases z : Tail s
    · obtain ⟨p,q⟩ := spot.1 z
      constructor <;> rw [lv] <;> unfold num <;> rw [is,q]
      · rcases p with p|p|p <;> rw [p] <;> simp [floor,border] <;> omega
      · rcases p with p|p|p <;> rw [p] <;> simp [ceiling] <;> omega
      · intro _; refine ⟨fun _ => ?_,fun _ => z⟩
        rcases p with p|p|p <;> rw [p] <;> simp [shore]
    · obtain ⟨p,q⟩ := spot.2 z
      unfold num at bottom
      rw [is] at bottom
      constructor <;> rw [lv] <;> unfold num <;> rw [is]
      · split
        · exact bottom
        split <;> simp only [floor] <;> omega
      · split
        · simp only [ceiling]; omega
        split <;> simp only [ceiling] <;> omega
      · intro _; refine ⟨fun h => absurd h z,fun h => absurd h ?_⟩
        split
        · simp only [shore]; omega
        split <;> simp only [shore] <;> omega

/-- **Sections of a level need the same permissions, and data in the file precedes zero-filled memory.** -/
theorem by_level (total : Total σ) (secs : Slice OutputSection) (order out : Slice OutputSectionId)
    (ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ Ranked s ∧ Sound s ∧ Usual s)
    (named : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 ≠ 0#u64 → Named s)
    (sides : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → Sides s ∧ Ranges s ∧ Fair s)
    (run : sort false secs order none 62#u16 = ok out) :
    out.val.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
      memory s → memory t → level s ≤ level t ∧ (level s = level t → Tail s → Tail t) := by
  obtain ⟨key,out',is,go,eq⟩ := SectionOrder.keyed_some (K := Key)
    (sort.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32BoolU8 false)
    (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) ((secs,62#u16) : Slice OutputSection × Std.U16) order num
    (fun i k => ∀ s, secs.val[i.val]? = some s → memory s → Tells s (num k)) (fun i h => by
      obtain ⟨s,hs,r,o,u⟩ := ready i h
      obtain ⟨j,isJ,seek⟩ := SectionOrder.at_index secs i s hs
      obtain ⟨k,run,m⟩ : ∃ k, key_for false s 62#u16 = ok k ∧ (memory s → Tells s (num k)) := by
        by_cases m : memory s
        · obtain ⟨a,b,c⟩ := sides i h s hs
          obtain ⟨k,run,p⟩ := key_tells total s a r b c o m (named i h s hs)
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
  refine by_.imp_of_mem fun {a b} ma mb le s t hs ht ms mt => ?_
  have x := is a (mem a ma) s hs ms
  have y := is b (mem b mb) t ht mt
  simp only [decide_eq_true_eq] at le
  have steps : ∀ i, i < 6 → ∀ j, j < i → ceiling j ≤ floor i := by decide
  refine ⟨?_,fun e z => ?_⟩
  · by_contra no
    have := steps _ (level_lt s) _ (Nat.lt_of_not_le no)
    have := x.low; have := y.high; omega
  · obtain ⟨u,hu,-,o,-⟩ := ready a (mem a ma)
    rw [hs] at hu; cases hu
    have w := o.writable ms z.1
    have v := (level_writes t).mpr (by rw [← e]; exact (level_writes s).mp w)
    refine (y.dry v).mpr ?_
    have := (x.dry w).mp z
    rw [← e]; omega

#print axioms by_level

/-! # Phases -/

/-- The section with this number is loaded. -/
def Live (secs : Slice OutputSection) (i : OutputSectionId) : Prop := ∃ s, secs.val[i.val]? = some s ∧ memory s

/-- One LOAD can hold both sections, in this order. -/
def Fits (secs : Slice OutputSection) (i j : OutputSectionId) : Prop := ∀ s t, secs.val[i.val]? = some s → secs.val[j.val]? = some t →
  (s.flags &&& 1#u64 ≠ 0#u64 ↔ t.flags &&& 1#u64 ≠ 0#u64) ∧ (s.flags &&& 4#u64 ≠ 0#u64 ↔ t.flags &&& 4#u64 ≠ 0#u64) ∧ (Tail s → Tail t)

/-- Sections of a level need the same permissions. -/
theorem level_same {s t : OutputSection} (o : Sound s) (o' : Sound t) (m : memory s) (m' : memory t) (e : level s = level t) :
    (s.flags &&& 1#u64 ≠ 0#u64 ↔ t.flags &&& 1#u64 ≠ 0#u64) ∧ (s.flags &&& 4#u64 ≠ 0#u64 ↔ t.flags &&& 4#u64 ≠ 0#u64) := by
  have w : s.flags &&& 1#u64 ≠ 0#u64 ↔ t.flags &&& 1#u64 ≠ 0#u64 := by rw [level_writes,level_writes,e]
  refine ⟨w,?_⟩
  by_cases h : s.flags &&& 1#u64 ≠ 0#u64
  · exact ⟨fun x => absurd (o.split m h) x,fun x => absurd (o'.split m' (w.mp h)) x⟩
  · rw [level_code (not_not.mp h),level_code (not_not.mp fun no => h (w.mpr no)),e]

theorem phased {secs : Slice OutputSection} {l : List OutputSectionId}
    (sound : ∀ i ∈ l, ∀ s, secs.val[i.val]? = some s → Sound s)
    (pairs : l.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
      memory s → memory t → level s ≤ level t ∧ (level s = level t → Tail s → Tail t)) : Phases.Phased (Live secs) (Fits secs) 6 l := by
  have at_ {i : OutputSectionId} {s : OutputSection} (f : secs.val[i.val]? = some s) : ((secs.val[i.val]?).map level).getD 0 = level s := by simp [f]
  refine Phases.of_pairwise (fun i => ((secs.val[i.val]?).map level).getD 0) (fun i _ ⟨s,f,_⟩ => by simp only [at_ f]; exact level_lt s)
    (pairs.imp_of_mem fun {i j} mi mj h ⟨s,f,m⟩ ⟨t,g,m'⟩ => ?_)
  simp only [at_ f,at_ g]
  obtain ⟨le,tail_⟩ := h s t f g m m'
  refine ⟨le,fun e s' t' f' g' => ?_⟩
  obtain rfl := Option.some.inj (f.symm.trans f')
  obtain rfl := Option.some.inj (g.symm.trans g')
  obtain ⟨a,b⟩ := level_same (sound i mi s f) (sound j mj t g) m m' e
  exact ⟨a,b,tail_ e⟩

/-! # The ranks -/

open NameTests Relr.Dynamic.Merge

private theorem among {n : Name} {d : Nat} {rs : List (Name × Bool × Nat)} {P : Nat → Prop} (base : P d)
    (all : ∀ r ∈ rs, P r.2.2) : P (Rust.ranked n d rs) := by
  unfold Rust.ranked
  cases f : rs.find? fun (s,starts,_) => if starts then s.isPrefixOf n else n == s with
  | none => exact base
  | some r => exact all r (List.mem_of_find?_eq_some f)

/-- The ranks of ordinary sections lie there. -/
theorem ranges {now : Bool} {s : LoadStage.Step.Section} (o : RankFits.Ordinary now s) :
    Ranges (OrderStage.sorted s) := by
  obtain ⟨b0,b1,b2,b10,b3,-,big⟩ := RankFits.bits s.flags.val
  have rank_ : s.rank.val = RankFits.ranking now s := o.ranked
  have mask {n : Nat} (m : Std.U64) (is : m.val = 2^n) : s.flags &&& m ≠ 0#u64 ↔ s.flags.val.testBit n = true := by
    rw [ne_eq,UScalar.eq_equiv,UScalar.val_and,is]
    show ¬ s.flags.val &&& 2^n = 0 ↔ _
    rw [Nat.and_two_pow]; cases s.flags.val.testBit n <;> simp
  have clear {n : Nat} (m : Std.U64) (is : m.val = 2^n) : s.flags &&& m = 0#u64 ↔ s.flags.val.testBit n = false := by
    rw [← not_iff_not,← ne_eq,mask m is]; simp
  have ro : Rust.ro (bytes s.name) ≤ 15 ∨ 27 ≤ Rust.ro (bytes s.name) ∧ Rust.ro (bytes s.name) ≤ 29 :=
    among (P := fun r => r ≤ 15 ∨ 27 ≤ r ∧ r ≤ 29) (by decide) (by decide)
  have rx : 20 ≤ Rust.rx (bytes s.name) ∧ Rust.rx (bytes s.name) ≤ 26 := among (P := fun r => 20 ≤ r ∧ r ≤ 26) (by decide) (by decide)
  have rw_ : Rust.rw (bytes s.name) ≤ 37 ∨ Rust.rw (bytes s.name) = 41 := among (P := fun r => r ≤ 37 ∨ r = 41) (by decide) (by decide)
  have zero : Rust.zero (bytes s.name) = 34 ∨ Rust.zero (bytes s.name) = 40 ∨ Rust.zero (bytes s.name) = 42 :=
    among (P := fun r => r = 34 ∨ r = 40 ∨ r = 42) (by decide) (by decide)
  have table : RelroNames.tables.contains (bytes s.name) = true → Rust.zero (bytes s.name) = 40 := fun h => by
    have h := List.contains_iff_mem.mp h
    simp only [RelroNames.tables,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e|e <;> rw [e] <;> decide
  have mem : memory (OrderStage.sorted s) ↔ s.flags.val.testBit 1 = true := mask (n := 1) 2#u64 rfl
  have wro : (OrderStage.sorted s).flags &&& 1#u64 ≠ 0#u64 ↔ s.flags.val.testBit 0 = true := mask (n := 0) 1#u64 rfl
  have rdo : (OrderStage.sorted s).flags &&& 1#u64 = 0#u64 ↔ s.flags.val.testBit 0 = false := clear (n := 0) 1#u64 rfl
  have exe : (OrderStage.sorted s).flags &&& 4#u64 ≠ 0#u64 ↔ s.flags.val.testBit 2 = true := mask (n := 2) 4#u64 rfl
  have dat : (OrderStage.sorted s).flags &&& 4#u64 = 0#u64 ↔ s.flags.val.testBit 2 = false := clear (n := 2) 4#u64 rfl
  have tail_ : Tail (OrderStage.sorted s) ↔ (s.sh_type.val == 8) = true ∧ s.flags.val.testBit 10 = false := by
    unfold Tail
    rw [show (OrderStage.sorted s).flags &&& 1024#u64 = 0#u64 ↔ s.flags.val.testBit 10 = false from clear (n := 10) 1024#u64 rfl]
    refine and_congr_left fun _ => ?_
    rw [UScalar.eq_equiv]; show s.sh_type.val = 8 ↔ _; simp
  have own : (OrderStage.sorted s).rank.val = RankLink.linked now (bytes s.name) s.flags.val (Rust.rank (bytes s.name) s.flags.val s.sh_type.val) := rank_
  -- A read-only section.
  have low (a : s.flags.val.testBit 1 = true) (w : s.flags.val.testBit 0 = false) : (OrderStage.sorted s).rank.val =
      if s.flags.val.testBit 2 = true then Rust.rx (bytes s.name)
      else if s.flags.val.testBit 28 = true ∧ s.flags.val.testBit 10 = false then 15 else Rust.ro (bytes s.name) := by
    have is : Rust.rank (bytes s.name) s.flags.val s.sh_type.val = if s.flags.val.testBit 2 = true then Rust.rx (bytes s.name)
        else if s.flags.val.testBit 28 = true ∧ s.flags.val.testBit 10 = false then 15 else Rust.ro (bytes s.name) := by
      unfold Rust.rank
      rw [b0,b1,b2,big,a,w]
      cases s.flags.val.testBit 2 <;> cases s.flags.val.testBit 10 <;> cases s.flags.val.testBit 28 <;> simp
    rw [own,is]; unfold RankLink.linked
    rw [b3,w,ite_eq_right (by cases s.flags.val.testBit 1 <;> simp)]
    rw [ite_eq_right fun h => ?_]
    · refine ite_eq_right fun h => ?_
      have h := h.1
      split at h
      · omega
      split at h <;> omega
    · have h := h.1
      split at h
      · omega
      split at h <;> omega
  constructor
  · intro m w x
    rw [low (mem.mp m) (rdo.mp w),ite_eq_right (by rw [dat.mp x]; simp)]
    split
    · exact .inl (by decide)
    · exact ro
  · intro m w x
    rw [low (mem.mp m) (rdo.mp w),ite_eq_left (exe.mp x)]; exact rx
  all_goals
    intro m w z
    have m := mem.mp m
    have w := wro.mp w
    rw [tail_] at z
    rw [own,RankFits.rank_is _ _ _ _ w]
    unfold RankFits.rank RankFits.kind
    simp only [m]
    generalize RelroNames.plts.contains (bytes s.name) = p
    generalize RelroNames.tables.contains (bytes s.name) = q at *
    generalize RankLink.slots.contains (bytes s.name) = k
    generalize (bytes s.name == str ".bss") = b
    generalize Rust.zero (bytes s.name) = x at *
    generalize Rust.rw (bytes s.name) = y at *
    revert z table
    cases s.flags.val.testBit 2 <;> cases s.flags.val.testBit 10 <;> cases s.flags.val.testBit 28 <;> cases (s.sh_type.val == 8) <;>
      cases now <;> cases k <;> cases p <;> cases q <;> cases b <;> simp <;> (repeat' split) <;> omega

#print axioms ranges

end SortLevels
