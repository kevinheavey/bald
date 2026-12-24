import RankBands
import DynMergeRust

/-! `section_rank` is the rank of the dynamic merge proofs, for every name, all flags and every type. -/
open Aeneas Aeneas.Std Result
open bald_layout_script_order
open Relr.Dynamic.Merge
namespace RankNames
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def bytes (s : Slice Std.U8) : List Nat := s.val.map UScalar.val

/-- The function returns this number. -/
def Gives (r : Result Std.U32) (n : Nat) : Prop := ∃ v, r = ok v ∧ v.val = n

private theorem compared {n : Nat} (key : Slice Std.U8) {k : Std.Usize} (x : Array Std.U8 k) (m : Std.Usize) (f : Std.I32 → Result Std.U32)
    (a : Slice.len key = m) (b : k.val = m.val) (yes : bytes key = x.val.map UScalar.val → Gives (f 0#i32) n)
    (no : ∀ i, i ≠ 0#i32 → bytes key ≠ x.val.map UScalar.val → Gives (f i) n) :
    Gives (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch key s m; f i) n := by
  have a' : key.length = m.val := by rw [← a]; simp
  have x' : (Array.to_slice x).length = m.val := by simp [b]
  obtain ⟨i,run,is⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key (Array.to_slice x) m (by omega) (by omega))
  rw [lift,bind_ok,run,bind_ok]
  have whole : key.val.take m.val = (Array.to_slice x).val.take m.val ↔ bytes key = x.val.map UScalar.val := by
    rw [List.take_of_length_le (Nat.le_of_eq a'),List.take_of_length_le (Nat.le_of_eq x')]
    have inj : Function.Injective (List.map (UScalar.val : Std.U8 → Nat)) := List.map_injective_iff.mpr fun _ _ => UScalar.eq_of_val_eq
    constructor
    · intro h; unfold bytes; rw [h]; simp [Array.to_slice]
    · intro h; apply inj; simpa [bytes,Array.to_slice] using h
  rw [whole] at is
  by_cases h : i = 0#i32
  · subst h; exact yes (is.mp rfl)
  · exact no i h fun e => h (is.mpr e)

private theorem sized {n : Slice Std.U8} {k : Std.Usize} (h : Slice.len n = k) : (bytes n).length = k.val := by
  rw [← h]; simp [bytes]

private theorem unsized {n : Slice Std.U8} {k : Std.Usize} (h : ¬ Slice.len n = k) : (bytes n).length ≠ k.val := fun e =>
  h (UScalar.eq_of_val_eq (by rw [← e]; simp [bytes]))

/-- No row matches. -/
private theorem missed (n : List Nat) (d : Nat) (rows : List (Name × Bool × Nat))
    (h : ∀ r ∈ rows, (if r.2.1 then r.1.isPrefixOf n else n == r.1) = false) : Rust.ranked n d rows = d := by
  unfold Rust.ranked
  rw [List.find?_eq_none.mpr (by rintro ⟨a,b,c⟩ m t; exact absurd ((h _ m).symm.trans t) (by decide))]; rfl

private theorem lengths {n m : List Nat} (h : n.length ≠ m.length) : (n == m) = false := by
  rw [beq_eq_false_iff_ne]; rintro rfl; exact h rfl

private theorem size_eq (n : Slice Std.U8) : (bytes n).length = (Slice.len n).val := by simp [bytes]

private theorem rxRows_eq : Rust.rxRows = [([46,105,110,105,116],false,20),([46,112,108,116],false,21),([46,103,108,105,110,107],false,21),([46,116,101,120,116],false,22),([46,102,105,110,105],false,26)] := by decide

theorem code_exact (n : Slice Std.U8) : Gives (rank.code_rank n) (Rust.rx (bytes n)) := by
  have hit : ∀ {w : List Nat} {v : Std.U32}, bytes n = w → v.val = Rust.ranked w 24 Rust.rxRows → Gives (ok v) (Rust.rx (bytes n)) := fun e h => ⟨_,rfl,by rw [e]; exact h⟩
  have miss : (∀ r ∈ Rust.rxRows, (if r.2.1 then r.1.isPrefixOf (bytes n) else bytes n == r.1) = false) → Gives (ok 24#u32) (Rust.rx (bytes n)) :=
    fun h => ⟨_,rfl,(missed _ _ _ h).symm⟩
  rw [rxRows_eq] at miss
  unfold rank.code_rank
  repeat' first
    | refine compared n _ _ _ (by assumption) rfl (fun e => hit e (by decide)) (fun i ne other => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    apply miss
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> first
      | exact beq_eq_false_iff_ne.mpr ‹_›
      | (apply lengths; rw [size_eq]; simp only [List.length_cons,List.length_nil]; scalar_tac)

private theorem zeroRows_eq : Rust.zeroRows = [([46,100,97,116,97,46,114,101,108,46,114,111],false,34),([46,98,115,115,46,114,101,108,46,114,111],false,34),([46,108,98,115,115],false,42)] := by decide

theorem zero_exact (n : Slice Std.U8) : Gives (rank.zero_rank n) (Rust.zero (bytes n)) := by
  have hit : ∀ {w : List Nat} {v : Std.U32}, bytes n = w → v.val = Rust.ranked w 40 Rust.zeroRows → Gives (ok v) (Rust.zero (bytes n)) := fun e h => ⟨_,rfl,by rw [e]; exact h⟩
  have miss : (∀ r ∈ Rust.zeroRows, (if r.2.1 then r.1.isPrefixOf (bytes n) else bytes n == r.1) = false) → Gives (ok 40#u32) (Rust.zero (bytes n)) :=
    fun h => ⟨_,rfl,(missed _ _ _ h).symm⟩
  rw [zeroRows_eq] at miss
  unfold rank.zero_rank
  repeat' first
    | refine compared n _ _ _ (by assumption) rfl (fun e => hit e (by decide)) (fun i ne other => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    apply miss
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?_⟩ <;> first
      | exact beq_eq_false_iff_ne.mpr ‹_›
      | (apply lengths; rw [size_eq]; simp only [List.length_cons,List.length_nil]; scalar_tac)

private def codeRows : List (Name × Bool × Nat) := [([46,112,108,116],false,37),
    ([46,105,112,108,116],false,37)] ++ Rust.rwRows

private theorem rwRows_eq : Rust.rwRows = [([46,112,114,101,105,110,105,116,95,97,114,114,97,121],false,31),
    ([46,105,110,105,116,95,97,114,114,97,121],false,32),
    ([46,102,105,110,105,95,97,114,114,97,121],false,33),
    ([46,99,116,111,114,115],false,33),
    ([46,100,116,111,114,115],false,33),
    ([46,106,99,114],false,33),
    ([46,100,121,110,97,109,105,99],false,34),
    ([46,100,97,116,97,46,114,101,108,46,114,111],false,34),
    ([46,98,115,115,46,114,101,108,46,114,111],false,34),
    ([46,103,111,116],false,34),
    ([46,116,111,99],false,34),
    ([46,103,111,116,50],false,34),
    ([46,103,111,116,46,112,108,116],false,35),
    ([46,112,108,116],false,35),
    ([46,105,112,108,116],false,35),
    ([46,100,97,116,97],false,36),
    ([46,108,100,97,116,97],false,41)] := by decide
private theorem codeRows_eq : codeRows = [([46,112,108,116],false,37),
    ([46,105,112,108,116],false,37),
    ([46,112,114,101,105,110,105,116,95,97,114,114,97,121],false,31),
    ([46,105,110,105,116,95,97,114,114,97,121],false,32),
    ([46,102,105,110,105,95,97,114,114,97,121],false,33),
    ([46,99,116,111,114,115],false,33),
    ([46,100,116,111,114,115],false,33),
    ([46,106,99,114],false,33),
    ([46,100,121,110,97,109,105,99],false,34),
    ([46,100,97,116,97,46,114,101,108,46,114,111],false,34),
    ([46,98,115,115,46,114,101,108,46,114,111],false,34),
    ([46,103,111,116],false,34),
    ([46,116,111,99],false,34),
    ([46,103,111,116,50],false,34),
    ([46,103,111,116,46,112,108,116],false,35),
    ([46,112,108,116],false,35),
    ([46,105,112,108,116],false,35),
    ([46,100,97,116,97],false,36),
    ([46,108,100,97,116,97],false,41)] := by decide

set_option maxHeartbeats 4000000 in
private theorem data_exact (n : Slice Std.U8) : Gives (rank.data_rank n false) (Rust.ranked (bytes n) 37 Rust.rwRows) := by
  have hit : ∀ {w : List Nat} {v : Std.U32}, bytes n = w → v.val = Rust.ranked w 37 Rust.rwRows → Gives (ok v) (Rust.ranked (bytes n) 37 Rust.rwRows) :=
    fun e h => ⟨_,rfl,by rw [e]; exact h⟩
  have miss : (∀ r ∈ Rust.rwRows, (if r.2.1 then r.1.isPrefixOf (bytes n) else bytes n == r.1) = false) → Gives (ok 37#u32) (Rust.ranked (bytes n) 37 Rust.rwRows) :=
    fun h => ⟨_,rfl,(missed _ _ _ h).symm⟩
  rw [rwRows_eq] at miss
  unfold rank.data_rank
  simp only [Bool.false_eq_true,↓reduceIte]
  repeat' first
    | refine compared n _ _ _ (by assumption) rfl (fun e => hit e (by decide)) (fun i ne other => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    apply miss
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first
      | exact beq_eq_false_iff_ne.mpr ‹_›
      | (apply lengths; rw [size_eq]; simp only [List.length_cons,List.length_nil]; scalar_tac)

set_option maxHeartbeats 4000000 in
private theorem stub_exact (n : Slice Std.U8) : Gives (rank.data_rank n true) (Rust.ranked (bytes n) 37 codeRows) := by
  have hit : ∀ {w : List Nat} {v : Std.U32}, bytes n = w → v.val = Rust.ranked w 37 codeRows → Gives (ok v) (Rust.ranked (bytes n) 37 codeRows) :=
    fun e h => ⟨_,rfl,by rw [e]; exact h⟩
  have miss : (∀ r ∈ codeRows, (if r.2.1 then r.1.isPrefixOf (bytes n) else bytes n == r.1) = false) → Gives (ok 37#u32) (Rust.ranked (bytes n) 37 codeRows) :=
    fun h => ⟨_,rfl,(missed _ _ _ h).symm⟩
  rw [codeRows_eq] at miss
  unfold rank.data_rank
  simp only [Bool.false_eq_true,↓reduceIte]
  repeat' first
    | refine compared n _ _ _ (by assumption) rfl (fun e => hit e (by decide)) (fun i ne other => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    apply miss
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first
      | exact beq_eq_false_iff_ne.mpr ‹_›
      | (apply lengths; rw [size_eq]; simp only [List.length_cons,List.length_nil]; scalar_tac)

private theorem roRows_eq : Rust.roRows = [([46,105,110,116,101,114,112],false,3),
    ([46,110,111,116,101],true,4),
    ([46,104,97,115,104],false,5),
    ([46,103,110,117,46,104,97,115,104],false,5),
    ([46,100,121,110,115,121,109],false,6),
    ([46,100,121,110,115,116,114],false,7),
    ([46,103,110,117,46,118,101,114,115,105,111,110],true,8),
    ([46,114,101,108,97,46,100,121,110],false,13),
    ([46,114,101,108,97,46,112,108,116],false,13),
    ([46,114,101,108,114,46,100,121,110],false,13),
    ([46,114,101,108,114,46,97,117,116,104,46,100,121,110],false,13),
    ([46,114,101,108,46,100,121,110],false,13),
    ([46,114,101,108,46,112,108,116],false,13),
    ([46,100,121,110,97,109,105,99],false,14),
    ([46,103,111,116],false,14),
    ([46,108,114,111,100,97,116,97],false,15),
    ([46,101,104,95,102,114,97,109,101,95,104,100,114],false,29),
    ([46,101,104,95,102,114,97,109,101],false,29),
    ([46,114,111,100,97,116,97],true,27),
    ([46,114,111,100,97,116,97,46],true,27),
    ([46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101],true,28)] := by decide

/-- Families of names, if the name has no row of its own. -/
private theorem family_exact (n : Slice Std.U8)
    (h0 : (bytes n == [46,105,110,116,101,114,112]) = false)
    (h1 : (bytes n == [46,104,97,115,104]) = false)
    (h2 : (bytes n == [46,103,110,117,46,104,97,115,104]) = false)
    (h3 : (bytes n == [46,100,121,110,115,121,109]) = false)
    (h4 : (bytes n == [46,100,121,110,115,116,114]) = false)
    (h5 : (bytes n == [46,114,101,108,97,46,100,121,110]) = false)
    (h6 : (bytes n == [46,114,101,108,97,46,112,108,116]) = false)
    (h7 : (bytes n == [46,114,101,108,114,46,100,121,110]) = false)
    (h8 : (bytes n == [46,114,101,108,114,46,97,117,116,104,46,100,121,110]) = false)
    (h9 : (bytes n == [46,114,101,108,46,100,121,110]) = false)
    (h10 : (bytes n == [46,114,101,108,46,112,108,116]) = false)
    (h11 : (bytes n == [46,100,121,110,97,109,105,99]) = false)
    (h12 : (bytes n == [46,103,111,116]) = false)
    (h13 : (bytes n == [46,108,114,111,100,97,116,97]) = false)
    (h14 : (bytes n == [46,101,104,95,102,114,97,109,101,95,104,100,114]) = false)
    (h15 : (bytes n == [46,101,104,95,102,114,97,109,101]) = false) :
    Gives (rank.read_only_family n) (Rust.ro (bytes n)) := by
  have starts : ∀ (x : Slice Std.U8), core.slice.Slice.starts_with core.cmp.PartialEqU8 n x = ok ((bytes x).isPrefixOf (bytes n)) :=
    fun x => core.slice.Slice.starts_with_u8 n x
  have a : bytes (Array.make 5#usize [46#u8,110#u8,111#u8,116#u8,101#u8]).to_slice = [46,110,111,116,101] := rfl
  have b : bytes (Array.make 12#usize [46#u8,103#u8,110#u8,117#u8,46#u8,118#u8,101#u8,114#u8,115#u8,105#u8,111#u8,110#u8]).to_slice = [46,103,110,117,46,118,101,114,115,105,111,110] := rfl
  have c : bytes (Array.make 17#usize [46#u8,103#u8,99#u8,99#u8,95#u8,101#u8,120#u8,99#u8,101#u8,112#u8,116#u8,95#u8,116#u8,97#u8,98#u8,108#u8,101#u8]).to_slice = [46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101] := rfl
  unfold rank.read_only_family Rust.ro Rust.ranked
  simp only [lift,bind_ok,starts,a,b,c,roRows_eq,List.find?_cons,Bool.false_eq_true,↓reduceIte,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  have clash : [46,114,111,100,97,116,97].isPrefixOf (bytes n) = true → [46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101].isPrefixOf (bytes n) = false := by
    intro x
    rw [Bool.eq_false_iff]
    intro y
    obtain ⟨t,x⟩ := List.isPrefixOf_iff_prefix.mp x
    obtain ⟨u,y⟩ := List.isPrefixOf_iff_prefix.mp y
    have := x.trans y.symm
    simp at this
  have longer : [46,114,111,100,97,116,97,46].isPrefixOf (bytes n) = true → [46,114,111,100,97,116,97].isPrefixOf (bytes n) = true := fun h =>
    List.isPrefixOf_iff_prefix.mpr ((show [46,114,111,100,97,116,97] <+: [46,114,111,100,97,116,97,46] from ⟨[46],rfl⟩).trans (List.isPrefixOf_iff_prefix.mp h))
  cases x : [46,110,111,116,101].isPrefixOf (bytes n) <;> simp only [x,Bool.false_eq_true,↓reduceIte] <;> [skip;exact ⟨_,rfl,rfl⟩]
  cases y : [46,103,110,117,46,118,101,114,115,105,111,110].isPrefixOf (bytes n) <;> simp only [y,Bool.false_eq_true,↓reduceIte] <;> [skip;exact ⟨_,rfl,rfl⟩]
  cases z : [46,114,111,100,97,116,97].isPrefixOf (bytes n) <;> simp only [z,Bool.false_eq_true,↓reduceIte] <;>
    [skip;(simp only [clash z,Bool.false_eq_true,↓reduceIte]; exact ⟨_,rfl,rfl⟩)]
  cases v : [46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101].isPrefixOf (bytes n) <;> cases w : [46,114,111,100,97,116,97,46].isPrefixOf (bytes n) <;>
    simp only [v,w,Bool.false_eq_true,↓reduceIte] <;> first | exact ⟨_,rfl,rfl⟩ | exact absurd ((longer w).symm.trans z) (by decide)

set_option maxHeartbeats 4000000 in
theorem read_only_exact (n : Slice Std.U8) : Gives (rank.read_only_rank n) (Rust.ro (bytes n)) := by
  have hit : ∀ {w : List Nat} {v : Std.U32}, bytes n = w → v.val = Rust.ro w → Gives (ok v) (Rust.ro (bytes n)) := fun e h => ⟨_,rfl,by rw [e]; exact h⟩
  unfold rank.read_only_rank
  repeat' first
    | refine compared n _ _ _ (by assumption) rfl (fun e => hit e (by decide)) (fun i ne other => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    refine family_exact n ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first
      | exact beq_eq_false_iff_ne.mpr ‹_›
      | (apply lengths; rw [size_eq]; simp only [List.length_cons,List.length_nil]; scalar_tac)

/-- The rank of every section. -/
theorem rank_exact (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) :
    Gives (rank.section_rank n flags ty) (Rust.rank (bytes n) flags.val ty.val) := by
  have shift : ∀ (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64), 1#u64 <<< k = ok ⟨1#64 <<< k.toNat⟩ := fun k h => Straight.shl _ _ h
  have a : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rw [shift _ (by decide)]; rfl
  have w : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rw [shift _ (by decide)]; rfl
  have x : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rw [shift _ (by decide)]; rfl
  have t : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rw [shift _ (by decide)]; rfl
  have mask : (268435456#u64 ||| 4#u64) ||| 1024#u64 = 268436484#u64 := by decide
  have bits : ∀ m v : Std.U64, (flags &&& m = v) = (flags.val &&& m.val = v.val) := fun m v => by
    rw [UScalar.eq_equiv]; simp only [UScalar.val_and]
  have zero : (ty = bald_elf_types.SHT_NOBITS) = (ty.val = 8) := by rw [UScalar.eq_equiv]; simp only [global_simps]; rfl
  have b1 := bits 2#u64 0#u64
  have b2 := bits 268436484#u64 268435456#u64
  have b3 := bits 1#u64 0#u64
  have b4 := bits 4#u64 0#u64
  have b5 := bits 1024#u64 0#u64
  unfold rank.section_rank Rust.rank
  simp only [a,w,x,t,lift,bind_ok,mask,b1,b2,b3,b4,b5,zero,bne_iff_ne,ne_eq,beq_iff_eq,UScalar.ofNatCore_val_eq]
  by_cases c1 : flags.val &&& 2 = 0
  · simp only [c1,↓reduceIte]; exact ⟨_,rfl,rfl⟩
  by_cases c2 : flags.val &&& 268436484 = 268435456
  · by_cases c3 : flags.val &&& 1 = 0 <;> by_cases c4 : ty.val = 8 <;> simp only [c1,c2,c3,c4,↓reduceIte] <;> exact ⟨_,rfl,rfl⟩
  by_cases c3 : flags.val &&& 1 = 0
  · by_cases c4 : flags.val &&& 4 = 0
    · simp only [c1,c2,c3,c4,not_true_eq_false,↓reduceIte]; exact read_only_exact n
    · simp only [c1,c2,c3,c4,not_true_eq_false,not_false_eq_true,↓reduceIte]; exact code_exact n
  by_cases c5 : flags.val &&& 1024 = 0
  · by_cases c6 : ty.val = 8
    · simp only [c1,c2,c3,c5,c6,not_true_eq_false,not_false_eq_true,↓reduceIte]; exact zero_exact n
    · by_cases c4 : flags.val &&& 4 = 0
      · simp only [c1,c2,c3,c4,c5,c6,not_true_eq_false,not_false_eq_true,↓reduceIte,decide_false,Bool.false_and,Bool.false_eq_true]
        have code : (flags &&& 4#u64 != 0#u64) = false := by rw [bne_eq_false_iff_eq,b4]; exact c4
        rw [code]
        exact data_exact n
      · have stub : Rust.ranked (bytes n) 37 codeRows = if [str ".plt",str ".iplt"].contains (bytes n) then 37 else Rust.rw (bytes n) := by
          have one : ([46,112,108,116] : List Nat) = str ".plt" := by decide
          have two : ([46,105,112,108,116] : List Nat) = str ".iplt" := by decide
          unfold codeRows Rust.ranked Rust.rw Rust.ranked
          simp only [one,two,List.cons_append,List.nil_append,List.find?_cons,Bool.false_eq_true,↓reduceIte,List.contains_cons,
            List.contains_nil,Bool.or_false]
          cases bytes n == str ".plt" <;> cases bytes n == str ".iplt" <;> rfl
        have := stub_exact n
        rw [stub] at this
        have code : (flags &&& 4#u64 != 0#u64) = true := by rw [bne_iff_ne,ne_eq,b4]; exact c4
        have code' : (flags.val &&& 4 != 0) = true := by simpa only [bne_iff_ne,ne_eq] using c4
        simp only [c1,c2,c3,c5,c6,not_true_eq_false,not_false_eq_true,↓reduceIte,code,code',Bool.true_and]
        exact this
  · by_cases c6 : ty.val = 8 <;> simp only [c1,c2,c3,c5,c6,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> exact ⟨_,rfl,rfl⟩

#print axioms read_only_exact
#print axioms rank_exact
end RankNames
