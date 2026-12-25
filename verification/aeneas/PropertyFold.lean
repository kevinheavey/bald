import GnuPropertyFold
import Straight
import SystemLinkFeatures

/-! A program promises a processor feature, such as IBT, exactly if every input does. An input can have several notes, and promises what any of them says. -/
-- `wrap` is for the build without overflow checks.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_gnu_property_fold
namespace PropertyFold

/-- What a note says: the number of its file and the bits. -/
abbrev Note := Std.U32 × Std.U32

/-- The merge reads the notes in the order of their files. -/
def add : List Note → Shared → Result Shared
  | [], s => ok s
  | x :: xs, s => do
    let t ← s.add x.1 x.2
    add xs t

def merged (x : Note) (xs : List Note) (files : Std.Usize) : Result Std.U32 := do
  let s ← Shared.new x.1 x.2
  let t ← add xs s
  t.finish files

/-- A file promises this bit. -/
def Has (xs : List Note) (f : Std.U32) (bit : Nat) : Prop := ∃ x ∈ xs, x.1 = f ∧ x.2.val.testBit bit = true

/-- What is known once the notes `xs` are merged: `old` are the files before the last one. -/
structure Seen (s : Shared) (xs : List Note) (old : List Std.U32) : Prop where
  once : (s.file :: old).Nodup
  below : ∀ f ∈ old, f.val < s.file.val
  files : ∀ f, f ∈ s.file :: old ↔ ∃ x ∈ xs, x.1 = f
  count : s.files.val = old.length+1
  earlier : ∀ bit < 32, s.earlier.val.testBit bit = true ↔ ∀ f ∈ old, Has xs f bit
  bits : ∀ bit, s.bits.val.testBit bit = true ↔ Has xs s.file bit

theorem seen_new (x : Note) : ∃ s, Shared.new x.1 x.2 = ok s ∧ s.file = x.1 ∧ Seen s [x] [] := by
  refine ⟨_,rfl,rfl,by simp,by simp,by simp [eq_comm],by simp,?_,by simp [Has]⟩
  intro bit small
  have ones : core.num.U32.MAX.val = 2^32-1 := rfl
  simp only [ones,Nat.testBit_two_pow_sub_one,small]
  simp

theorem has_snoc {xs : List Note} {x : Note} {f : Std.U32} {bit : Nat} :
    Has (xs ++ [x]) f bit ↔ Has xs f bit ∨ x.1 = f ∧ x.2.val.testBit bit = true := by
  simp [Has,or_and_right,exists_or]

theorem seen_add {s : Shared} {xs : List Note} {old : List Std.U32} (h : Seen s xs old) (x : Note) (order : s.file.val ≤ x.1.val)
    (room : x.1 ≠ s.file → s.files.val+1 ≤ Std.Usize.max) : ∃ t more, s.add x.1 x.2 = ok t ∧ Seen t (xs ++ [x]) more ∧ t.file = x.1 := by
  by_cases same : s.file = x.1
  · refine ⟨{s with bits := s.bits ||| x.2},old,by simp [Shared.add,same,lift],⟨h.once,h.below,?_,h.count,?_,?_⟩,same⟩
    · intro f
      simp only [h.files f,List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      refine ⟨Or.inl,Or.rec id fun is => ?_⟩
      exact (h.files f).mp (by rw [← is,← same]; simp)
    · intro bit small
      rw [h.earlier bit small]
      refine forall₂_congr fun f mem => ?_
      rw [has_snoc]
      have : x.1 ≠ f := by rintro rfl; have := h.below _ mem; rw [same] at this; omega
      simp [this]
    · intro bit
      simp [has_snoc,Nat.testBit_or,h.bits bit,same]
  · obtain ⟨n,plus,wrap,is⟩ := Straight.plusSize s.files 1#usize (by have := room (Ne.symm same); simpa using this)
    have less : s.file.val < x.1.val := by
      rcases Nat.lt_or_eq_of_le order with lt | eq
      · exact lt
      · exact absurd (UScalar.eq_of_val_eq eq) same
    have fresh : ∀ y ∈ xs, y.1 ≠ x.1 := fun y mem eq => by
      rcases List.mem_cons.mp ((h.files x.1).mpr ⟨y,mem,eq⟩) with e | e
      · exact same e.symm
      · have := h.below _ e; omega
    refine ⟨⟨s.earlier &&& s.bits,n,x.1,x.2⟩,s.file :: old,by simp [Shared.add,same,lift,plus,wrap],⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
    · refine List.nodup_cons.mpr ⟨fun mem => ?_,h.once⟩
      obtain ⟨y,mem,eq⟩ := (h.files _).mp mem
      exact fresh y mem eq
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact less
      · have := h.below _ mem; show f.val < x.1.val; omega
    · intro f
      rw [List.mem_cons,h.files f]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      rw [or_comm,eq_comm (a := f)]
    · simp [is,h.count]
    · intro bit small
      have at_ : ∀ f ∈ s.file :: old, (Has (xs ++ [x]) f bit ↔ Has xs f bit) := fun f mem => by
        obtain ⟨y,mem',eq⟩ := (h.files f).mp mem
        have : x.1 ≠ f := fun e => fresh y mem' (eq.trans e.symm)
        simp [has_snoc,this]
      rw [forall₂_congr fun f mem => at_ f mem]
      simp [Nat.testBit_and,h.earlier bit small,h.bits bit,and_comm]
    · intro bit
      have : ¬Has xs x.1 bit := fun ⟨y,mem,eq,_⟩ => fresh y mem eq
      simp [has_snoc,this]

/-- **The program has a bit exactly if every file does.** `files` are the inputs that count: those with code. -/
theorem shared (x : Note) (xs : List Note) (order : (x :: xs).Pairwise fun a b => a.1.val ≤ b.1.val) (files : List Std.U32) (once : files.Nodup)
    (known : ∀ y ∈ x :: xs, y.1 ∈ files) (n : Std.Usize) (count : n.val = files.length) :
    ∃ v, merged x xs n = ok v ∧ ∀ bit, v.val.testBit bit = true ↔ ∀ f ∈ files, Has (x :: xs) f bit := by
  have size : ∀ {s : Shared} {ys : List Note} {old}, Seen s ys old → (∀ y ∈ ys, y.1 ∈ files) → (s.file :: old).Subperm files := fun h all =>
    List.subperm_of_subset h.once fun f mem => by obtain ⟨y,mem,eq⟩ := (h.files f).mp mem; exact eq ▸ all y mem
  have walk : ∀ (ys done : List Note) (s : Shared) (old : List Std.U32), done ++ ys = x :: xs → Seen s done old → (∀ y ∈ ys, s.file.val ≤ y.1.val) →
      ∃ t more, add ys s = ok t ∧ Seen t (x :: xs) more := by
    intro ys
    induction ys with
    | nil => intro done s old all h _; exact ⟨s,old,rfl,by simpa [← all] using h⟩
    | cons y ys ih =>
      intro done s old all h later
      have mem : y ∈ x :: xs := by rw [← all]; simp
      obtain ⟨t,more,run,next,file⟩ := seen_add h y (later y (by simp)) fun new => by
        have sub : (y.1 :: s.file :: old).Subperm files := by
          refine List.subperm_of_subset (List.nodup_cons.mpr ⟨fun mem => ?_,h.once⟩) fun f mem' => ?_
          · rcases List.mem_cons.mp mem with e | e
            · exact new e
            · have := h.below _ e; have := later y (by simp); omega
          · rcases List.mem_cons.mp mem' with rfl | mem'
            · exact known y mem
            · exact (size h fun z mz => known z (by rw [← all]; simp [mz])).subset mem'
        have := sub.length_le
        have := n.hmax
        have := h.count
        simp only [List.length_cons] at *
        scalar_tac
      rw [← all] at order
      have order := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1
      obtain ⟨u,last,run',done'⟩ := ih (done ++ [y]) t more (by simpa using all) next fun z mz => by rw [file]; exact order z mz
      exact ⟨u,last,by simp [add,run,run'],done'⟩
  obtain ⟨s,new,file,first⟩ := seen_new x
  obtain ⟨t,old,run,h⟩ := walk xs [x] s [] rfl first (by rw [file]; exact (List.pairwise_cons.mp order).1)
  have sub := size h known
  have zero : (0#u32 : Std.U32).val = 0 := rfl
  by_cases full : t.files = n
  · refine ⟨t.earlier &&& t.bits,by simp [merged,new,run,Shared.finish,full],fun bit => ?_⟩
    have perm := sub.perm_of_length_le (by rw [← count,← full,h.count]; simp)
    rw [show (∀ f ∈ files, Has (x :: xs) f bit) ↔ ∀ f ∈ t.file :: old, Has (x :: xs) f bit from forall_congr' fun f => by rw [perm.mem_iff]]
    by_cases small : bit < 32
    · simp [Nat.testBit_and,h.earlier bit small,h.bits bit,and_comm]
    · have big : ∀ w : Std.U32, w.val.testBit bit = false := fun w =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by have := w.hBounds; scalar_tac) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt small) : 2^32 ≤ 2^bit))
      have : ¬Has (x :: xs) t.file bit := fun ⟨y,_,_,is⟩ => by rw [big] at is; cases is
      simp [Nat.testBit_and,big,this]
  · refine ⟨0#u32,by simp [merged,new,run,Shared.finish,full],fun bit => ?_⟩
    rw [zero,Nat.zero_testBit]
    refine ⟨fun h => (by cases h),fun all => absurd ?_ full⟩
    -- A file without a note promises nothing.
    have back : files ⊆ t.file :: old := fun f mem => by
      obtain ⟨y,my,eq,_⟩ := all f mem
      exact (h.files f).mpr ⟨y,my,eq⟩
    have := (List.subperm_of_subset once back).length_le
    have := sub.length_le
    have := h.count
    simp only [List.length_cons] at *
    apply UScalar.eq_of_val_eq
    omega

/-- **The merged bits, with those that the command forces, are the processor features that the claim asks for.** The inputs that count are the files of the link, by their
numbers, and the notes say of each what the claim reads in it. -/
theorem claimed (p : SystemLink.Plan) (x : Note) (xs : List Note) (order : (x :: xs).Pairwise fun a b => a.1.val ≤ b.1.val) (n : Std.Usize)
    (count : n.val = p.link.source.files.size) (few : n.val ≤ 2^32) (known : ∀ y ∈ x :: xs, y.1.val < n.val)
    (agree : ∀ f : Std.U32, ∀ g, p.link.source.files[f.val]? = some g → ∀ bit < 2, Has (x :: xs) f bit ↔ g.features.testBit bit = true) :
    ∃ v, merged x xs n = ok v ∧ ∀ bit < 2, (v.val ||| p.options.forced).testBit bit = (SystemLink.features p).testBit bit := by
  let number := fun i : Fin n.val => (Std.U32.ofNatCore i.val (by have := i.isLt; scalar_tac) : Std.U32)
  have at_ : ∀ i, (number i).val = i.val := fun i => by simp [number]
  obtain ⟨v,run,is⟩ := shared x xs order (List.ofFn number)
    (List.nodup_ofFn.mpr fun i j same => Fin.ext (by rw [← at_ i,← at_ j,same]))
    (fun y mem => List.mem_ofFn.mpr ⟨⟨y.1.val,known y mem⟩,UScalar.eq_of_val_eq (at_ _)⟩) n (by simp)
  refine ⟨v,run,fun bit small => ?_⟩
  rw [Bool.eq_iff_iff,SystemLink.feature_shared p bit small,Nat.testBit_or,Bool.or_eq_true,is]
  refine or_congr_left ⟨fun all g mem => ?_,fun all f mem => ?_⟩
  · obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
    refine (agree (number ⟨i,by omega⟩) _ (by rw [at_]; exact Array.getElem?_eq_getElem lt) bit small).mp (all _ (List.mem_ofFn.mpr ⟨_,rfl⟩))
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    have lt : i.val < p.link.source.files.size := by have := i.isLt; omega
    exact (agree _ _ (by rw [at_]; exact Array.getElem?_eq_getElem lt) bit small).mpr (all _ (Array.getElem_mem lt))

/-- Two files, of which the first has two notes, one for each feature: only IBT is common. -/
theorem example_shared : ∃ v, merged (0#u32,1#u32) [(0#u32,2#u32),(3#u32,1#u32)] 2#usize = ok v ∧ v.val.testBit 0 = true ∧ v.val.testBit 1 = false := by
  obtain ⟨v,run,is⟩ := shared (0#u32,1#u32) [(0#u32,2#u32),(3#u32,1#u32)] (by simp) [0#u32,3#u32] (by simp) (by simp) 2#usize rfl
  exact ⟨v,run,(is 0).mpr (by simp [Has]),Bool.eq_false_iff.mpr fun on => by have := (is 1).mp on; simp [Has,Nat.testBit] at this⟩

#print axioms shared
#print axioms claimed
#print axioms example_shared
end PropertyFold
