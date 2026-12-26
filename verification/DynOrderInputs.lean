import DynOrderRules

/-! Section information needed before GNU x86-64 default ordering. In particular, no hypothesis
mentions the rank assigned by the sort, or the result of either RELRO test. -/
namespace OrderInputs
open Relr.Dynamic.Merge RelroNames

def reserved : List Name := always ++ plts ++ ifuncs ++ others ++ got
def pieces : List Name := [str ".plt.got", str ".plt.sec"]

/-- Six bytes distinguish the GNU unwind names from all early read-only names. -/
def prefixes := [".eh_fr", ".sfram", ".gcc_e", ".gnu_e", ".excep"].map str

/-- Memory permissions, TLS membership and zero fill can come from a contributing part.
The name and note type are those of the output. -/
structure Profile (n : Name) (perm : Nat) (tls zero note unwind : Bool) : Prop where
  wx : perm ≠ 7
  zeros : zero → perm = 6
  read : note ∨ n = str ".rodata" ∨ unwind → perm = 4
  code : n ∈ plts ∨ n ∈ pieces → perm = 5
  slots : n ∈ got → perm = 6
  thread : tls → n ∉ tables ++ got ++ RankLink.slots ++ [str ".bss"]
  stored : zero → n ∈ reserved → n ∈ RankFits.tails

def access (f : Nat) := 4 + (if f &&& 4 == 4 then 1 else 0) + (if f &&& 1 == 1 then 2 else 0)

/-- Unloaded sections may have arbitrary contents but cannot be linker tables or PLT code. -/
structure Metadata (n : Name) (f : Nat) (unwind : Bool) : Prop where
  alloc : f.testBit 0 ∧ (f.testBit 10 ∨ n ∈ reserved) ∨ n ∈ pieces ∨ n ∈ plts ∨ n ∈ got → f.testBit 1
  large : f.testBit 0 ∧ n ∈ reserved ∨ unwind → f.testBit 28 = false
  names : unwind → n.take 6 ∈ prefixes
  unloaded : f.testBit 1 = false → f.testBit 10 = false

structure Header (n : Name) (f ty : Nat) (unwind : Bool) : Prop extends Metadata n f unwind where
  memory : f.testBit 1 → Profile n (access f) (f &&& 1024 != 0) (ty == 8) (ty == 7) unwind

variable {n : Name} {f ty : Nat} {u : Bool}

theorem permissions (f : Nat) :
    access f = 4 + (if f.testBit 2 then 1 else 0) + (if f.testBit 0 then 2 else 0) := by
  unfold access
  rw [(RankFits.bits f).1,(RankFits.bits f).2.2.1]
  cases f.testBit 2 <;> cases f.testBit 0 <;> rfl

theorem readOnly (h : Header n f ty u) (a : f.testBit 1) (r : ty = 7 ∨ n = str ".rodata" ∨ u) :
    f.testBit 0 = false ∧ f.testBit 2 = false := by
  have p := (h.memory a).read (by simpa using r)
  rw [permissions] at p
  cases w : f.testBit 0 <;> cases x : f.testBit 2 <;> rw [w,x] at p <;> simp_all

theorem sound (h : Header n f ty u) (a : f.testBit 1) :
    (ty = 8 → f.testBit 0) ∧ (f.testBit 0 → f.testBit 2 = false) := by
  constructor
  · intro z
    have p := (h.memory a).zeros (by simp [z])
    rw [permissions] at p
    cases w : f.testBit 0 <;> cases x : f.testBit 2 <;> rw [w,x] at p <;> simp_all
  · intro w
    have p := (h.memory a).wx
    rw [permissions,w] at p
    cases x : f.testBit 2 <;> rw [x] at p <;> simp_all

theorem code (h : Header n f ty u) (c : n ∈ plts ∨ n ∈ pieces) :
    f.testBit 1 ∧ f.testBit 0 = false ∧ f.testBit 2 ∧ ty ≠ 8 := by
  have a := h.alloc (c.elim (fun p => .inr (.inr (.inl p))) (fun p => .inr (.inl p)))
  have p := (h.memory a).code c
  have z : ty ≠ 8 := fun e => by have := (h.memory a).zeros (by simp [e]); omega
  refine ⟨a,?_,?_,z⟩ <;> rw [permissions] at p <;>
    cases w : f.testBit 0 <;> cases x : f.testBit 2 <;> rw [w,x] at p <;> simp_all

theorem thread (h : Header n f ty u) (t : f.testBit 10) :
    n ∉ tables ∧ n ∉ got ∧ n ∉ RankLink.slots ∧ n ≠ str ".bss" := by
  have a : f.testBit 1 := by
    cases e : f.testBit 1
    · rw [h.unloaded e] at t; contradiction
    · rfl
  have p := (h.memory a).thread (by rw [(RankFits.bits f).2.2.2.1,t]; decide)
  simpa [and_assoc] using p

/-- The two translated tests reduce to these expressions. A TLS NOBITS section
cannot be protected even if it shares the name of a protected table. -/
theorem protectedData (h : Header n f ty u) (now lazy : Bool) (r : Nat)
    (test : kept n f ty r now lazy ∨ (got.contains n && lazy && ty != 8) = true) :
    f.testBit 1 ∧ f.testBit 0 ∧ (f.testBit 28 → f.testBit 2 ∨ f.testBit 10) ∧
    (ty = 8 → n ∈ RankFits.tails) := by
  have facts : f.testBit 0 ∧ (f.testBit 10 ∨ n ∈ reserved) ∧ (ty = 8 → ¬ f.testBit 10) := by
    rcases test with k|g
    · unfold kept at k
      rw [(RankFits.bits f).1,(RankFits.bits f).2.2.2.1] at k
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at k
      obtain ⟨⟨⟨w,z⟩,_⟩,b⟩ := k
      refine ⟨by cases e : f.testBit 0 <;> simp_all,?_,fun e t => by simp [e,t] at z⟩
      by_cases t : f.testBit 10 = true
      · exact .inl t
      right
      apply Classical.byContradiction; intro no
      simp only [reserved,List.mem_append,not_or] at no
      obtain ⟨⟨⟨⟨a,p⟩,i⟩,o⟩,g⟩ := no
      simp [named,(RankFits.bits f).2.2.2.1,t,a,p,i,o,g] at b
    · simp only [Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at g
      have p := (h.memory (h.alloc (.inr (.inr (.inr g.1.1))))).slots g.1.1
      rw [permissions] at p
      refine ⟨?_,.inr (List.mem_append_right _ g.1.1),fun e => absurd e g.2⟩
      cases w : f.testBit 0 <;> cases x : f.testBit 2 <;> rw [w,x] at p <;> simp_all
  obtain ⟨w,m,z⟩ := facts
  have a := h.alloc (.inl ⟨w,m⟩)
  refine ⟨a,w,fun big => ?_,fun e => (h.memory a).stored (by simp [e]) (m.resolve_left (z e))⟩
  exact .inr (m.resolve_right fun r => by rw [h.large (.inl ⟨w,r⟩)] at big; contradiction)

private theorem unwind_ro (name_ : n.take 6 ∈ prefixes) : 27 ≤ Rust.ro n := by
  have low : ∀ r ∈ Rust.roRows, r.2.2 < 27 → ∀ p ∈ prefixes,
      p.take r.1.length ≠ r.1.take 6 := by decide
  unfold Rust.ro Rust.ranked
  cases e : Rust.roRows.find? fun (s,starts,_) => if starts then s.isPrefixOf n else n == s with
  | none => exact Nat.le_refl _
  | some r =>
    change 27 ≤ r.2.2
    apply Nat.le_of_not_gt
    intro lt
    have hit := List.find?_some e
    change (if r.2.1 then r.1.isPrefixOf n else n == r.1) = true at hit
    have pre : r.1 <+: n := by
      split at hit
      · exact List.isPrefixOf_iff_prefix.mp hit
      · rw [beq_iff_eq.mp hit]; exact List.prefix_refl _
    apply low r (List.mem_of_find?_eq_some e) lt _ name_
    have eq := congrArg (List.take 6) (List.prefix_iff_eq_take.mp pre)
    rw [eq,List.take_take,List.take_take,Nat.min_comm]

def rank (now : Bool) (n : Name) (f ty : Nat) := RankLink.linked now n f (Rust.rank n f ty)

theorem tableRank (h : Header n f ty u) (a : f.testBit 1) (table : u) (now : Bool) :
    27 ≤ rank now n f ty := by
  obtain ⟨w,x⟩ := readOnly h a (.inr (.inr table))
  obtain ⟨b0,b1,b2,_,_,_,big⟩ := RankFits.bits f
  have lo := unwind_ro (h.names table)
  have base : Rust.rank n f ty = Rust.ro n := by
    unfold Rust.rank
    rw [b0,b1,b2,big,w,x,a,h.large (.inr table)]
    cases f.testBit 10 <;> rfl
  unfold rank RankLink.linked
  rw [base]
  split <;> first | omega | split <;> first | omega | split <;> omega

end OrderInputs

namespace RankFits
open Relr.Dynamic.Merge
/-- A name from such a table has the rank 35 only if a row with this rank is about it. -/
theorem ranked_from (l : List Name) (n : Name) (d : Nat) (rs : List (Name × Bool × Nat)) (other : d ≠ 35)
    (all_ : ∀ r ∈ rs, r.2.2 = 35 → r.2.1 = false ∧ r.1 ∈ l) (h : Rust.ranked n d rs = 35) : n ∈ l := by
  unfold Rust.ranked at h
  cases f : rs.find? fun (s,starts,_) => if starts then s.isPrefixOf n else n == s with
  | none => rw [f] at h; exact absurd h other
  | some r =>
    rw [f] at h
    obtain ⟨whole,mem⟩ := all_ r (List.mem_of_find?_eq_some f) h
    have on := List.find?_some f
    simp only [whole,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at on
    exact on ▸ mem

/-- **Only three names have the rank of `.got.plt`,** and only if they are writable. -/
theorem slot_origin {now : Bool} {n : Name} {f ty : Nat} (h : OrderInputs.rank now n f ty = 35) :
    f.testBit 0 = true ∧ (n = str ".got.plt" ∨ n ∈ RelroNames.plts) := by
  have r : Rust.rank n f ty = 35 := by
    unfold OrderInputs.rank RankLink.linked at h
    split at h
    · omega
    split at h
    · omega
    split at h <;> omega
  have low := (bits f).1
  unfold Rust.rank at r
  cases w : f.testBit 0 with
  | false =>
    rw [low,w] at r
    simp only [Bool.false_eq_true,↓reduceIte,beq_self_eq_true] at r
    exfalso
    split at r
    · omega
    split at r
    · omega
    split at r
    · exact List.not_mem_nil (ranked_from [] _ _ _ (by decide) (by decide) r)
    · exact List.not_mem_nil (ranked_from [] _ _ _ (by decide) (by decide) r)
  | true =>
    rw [low,w] at r
    simp only [↓reduceIte,show ((1 : Nat) == 0) = false from rfl,Bool.false_eq_true] at r
    refine ⟨rfl,?_⟩
    split at r
    · omega
    split at r
    · split at r <;> omega
    split at r
    · split at r <;> omega
    split at r
    · exact absurd (ranked_from [] _ _ _ (by decide) (by decide) r) List.not_mem_nil
    split at r
    · omega
    · have := ranked_from (str ".got.plt" :: RelroNames.plts) _ _ _ (by decide) (by decide) r
      exact List.mem_cons.mp this

end RankFits

namespace OrderInputs
open Relr.Dynamic.Merge

/-- The GNU binner distinguishes allocation, exclusion, MBIND, notes and NOBITS.
Its own script can ignore the class, which only makes its uniqueness stronger. -/
abbrev Key := Name × Nat × Bool × Bool
def key (n : Name) (f ty : Nat) : Key := (n, f &&& 0x81000002, ty == 7, ty == 8)

/-- What the serial binner proves, projected out of its Rust types so that
the later stages can use it even when translated separately. -/
structure Bins (keys : List Key) (alignments : List Nat) : Prop where
  distinct : keys.Nodup
  powers : ∀ a ∈ alignments, a.isPowerOfTwo

theorem maxPower {xs : List Nat} {a : Nat} (first : a.isPowerOfTwo)
    (powers : ∀ x ∈ xs, x.isPowerOfTwo) : (xs.foldl max a).isPowerOfTwo := by
  induction xs generalizing a with
  | nil => exact first
  | cons x xs ih =>
    apply ih
    · rcases Nat.le_total a x with le|le
      · rw [Nat.max_eq_right le]; exact powers x List.mem_cons_self
      · rw [Nat.max_eq_left le]; exact first
    · exact fun y m => powers y (List.mem_cons_of_mem x m)

/-- Adding a new linker table, including the first PLT slot table, preserves the facts. -/
theorem Bins.push {ks as k a} (b : Bins ks as) (fresh : k ∉ ks) (power : Nat.isPowerOfTwo a) :
    Bins (ks ++ [k]) (as ++ [a]) := by
  refine ⟨List.nodup_append.mpr ⟨b.distinct,by simp,?_⟩,fun x m => ?_⟩
  · intro x mx y my e
    rw [List.mem_singleton] at my
    exact fresh ((e.trans my) ▸ mx)
  · rcases List.mem_append.mp m with old|new
    · exact b.powers x old
    · rw [List.mem_singleton.mp new]; exact power

theorem gotKey {n : Name} {f ty : Nat} {u : Bool} (h : Header n f ty u)
    (ordinary : f &&& 0x81000000 = 0) (gotName : n = str ".got.plt") :
    key n f ty = key (str ".got.plt") 3 1 := by
  have g : n ∈ RelroNames.got := by rw [gotName]; decide
  have a := h.alloc (.inr (.inr (.inr g)))
  have p := h.memory a
  have w := p.slots g
  have note : (ty == 7) = false := by
    cases e : ty == 7
    · rfl
    · have := p.read (.inl e); omega
  have stored : (ty == 8) = false := by
    cases e : ty == 8
    · rfl
    · have m := p.stored e (List.mem_append_right _ g)
      rw [gotName] at m
      exact absurd m (by decide)
  unfold key
  rw [show 0x81000002 = 0x81000000 ||| (2 : Nat) from rfl,Nat.and_or_distrib_left,
    ordinary,(RankFits.bits f).2.1,a,note,stored,gotName]
  rfl

theorem oneGot {keys : List Key} (distinct : keys.Nodup) {i j : Nat}
    (a : keys[i]? = some (key (str ".got.plt") 3 1))
    (b : keys[j]? = some (key (str ".got.plt") 3 1)) : i = j :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp a).1 distinct).mp (a.trans b.symm)

theorem slot {n : Name} {f ty : Nat} {u now : Bool} (h : Header n f ty u) (r : rank now n f ty = 35) :
    n = str ".got.plt" := by
  obtain ⟨w,e|p⟩ := RankFits.slot_origin r
  · exact e
  · rw [(code h (.inl p)).2.1] at w; contradiction

/-- A lazy GOT has a protected header but unprotected slots. Immediate binding
protects the section. Neither mode changes its position. -/
theorem gotExample (now : Bool) :
    Header (str ".got.plt") 3 1 false ∧ rank now (str ".got.plt") 3 1 = 35 ∧
    RelroNames.kept (str ".got.plt") 3 1 35 now true = now := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩,?_,?_⟩ <;> cases now <;> decide

theorem stubExample : Header (str ".plt") 6 1 false ∧ rank false (str ".plt") 6 1 = 21 ∧
    rank false (str ".plt") 3 1 = 35 ∧ ¬ Header (str ".plt") 3 1 false := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩,?_,?_,fun h => ?_⟩
  all_goals first | decide | exact absurd (code h (.inl (by decide))).2.1 (by decide)

/-- Initialized TLS is protected and precedes the zero-fill overlay. A PLT
fragment in that overlay would violate the file-backed code requirement. -/
theorem tlsExample (now : Bool) :
    Header (str ".tdata") 1027 1 false ∧ Header (str ".tbss") 1027 8 false ∧
    rank now (str ".tdata") 1027 1 = 29 ∧ rank now (str ".tbss") 1027 8 = 30 ∧
    RelroNames.kept (str ".tdata") 1027 1 29 now false = true ∧
    RelroNames.kept (str ".tbss") 1027 8 30 now false = false ∧ ¬ Header (str ".plt.sec") 6 8 false := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩,⟨⟨?_,?_,?_,?_⟩,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩,
    ?_,?_,?_,?_,fun h => (code h (.inr (by decide))).2.2.2 rfl⟩ <;> cases now <;> decide

theorem binsExample : Bins [key (str ".plt") 6 1, key (str ".got.plt") 3 1] [16,8] :=
  Bins.push (ks := [key (str ".plt") 6 1]) (as := [16])
    ⟨by simp, fun x h => by rw [List.mem_singleton.mp h]; exact ⟨4,rfl⟩⟩ (by decide) ⟨3,rfl⟩

theorem repeated :
    ¬ [key (str ".got.plt") 3 1,key (str ".got.plt") 3 6].Nodup ∧
    [key (str ".foo") 3 1,key (str ".foo") 3 8].Nodup := by decide

#print axioms tlsExample
#print axioms binsExample
#print axioms maxPower
#print axioms Bins.push
#print axioms gotKey
#print axioms protectedData
#print axioms tableRank
#print axioms sound
#print axioms thread
#print axioms slot
#print axioms oneGot
#print axioms gotExample
#print axioms stubExample
#print axioms repeated
end OrderInputs
