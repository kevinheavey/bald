import RelrChecked

/-!
Eager x86-64 relocation with an ordered scope of ordinary strong exports.
Sites are virtual addresses relative to the importing image. Export
addresses are already in the process address space.
-/
namespace Relr.Dynamic

open Store Elf

abbrev NameBytes := List Nat
abbrev Scope := List (NameBytes × Nat)

inductive Fixup where
  | relr (addend : Nat)
  | relative (addend : Nat)
  | absolute (name : NameBytes) (addend : Nat)
  | glob (name : NameBytes)
  | jump (name : NameBytes)
  deriving DecidableEq, Repr

structure Op where
  site : Nat
  fixup : Fixup
  deriving DecidableEq, Repr

/-- The first definition wins, even when a later address is different. -/
def First (scope : Scope) (name : NameBytes) (s : Nat) : Prop :=
  ∃ before after, scope = before ++ (name, s) :: after ∧
    ∀ e ∈ before, e.1 ≠ name

theorem winner (scope : Scope) (name : NameBytes) (s : Nat) :
    scope.lookup name = some s ↔ First scope name s := by
  induction scope with
  | nil => simp [First]
  | cons e es ih =>
    obtain ⟨k,v⟩ := e
    constructor
    · intro h
      by_cases eq : k = name
      · subst k
        simp [List.lookup] at h
        exact ⟨[], es, by simp [h], by simp⟩
      · have miss := (beq_eq_false_iff_ne _ _).mpr (Ne.symm eq)
        have rest : es.lookup name = some s := by simpa [List.lookup, miss] using h
        obtain ⟨a,b,rfl,none⟩ := ih.mp rest
        exact ⟨(k,v)::a, b, rfl, List.forall_mem_cons.mpr ⟨eq,none⟩⟩
    · rintro ⟨a,b,h,none⟩
      cases a with
      | nil =>
        simp at h
        simp [List.lookup, h.1.1, h.1.2]
      | cons x xs =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        have ne : k ≠ name := none (k,v) (by simp)
        have rest := ih.mpr ⟨xs,b,rfl,fun y hy => none y (by simp [hy])⟩
        simp [List.lookup, show (name == k) = false from (beq_eq_false_iff_ne _ _).mpr (Ne.symm ne)]
        exact rest

def ready (scope : Scope) (mem : File) (op : Op) : Bool :=
  match op.fixup with
  | .relr a => peek 8 mem op.site == a
  | .relative _ => true
  | .absolute n _ | .glob n | .jump n => (scope.lookup n).isSome

def disjoint (x y : Op) := x.site + 8 ≤ y.site ∨ y.site + 8 ≤ x.site

def check (scope : Scope) (mem : File) (manifest actual : List Op) : Bool :=
  decide (actual.mergeSort (fun x y => decide (x.site ≤ y.site)) = manifest) &&
  decide (manifest.map Op.site).Nodup &&
  manifest.all (fun x => ready scope mem x &&
    manifest.all (fun y => decide (x.site = y.site ∨ x.site + 8 ≤ y.site ∨ y.site + 8 ≤ x.site)))

/-- Only RELR consults memory for the addend. Unresolved imports fail
admission, so zero here cannot silently supply a missing strong symbol. -/
def compute (scope : Scope) (bias : Nat) (mem : File) (op : Op) : Nat :=
  let sym := fun n => (scope.lookup n).getD 0
  (match op.fixup with
  | .relr _ => peek 8 mem op.site + bias
  | .relative a => a + bias
  | .absolute n a => sym n + a
  | .glob n | .jump n => sym n) % History.modulus 8

def step (scope : Scope) (bias : Nat) (mem : File) (op : Op) : File :=
  applyWrite mem ⟨op.site, order false (octets 8 (compute scope bias mem op))⟩

/-- ABI equations, with the manifest's addend and a positional winner. -/
def Correct (scope : Scope) (bias : Nat) (f : Fixup) (word : Nat) : Prop :=
  match f with
  | .relr a | .relative a => word = (bias + a) % 2^64
  | .absolute n a => ∃ s, First scope n s ∧ word = (s + a) % 2^64
  | .glob n | .jump n => ∃ s, First scope n s ∧ word = s % 2^64

variable {scope : Scope} {bias : Nat} {mem : File} {x : Op}

private theorem equation (h : ready scope mem x) :
    Correct scope bias x.fixup (compute scope bias mem x) := by
  cases k : x.fixup <;> simp only [ready, compute, Correct, k, beq_iff_eq] at h ⊢
  · rw [h, Nat.add_comm]; rfl
  · rw [Nat.add_comm]; rfl
  all_goals
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s, (winner _ _ _).mp hs, by rw [hs]; rfl⟩

private theorem skip (ops : List Op) (p : Nat)
    (away : ∀ y ∈ ops, y.site + 8 ≤ p ∨ p + 8 ≤ y.site) :
    peek 8 (ops.foldl (step scope bias) mem) p = peek 8 mem p := by
  induction ops generalizing mem with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons, ih (fun z hz => away z (by simp [hz]))]
    unfold step peek
    rw [read_disjoint _ _ _ _ (by simp only [word_size]; exact away y (by simp))]

private theorem hit (ops : List Op) (hx : x ∈ ops) (unique : (ops.map Op.site).Nodup)
    (gap : ∀ y ∈ ops, y.site ≠ x.site → disjoint y x) :
    (ops.map Op.site).count x.site = 1 ∧
    peek 8 (ops.foldl (step scope bias) mem) x.site = compute scope bias mem x := by
  induction ops generalizing mem with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hx with rfl | hx
    · have away (z : Op) (hz : z ∈ ys) : disjoint z x :=
        gap z (by simp [hz]) (fun eq => absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      constructor
      · simp [List.count_cons, List.count_eq_zero_of_not_mem absent]
      · rw [List.foldl_cons, skip ys x.site away]
        exact read_word mem x.site 8 _ false (Nat.mod_lt _ (by decide : 0 < History.modulus 8))
    · have ne : y.site ≠ x.site := fun eq => absent (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
      obtain ⟨c,v⟩ := ih hx tail (fun z hz => gap z (by simp [hz])) (mem := step scope bias mem y)
      have same : peek 8 (step scope bias mem y) x.site = peek 8 mem x.site :=
        skip [y] x.site (by intro z hz; simp at hz; subst z; exact gap y (by simp) ne)
      constructor
      · simp [List.count_cons, ne, Ne.symm ne, c]
      · rw [List.foldl_cons, v]
        simp only [compute, same]

/-- Any accepted schedule visits every intended word once, implements
the ABI equation there and preserves every byte outside the manifest. -/
theorem sound {manifest actual schedule : List Op}
    (ok : check scope mem manifest actual) (perm : schedule.Perm actual) (bias : Nat) :
    (∀ op ∈ manifest, (schedule.map Op.site).count op.site = 1 ∧
      Correct scope bias op.fixup (peek 8 (schedule.foldl (step scope bias) mem) op.site)) ∧
    (∀ p, (∀ op ∈ manifest, p < op.site ∨ op.site + 8 ≤ p) →
      schedule.foldl (step scope bias) mem p = mem p) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have pm : schedule.Perm manifest := by
    rw [← ok.1.1]
    exact perm.trans (List.mergeSort_perm _ _).symm
  constructor
  · intro op ho
    obtain ⟨c,v⟩ := hit (scope := scope) (bias := bias) (mem := mem) schedule
      (pm.mem_iff.mpr ho) ((pm.map Op.site).nodup_iff.mpr ok.1.2)
      (fun y hy ne => ((ok.2 y (pm.mem_iff.mp hy)).2 op ho).resolve_left ne)
    rw [v]
    exact ⟨c, equation (ok.2 op ho).1⟩
  · intro p away
    have frame (xs : List Op) (m : File) (h : ∀ x ∈ xs, x ∈ manifest) :
        xs.foldl (step scope bias) m p = m p := by
      induction xs generalizing m with
      | nil => rfl
      | cons x xs ih =>
        rw [List.foldl_cons, ih _ (fun y hy => h y (by simp [hy]))]
        apply unchanged
        simp only [word_size]
        exact away x (h x (by simp))
    exact frame schedule mem (fun _ h => pm.mem_iff.mp h)

/-- The only dependency of a word on the global scope. -/
def binding (scope : Scope) : Fixup → Option Nat
  | .relr _ | .relative _ => none
  | .absolute n _ | .glob n | .jump n => (scope.lookup n).map (· % 2^64)

private theorem depends {left right : Scope} {f : Fixup} {v w : Nat}
    (a : Correct left bias f v) (b : Correct right bias f w) :
    v = w ↔ binding left f = binding right f := by
  cases f <;> simp only [Correct, binding] at a b ⊢
  · simp [a,b]
  · simp [a,b]
  all_goals
    obtain ⟨s,first,val1⟩ := a
    obtain ⟨t,second,val⟩ := b
    rw [val1, val, (winner _ _ _).mpr first, (winner _ _ _).mpr second]
    simp [Option.map]
  · omega

/-- Replacing or reordering providers with the importer and its bias
fixed changes exactly the words whose selected address changes modulo
2^64. The two physical schedules can be unrelated permutations. -/
theorem rebind {left right : Scope} {manifest actual xs ys : List Op}
    (a : check left mem manifest actual) (b : check right mem manifest actual)
    (px : xs.Perm actual) (py : ys.Perm actual) (bias : Nat) (op : Op) (ho : op ∈ manifest) :
    peek 8 (xs.foldl (step left bias) mem) op.site =
      peek 8 (ys.foldl (step right bias) mem) op.site ↔
    binding left op.fixup = binding right op.fixup :=
  depends ((sound a px bias).1 op ho).2 ((sound b py bias).1 op ho).2

end Relr.Dynamic
