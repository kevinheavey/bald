import ContentsStage

/-! What the loader's relocations have to be like so that the conditions `written words` and `resolvers` hold, and so that they name no other symbols than those in
`Spots.rows`. Each row can be judged alone, but the tables also have to say which rows come first and which belong to the PLT. -/
namespace LoaderRows
open Std SystemLink SystemLink.Meaning SystemLink.Stages
variable {c : Case} {s : Spots}

/-- One relocation of the loader is in order. -/
structure Proper (c : Case) (s : Spots) (e : Entry) : Prop where
  known : [1,5,6,7,8,16,17,18,32,33,36,37].contains e.code = true
  /-- The kinds that need a symbol have one. -/
  named : [1,5,6,7,32,33].contains e.code = true → e.row ≠ 0
  listed : e.row ≠ 0 → e.row < c.places.count ∧ ∃ k, (k,e.row) ∈ s.rows ∧ c.finds k e.row = true
  /-- Loaders differ in what they do with an addend here. -/
  bare : e.code = 6 ∨ e.code = 7 ∨ e.code = 16 → e.addend = 0
  /-- The loader can write there while it does this. -/
  open_ : c.view.allows 2 e.site (c.view.written c.bytes e) = true
  /-- An indirect relocation has a resolver of this file. -/
  own : e.code = 37 → ∃ f j g n off, f < c.link.source.files.size ∧ j < c.link.source.files[f]!.symbols.size ∧ c.plan.kind (c.link.key f j) = 10 ∧
    c.place (c.link.key f j) = .inside g n off ∧ c.home (g,n) off = some e.addend

/-- The tables that the dynamic section names. -/
structure Tables (c : Case) : Prop where
  /-- The rows have an addend of their own. -/
  kind : (c.view.tags.lookup 20).all (· == 7) = true
  /-- If functions are bound at the first call, the table for this has only kinds that the loader then knows. -/
  late : c.loaded = true → c.view.eager = false → ∀ table size, c.view.tags.lookup 23 = some table → c.view.tags.lookup 2 = some size →
    ∀ i < size/24, ∃ n, c.number (table+24*i+8) 4 = some n ∧ [7,36,37].contains n = true
  /-- DT_RELACOUNT counts rows that only add the load address. -/
  counted : ∀ n, c.view.tags.lookup 0x6ffffff9 = some n → n = 0 ∧ (c.view.tags.lookup 7 = none ∨ c.view.tags.lookup 8 = none) ∨
    ∃ table size, c.view.tags.lookup 7 = some table ∧ c.view.tags.lookup 8 = some size ∧ n ≤ size/24 ∧ ∀ i < n, c.number (table+24*i+8) 8 = some 8

/-- What each number asks for, on x86-64. -/
theorem requests : (List.range 38).all (fun n => (Machine.x86.request n == some .jump) == (n == 7) && (Machine.x86.request n == some .slot) == (n == 6) &&
    (Machine.x86.request n == some .module) == (n == 16) && (Machine.x86.request n == some .indirect) == (n == 37)) = true := by decide +kernel

theorem request {n : Nat} (lt : n < 38) : (Machine.x86.request n = some .jump ↔ n = 7) ∧ (Machine.x86.request n = some .slot ↔ n = 6) ∧
    (Machine.x86.request n = some .module ↔ n = 16) ∧ (Machine.x86.request n = some .indirect ↔ n = 37) := by
  have := List.all_eq_true.mp requests n (List.mem_range.mpr lt)
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := this
  exact ⟨by simpa using Bool.eq_iff_iff.mp a,by simpa using Bool.eq_iff_iff.mp b,by simpa using Bool.eq_iff_iff.mp c,by simpa using Bool.eq_iff_iff.mp d⟩

theorem Proper.small {e : Entry} (p : Proper c s e) : e.code < 38 := by
  have := p.known
  simp only [List.contains_eq_mem,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at this
  omega

/-- **The condition `written words`.** -/
theorem written (machine : c.view.machine = .x86) (rows : ∀ e ∈ c.view.entries, Proper c s e) (tables : Tables c) :
    (c.fillable && c.bindable && c.counted && c.answerable) = true := by
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · unfold Case.fillable
    simp only [Bool.or_eq_true]
    exact .inr (List.all_eq_true.mpr fun e mem => (rows e mem).open_)
  · unfold Case.bindable
    simp only [Bool.and_eq_true]
    refine ⟨⟨List.all_eq_true.mpr fun e mem => ?_,tables.kind⟩,?_⟩
    · have p := rows e mem
      obtain ⟨jump,slot,module,_⟩ := request p.small
      rw [machine]
      by_cases h : e.code = 6 ∨ e.code = 7 ∨ e.code = 16
      · simp [p.bare h]
      · have a : Machine.x86.request e.code ≠ some .jump := fun x => h (.inr (.inl (jump.mp x)))
        have b : Machine.x86.request e.code ≠ some .slot := fun x => h (.inl (slot.mp x))
        have d : Machine.x86.request e.code ≠ some .module := fun x => h (.inr (.inr (module.mp x)))
        simp [a,b,d]
    · cases loaded : c.loaded
      · rfl
      cases eager : c.view.eager
      · simp only [Bool.not_true,Bool.false_or]
        split
        · rename_i table size one two
          refine List.all_eq_true.mpr fun i mem => ?_
          obtain ⟨n,is,ok⟩ := tables.late loaded eager table size one two i (List.mem_range.mp mem)
          rw [is]
          exact ok
        · rfl
      · simp
  · unfold Case.counted
    cases h : c.view.tags.lookup 0x6ffffff9 with
    | none => rfl
    | some n =>
      rw [Option.all_some]
      rcases tables.counted n h with ⟨rfl,none_⟩ | ⟨table,size,one,two,le,all⟩
      · rcases none_ with e | e <;> rw [e] <;> split <;> simp_all
      · rw [one,two]
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨le,List.all_eq_true.mpr fun i mem => by rw [all i (List.mem_range.mp mem)]; rfl⟩
  · unfold Case.answerable
    refine List.all_eq_true.mpr fun e mem => ?_
    have p := rows e mem
    have known := p.known
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [List.contains_eq_mem,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at known ⊢
      omega
    · by_cases z : e.row = 0
      · simp [z]
      · simp [(p.listed z).1]
    · cases h : [1,5,6,7,32,33].contains e.code
      · rfl
      · simp [p.named h]

/-- **The condition `resolvers`.** -/
theorem resolvers (machine : c.view.machine = .x86) (rows : ∀ e ∈ c.view.entries, Proper c s e) : c.resolvers = true := by
  unfold Case.resolvers
  refine List.all_eq_true.mpr fun e mem => ?_
  have p := rows e mem
  rw [machine]
  by_cases h : e.code = 37
  · obtain ⟨f,j,g,n,off,lt,lt',kind,at_,home⟩ := p.own h
    simp only [Bool.or_eq_true]
    refine .inr (HashSet.contains_ofList.trans ?_)
    simp only [List.contains_eq_mem,decide_eq_true_eq,List.mem_flatMap,List.mem_filterMap,List.mem_range]
    exact ⟨f,lt,j,lt',by simp [kind,at_,home]⟩
  · have := fun x => h ((request p.small).2.2.2.mp x)
    simp only [Bool.or_eq_true]
    exact .inl (by simpa using this)

/-- **The relocations name no other symbols** than those for which the tables have rows. -/
theorem named (rows : ∀ e ∈ c.view.entries, Proper c s e) : s.Named c := by
  intro e mem
  by_cases z : e.row = 0
  · exact .inl z
  · exact .inr ((rows e mem).listed z).2

#print axioms written
#print axioms resolvers
#print axioms named
end LoaderRows
