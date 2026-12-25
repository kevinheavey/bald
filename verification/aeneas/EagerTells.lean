import EagerList
import GroupLinks

/-! **`eager::collect` gives the tracker the list that `tracked_loads` asks for** (`GroupTells.Listed`), if the symbols of each named file say what
its object in the reference linker does. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_resolve_extract_types (ExtractionInput)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit ScanOrder)
open LinkResolve (Object Provides Place Due)
namespace EagerTells
open GroupNotes (Eager Kind Named)
open EagerRows (Names Said kindOf refers)
open EagerList (Static Rows visitOf inOrder)
open DrainRun (Archives hard)
open ScanVisits (Placed To rankOf startOf)
open SortBlocks (upto)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {T R : Type}

/-- The global symbols of a file. -/
def globals (obj : ObjectFile (σ := σ)) : List bald_elf_abi.Sym := obj.symbols.val.drop obj.first_global.val

/-- A file's symbols say what its object in the reference linker needs and defines. `num` numbers the names. -/
structure Speaks (names : Names R) (rename : R) (num : List Std.U8 → Nat) (obj : ObjectFile (σ := σ)) (p : Object) : Prop where
  asks : ∀ d ∈ hard p, ∃ s ∈ globals obj, kindOf s = .StrongReference ∧ ∀ n m, ObjectFile.sym_name (σ := σ) obj s = ok n → Named names rename n m → num m.val = d.ref.key
  strong : ∀ s ∈ globals obj, kindOf s = .StrongReference → ∀ n m, ObjectFile.sym_name (σ := σ) obj s = ok n → Named names rename n m → ∃ d ∈ hard p, d.ref.key = num m.val
  gives : ∀ s ∈ globals obj, refers (kindOf s) = false → ∀ n, ObjectFile.sym_name (σ := σ) obj s = ok n → Provides (num n.val) p

/-- The inputs of the scan are the named files and the members in `a`. -/
structure Named_ (ext : ExtractionInput (σ := σ) T) (names : Names R) (rename : R) (num : List Std.U8 → Nat) (a : Archives) (start reg : List Object) (files : List T) : Prop where
  size : files.length = a.base.order.rank.val.length
  object : ∀ (i : Nat) f obj, files[i]? = some f → ext.extraction_view f = ok (.Object obj) → ∃ p, a.file i = some p ∧ p ∈ reg ∧ p ∉ start ∧ Speaks names rename num obj p
  archived : ∀ (i : Nat) f x y z w u, files[i]? = some f → ext.extraction_view f = ok (.Summary x y z w u) → ∀ p, a.file i = some p → p ∉ reg
  within : ∀ i p, a.file i = some p → i < files.length
  all : ∀ p ∈ reg, p ∉ start → ∃ i, a.file i = some p
  one : ∀ i j p, a.file i = some p → a.file j = some p → i = j

theorem said_all {names : Names R} {rename : R} {obj : ObjectFile (σ := σ)} {v : Visit} {ss : List bald_elf_abi.Sym} {l : List Eager} (each : List.Forall₂ (Said (σ := σ) names rename obj v) ss l) :
    (∀ s ∈ ss, ∃ e ∈ l, Said (σ := σ) names rename obj v s e) ∧ ∀ e ∈ l, ∃ s ∈ ss, Said (σ := σ) names rename obj v s e := by
  induction each with
  | nil => exact ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
  | cons h _ ih =>
    refine ⟨fun s hs => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨e, he, w⟩ := ih.1 s hs; exact ⟨e, List.mem_cons_of_mem _ he, w⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨s, hs, w⟩ := ih.2 e he; exact ⟨s, List.mem_cons_of_mem _ hs, w⟩

theorem tale_exact {names : Names R} {rename : R} {num : List Std.U8 → Nat} {obj : ObjectFile (σ := σ)} {p : Object} (speaks : Speaks names rename num obj p) {v : Visit} {l : List Eager}
    (each : List.Forall₂ (Said (σ := σ) names rename obj v) (globals obj) l) : GroupTells.Tale num p (l.map (·.2)) := by
  obtain ⟨to_, from_⟩ := said_all each
  refine ⟨fun d hd => ?_, fun e he k => ?_, fun e he k => ?_⟩
  · obtain ⟨s, hs, strong, key⟩ := speaks.asks d hd
    obtain ⟨e, he, _, kind, n, called, m⟩ := to_ s hs
    rw [strong] at kind m
    exact ⟨e.2, List.mem_map_of_mem he, key n _ called m, kind⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨s, hs, _, kind, n, called, m⟩ := from_ x hx
    rw [← kind, k] at m
    exact speaks.strong s hs (kind.symm.trans k) n _ called m
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨s, hs, _, kind, n, called, m⟩ := from_ x hx
    have no : refers (kindOf s) = false := by rw [← kind]; rcases k with k | k | k <;> rw [k] <;> rfl
    rw [no] at m
    have m : x.2.1.bytes = n := m
    rw [m]
    exact speaks.gives s hs no n called

/-- Two inputs that the scan reads at one time stay in the order of the command. -/
theorem in_order (o : ScanOrder) (n : Nat) : (inOrder o n).Pairwise fun i j =>
    GroupNotes.place (visitOf o i) < GroupNotes.place (visitOf o j) ∨ (GroupNotes.place (visitOf o i) = GroupNotes.place (visitOf o j) ∧ i < j) := by
  refine List.pairwise_iff_forall_sublist.mpr fun {i j} s => ?_
  have le := List.pairwise_iff_forall_sublist.mp (SortBlocks.sorted (fun i => GroupNotes.place (visitOf o i)) (List.range n)) s
  rcases Nat.lt_or_eq_of_le le with lt | e
  · exact .inl lt
  refine .inr ⟨e, ?_⟩
  have s' := s.filter fun k => decide (GroupNotes.place (visitOf o k) = GroupNotes.place (visitOf o j))
  unfold inOrder at s'
  rw [SortBlocks.stable] at s'
  rw [List.filter_cons_of_pos (by simpa using e), List.filter_cons_of_pos (by simp), List.filter_nil] at s'
  exact List.pairwise_iff_forall_sublist.mp List.pairwise_lt_range (s'.trans List.filter_sublist)

theorem to_visit (o : ScanOrder) (i : Nat) : To o (visitOf o i) i := by
  constructor
  · show ((o.rank.val[i]?).getD 0#u32).val = ((o.rank.val[i]?).map (·.val)).getD 0
    cases o.rank.val[i]? <;> rfl
  · show ((o.start.val[i]?).getD 0#u32).val = ((o.start.val[i]?).map (·.val)).getD 0
    cases o.start.val[i]? <;> rfl

theorem not_before {o : ScanOrder} {size : Nat → Nat} {pl : Nat → Place} (placed : Placed o size pl) {i j : Nat} (hi : i < o.rank.val.length) (hj : j < o.rank.val.length)
    (h : GroupNotes.place (visitOf o i) < GroupNotes.place (visitOf o j) ∨ (GroupNotes.place (visitOf o i) = GroupNotes.place (visitOf o j) ∧ i < j)) : ¬(pl j).time.Lt (pl i).time := by
  have u := placed.unit i j hi hj
  have u' := placed.unit j i hj hi
  have s := placed.shelf i j hi hj
  have s' := placed.shelf j i hj hi
  have r := placed.row i j hi hj
  have vi := to_visit o i
  have vj := to_visit o j
  have pi : (visitOf o i).pass.val = 0 := rfl
  have pj : (visitOf o j).pass.val = 0 := rfl
  rw [← vi.1, ← vj.1] at u u' s s' r
  rw [← vi.2, ← vj.2] at s s' r
  have h1 : (visitOf o i).archive.val < 2^32 := by scalar_tac
  have h2 : (visitOf o j).archive.val < 2^32 := by scalar_tac
  unfold GroupNotes.place at h
  rw [pi, pj] at h
  simp only [Due.Lt, LinkResolve.Place.time]
  omega

/-- **The list that `eager::collect` makes has the symbols of the named files in the order of the command.** -/
theorem eager_listed {ext : ExtractionInput (σ := σ) T} {names : Names R} {rename : R} {num : List Std.U8 → Nat} {a : Archives} {start reg : List Object} {files : Slice T}
    (static : Static ext files.val) (named : Named_ ext names rename num a start reg files.val) {size : Nat → Nat} {pl : Nat → Place} {place : Object → Place}
    (placed : Placed a.base.order size pl) (file : ∀ i p, a.file i = some p → pl i = place p) {par} {E : alloc.vec.Vec Eager}
    (run : bald_resolve_group_growing.eager.collect ext names par files a.base.order none rename = ok E) :
    ∃ files' tale, GroupTells.Listed num a start reg place E files' (visitOf a.base.order) tale := by
  classical
  obtain ⟨of, rows, whole⟩ := EagerList.collect_exact static run
  let own (i : Nat) : Option Object := (a.file i).filter fun p => decide (p ∈ reg)
  have own_ {i p} (h : own i = some p) : a.file i = some p ∧ p ∈ reg := by simpa [own, Option.filter_eq_some_iff] using h
  let tale (p : Object) : List (bald_resolve_group_growing.EagerName × Kind) := if h : ∃ i, a.file i = some p then (of h.choose).map (·.2) else []
  have tells {i p} (h : a.file i = some p) : tale p = (of i).map (·.2) := by
    have ex : ∃ i, a.file i = some p := ⟨i, h⟩
    show (if h : ∃ i, a.file i = some p then (of h.choose).map (·.2) else []) = _
    rw [dite_eq_left ex, named.one _ _ p ex.choose_spec h]
  have row {i p} (h : a.file i = some p) (mine : p ∈ reg) : p ∉ start ∧ ∃ obj, Speaks names rename num obj p ∧ List.Forall₂ (Said (σ := σ) names rename obj (visitOf a.base.order i)) (globals obj) (of i) := by
    have hf := List.getElem?_eq_getElem (named.within i p h)
    rcases rows i _ hf with ⟨obj, view, each⟩ | ⟨⟨x, y, z, w, view⟩, _⟩
    · obtain ⟨p', hp, _, new, speaks⟩ := named.object i _ obj hf view
      cases Option.some.inj (hp.symm.trans h)
      exact ⟨new, obj, speaks, each⟩
    · exact (named.archived i _ _ _ _ _ _ hf view p h mine).elim
  have mem {f : Nat × Object} (hf : f ∈ (inOrder a.base.order files.val.length).filterMap fun i => (own i).map (i, ·)) : a.file f.1 = some f.2 ∧ f.2 ∈ reg := by
    obtain ⟨i, _, h⟩ := List.mem_filterMap.mp hf
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    exact own_ hp
  refine ⟨(inOrder a.base.order files.val.length).filterMap fun i => (own i).map (i, ·), tale, ?_, fun f hf => ⟨(mem hf).1, (mem hf).2, (row (mem hf).1 (mem hf).2).1⟩, fun p hp new => ?_, ?_, fun f _ => ⟨to_visit _ _, rfl⟩, fun f hf => ?_⟩
  · rw [whole]
    have sub : ∀ i ∈ inOrder a.base.order files.val.length, i < files.val.length := fun i hi => List.mem_range.mp ((List.mergeSort_perm _ _).mem_iff.mp hi)
    generalize inOrder a.base.order files.val.length = is at sub
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, ih fun j hj => sub j (List.mem_cons_of_mem _ hj)]
      cases h : own i with
      | none =>
        rw [List.filterMap_cons_none (by rw [h]; rfl)]
        rcases rows i _ (List.getElem?_eq_getElem (sub i List.mem_cons_self)) with ⟨obj, view, _⟩ | ⟨_, none_⟩
        · obtain ⟨p, hp, mine, _⟩ := named.object i _ obj (List.getElem?_eq_getElem (sub i List.mem_cons_self)) view
          have : own i = some p := by simp [own, hp, mine]
          cases h.symm.trans this
        · rw [none_, List.nil_append]
      | some p =>
        rw [List.filterMap_cons_some (b := (i, p)) (by rw [h]; rfl), List.flatMap_cons]
        congr 1
        show of i = (tale p).map fun e => (visitOf a.base.order i, e)
        rw [tells (own_ h).1, List.map_map]
        obtain ⟨_, obj, _, each⟩ := row (own_ h).1 (own_ h).2
        refine (List.map_id _).symm.trans (List.map_congr_left fun e he => ?_)
        obtain ⟨s, _, v, _⟩ := (said_all each).2 e he
        show e = (visitOf a.base.order i, e.2)
        rw [← v]
  · obtain ⟨i, h⟩ := named.all p hp new
    exact ⟨i, List.mem_filterMap.mpr ⟨i, (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_range.mpr (named.within i p h)), by
      have : own i = some p := by simp [own, h, hp]
      rw [this]; rfl⟩⟩
  · rw [List.pairwise_filterMap]
    refine (in_order _ _).imp fun {i j} h x hx y hy => ?_
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hy
    refine ⟨fun e => ?_, ?_⟩
    · have e : p = q := e
      subst e
      cases named.one _ _ _ (own_ hp).1 (own_ hq).1
      omega
    · show ¬(place q).time.Lt (place p).time
      rw [← file _ _ (own_ hp).1, ← file _ _ (own_ hq).1]
      exact not_before placed (named.size ▸ named.within _ _ (own_ hp).1) (named.size ▸ named.within _ _ (own_ hq).1) h
  · obtain ⟨_, obj, speaks, each⟩ := row (mem hf).1 (mem hf).2
    rw [tells (mem hf).1]
    exact tale_exact speaks each
#print axioms eager_listed
end EagerTells
