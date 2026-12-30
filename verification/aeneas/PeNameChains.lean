import PeSectionGc
import PartialLoop

/-! Chains of names, each of which stands for the next. `end` follows one and keeps the ends of all names that it passes, and `Ends::follow` does
that for all aliases once a chain is long. Both give the end of the chain, or `cyclic` if it has none.

A name that `end` finds in its table is right there, or it comes up twice in this chain, which then leads to itself. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc bald_pe_gc_bindings
open PartialLoop (bound pushed)
namespace PeNameChains
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {K E : Type}

/-- The name leads to this end, by so many others. -/
inductive Leads (f : K → Result (core.result.Result K E)) : Nat → K → E → Prop
  | stop {k e} (last : f k = ok (.Err e)) : Leads f 0 k e
  | go {i k m e} (next : f k = ok (.Ok m)) (rest : Leads f i m e) : Leads f (i+1) k e

/-- One name leads to the other. -/
inductive Reach (f : K → Result (core.result.Result K E)) : K → K → Prop
  | one {a b} (next : f a = ok (.Ok b)) : Reach f a b
  | more {a b c} (next : f a = ok (.Ok b)) (rest : Reach f b c) : Reach f a c

/-- What a chain has to give: its end, or `cyclic` if it runs into a name that leads to itself. -/
def Right (f : K → Result (core.result.Result K E)) (cyclic : E) (k : K) (e : E) : Prop :=
  (∃ i, Leads f i k e) ∨ e = cyclic ∧ ∃ c, (k = c ∨ Reach f k c) ∧ Reach f c c

variable {f : K → Result (core.result.Result K E)} {cyclic : E}

omit [Foreign σ] [Calls σ] in
theorem Reach.snoc {a b c : K} (h : Reach f a b) (next : f b = ok (.Ok c)) : Reach f a c := by
  induction h with
  | one first => exact .more first (.one next)
  | more first _ ih => exact .more first (ih next)

omit [Foreign σ] [Calls σ] in
theorem Reach.trans {a b c : K} (h : Reach f a b) (h' : Reach f b c) : Reach f a c := by
  induction h with
  | one next => exact .more next h'
  | more next _ ih => exact .more next (ih h')

omit [Foreign σ] [Calls σ] in
theorem Reach.leads {a b : K} (h : Reach f a b) {i : Nat} {e : E} (leads : Leads f i b e) : ∃ j, Leads f j a e := by
  induction h with
  | one next => exact ⟨_, .go next leads⟩
  | more next _ ih => obtain ⟨j, h⟩ := ih leads; exact ⟨_, .go next h⟩

omit [Foreign σ] [Calls σ] in
theorem Reach.right {a b : K} (h : Reach f a b) {e : E} (right : Right f cyclic b e) : Right f cyclic a e := by
  rcases right with ⟨i, leads⟩ | ⟨rfl, c, to_, again⟩
  · exact .inl (h.leads leads)
  · exact .inr ⟨rfl, c, .inr (to_.elim (fun e => e ▸ h) (h.trans ·)), again⟩

omit [Foreign σ] [Calls σ] in
theorem Leads.unique {i j : Nat} {k : K} {e e' : E} (h : Leads f i k e) (h' : Leads f j k e') : i = j ∧ e = e' := by
  induction h generalizing j with
  | stop last => cases h' with
    | stop last' => cases ok_injective (last.symm.trans last'); exact ⟨rfl, rfl⟩
    | go next => cases ok_injective (last.symm.trans next)
  | go next _ ih => cases h' with
    | stop last => cases ok_injective (next.symm.trans last)
    | go next' rest => cases ok_injective (next.symm.trans next'); obtain ⟨rfl, rfl⟩ := ih rest; exact ⟨rfl, rfl⟩

omit [Foreign σ] [Calls σ] in
/-- The end of one name is that of the other, which is closer to it. -/
theorem Reach.back {a b : K} (h : Reach f a b) {i : Nat} {e : E} (leads : Leads f i a e) : ∃ j < i, Leads f j b e := by
  induction h generalizing i with
  | one next => cases leads with
    | stop last => cases ok_injective (next.symm.trans last)
    | go next' rest => cases ok_injective (next.symm.trans next'); exact ⟨_, Nat.lt_succ_self _, rest⟩
  | more next _ ih => cases leads with
    | stop last => cases ok_injective (next.symm.trans last)
    | go next' rest => cases ok_injective (next.symm.trans next'); obtain ⟨j, lt, h⟩ := ih rest; exact ⟨j, by omega, h⟩

omit [Foreign σ] [Calls σ] in
/-- What a chain gives is its only end. One that runs into a cycle has none. -/
theorem Right.only {k : K} {e e' : E} (h : Right f cyclic k e) {i : Nat} (leads : Leads f i k e') : e' = e := by
  rcases h with ⟨j, h⟩ | ⟨_, c, to_, again⟩
  · exact (leads.unique h).2
  · obtain ⟨j, h⟩ : ∃ j, Leads f j c e' := to_.elim (fun e => ⟨i, e ▸ leads⟩) fun to_ => (to_.back leads).imp fun _ h => h.2
    obtain ⟨k, lt, h'⟩ := again.back h
    have := (h.unique h').1
    omega

/-! ## Maps -/

abbrev Map := std.collections.hash.map.HashMap

/-- The comparison is that of Lean. -/
def Lawful (eq : core.cmp.Eq K) : Prop := ∀ a b r, eq.partialEqInst.eq a b = ok r → (r = true ↔ a = b)

omit [Foreign σ] [Calls σ] in
/-- What a map has for a key is one of its entries. -/
theorem got {Q : Type} {borrow : core.borrow.Borrow Q K} {eq : core.cmp.Eq K} (key : Q → K) (same : ∀ q k, borrow.borrow q = ok k → k = key q) (lawful : Lawful eq) {m : Map Q E} {k : K} {v : E}
    (run : std.collections.hash.map.HashMap.get borrow eq m k = ok (some v)) : ∃ q, (q, v) ∈ m.entries ∧ key q = k := by
  obtain ⟨entries⟩ := m
  change std.collections.hash.map.search borrow eq k entries = _ at run
  induction entries with
  | nil => simp [std.collections.hash.map.search] at run
  | cons p entries ih =>
    obtain ⟨q, w⟩ := p
    unfold std.collections.hash.map.search at run
    obtain ⟨k', hk, run⟩ := bound run
    obtain ⟨b, hb, run⟩ := bound run
    cases b with
    | true =>
      cases ok_injective run
      exact ⟨q, by simp, by rw [← same _ _ hk]; exact ((lawful _ _ _ hb).mp rfl).symm⟩
    | false =>
      obtain ⟨q', mem, is⟩ := ih run
      exact ⟨q', List.mem_cons_of_mem _ mem, is⟩

omit [Foreign σ] in
/-- After `insert` a map has the new entry and the others with other keys. -/
theorem put {eq : core.cmp.Eq K} (lawful : Lawful eq) {hash : core.hash.Hash K} {S H : Type} {hasher : core.hash.BuildHasher S H} {m m' : Map K E} {k : K} {v : E} {old}
    (run : std.collections.hash.map.HashMap.insert eq hash hasher m k v = ok (old, m')) :
    ∀ p ∈ m'.entries, p = (k, v) ∨ p ∈ m.entries ∧ p.1 ≠ k := by
  unfold std.collections.hash.map.HashMap.insert at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨es, folded, run⟩ := bound run
  cases ok_injective run
  have kept : ∀ (l : List (K × E)) es, l.foldrM (fun (e : K × E) (es : List (K × E)) => do let b ← eq.partialEqInst.eq k e.1; ok (if b then es else e :: es)) [] = ok es →
      ∀ p ∈ es, p ∈ l ∧ p.1 ≠ k := by
    intro l
    induction l with
    | nil => intro es h; cases ok_injective h; simp
    | cons a l ih =>
      intro es h p mem
      rw [List.foldrM_cons] at h
      obtain ⟨es', h', h⟩ := bound h
      obtain ⟨b, hb, h⟩ := bound h
      cases ok_injective h
      cases b with
      | true => exact ⟨List.mem_cons_of_mem _ (ih _ h' p mem).1, (ih _ h' p mem).2⟩
      | false =>
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨by simp, fun e => by simpa using (lawful _ _ _ hb).mpr e.symm⟩
        · exact ⟨List.mem_cons_of_mem _ (ih _ h' p mem).1, (ih _ h' p mem).2⟩
  intro p mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl rfl
  · exact .inr (kept _ _ folded p mem)

omit [Foreign σ] in
/-- The same after `extend`, whose pairs are those of `xs`. -/
theorem puts {J : Type} {eq : core.cmp.Eq K} (lawful : Lawful eq) {hash : core.hash.Hash K} {S H : Type} {hasher : core.hash.BuildHasher S H}
    {it : core.iter.traits.iterator.Iterator J (K × E)} {i : J} {xs : List (K × E)} (yields : it.Yields i xs) {m m' : Map K E}
    (run : std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend eq hash hasher (core.iter.traits.collect.IntoIterator.Blanket it)
      m i = ok m') : ∀ p ∈ m'.entries, p ∈ xs ∨ p ∈ m.entries ∧ ∀ x ∈ xs, p.1 ≠ x.1 := by
  unfold std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend at run
  obtain ⟨_, start, run⟩ := bound run
  cases ok_injective start
  refine PartialLoop.returns (fun x : J × Map K E => ∃ did rest, xs = did ++ rest ∧ it.Yields x.1 rest ∧
      ∀ p ∈ x.2.entries, p ∈ did ∨ p ∈ m.entries ∧ ∀ x ∈ did, p.1 ≠ x.1)
    (fun m' : Map K E => ∀ p ∈ m'.entries, p ∈ xs ∨ p ∈ m.entries ∧ ∀ x ∈ xs, p.1 ≠ x.1) ?_ ⟨[], xs, rfl, yields, fun p mem => .inr ⟨mem, by simp⟩⟩ run
  rintro ⟨i, m1⟩ r ⟨did, rest, rfl, yields, sofar⟩ turn
  dsimp only at yields sofar turn
  obtain ⟨⟨o, i'⟩, next, turn⟩ := bound turn
  cases yields with
  | nil stop =>
    cases ok_injective (stop.symm.trans next)
    cases ok_injective turn
    simpa using sofar
  | @cons _ _ x rest one tail =>
    cases ok_injective (one.symm.trans next)
    obtain ⟨⟨_, m2⟩, ins, turn⟩ := bound turn
    cases ok_injective turn
    refine ⟨did ++ [x], rest, by simp, tail, fun p mem => ?_⟩
    rcases put lawful ins p mem with rfl | ⟨mem, other⟩
    · exact .inl (by simp)
    · rcases sofar p mem with h | ⟨h, others⟩
      · exact .inl (List.mem_append_left _ h)
      · refine .inr ⟨h, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact others y hy
        · rw [List.mem_singleton.mp hy]; exact other

/-! ## The end of one chain -/

/-- **`end` finds the end of a chain,** and all ends that it keeps are right. -/
theorem chain_end {T : Type} {copy : core.marker.Copy K} {copy' : core.marker.Copy E} {eq : core.cmp.Eq K} (lawful : Lawful eq) {hash : core.hash.Hash K}
    {inst : core.ops.function.Fn T K (core.result.Result K E)} {step : T} {ends ends' : Map K E} {k : K} {e : E}
    (before : ∀ p ∈ ends.entries, Right (inst.call step) cyclic p.1 p.2)
    (run : bald_pe_names.chains.end copy eq hash copy' inst ends k cyclic step = ok (e, ends')) :
    Right (inst.call step) cyclic k e ∧ ∀ p ∈ ends'.entries, Right (inst.call step) cyclic p.1 p.2 := by
  unfold bald_pe_names.chains.end at run
  obtain ⟨⟨ends1, path, e1⟩, first, run⟩ := bound run
  obtain ⟨it, start, run⟩ := bound run
  cases ok_injective start
  obtain ⟨it, start, run⟩ := bound run
  cases ok_injective start
  obtain ⟨ends2, second, run⟩ := bound run
  cases ok_injective run
  unfold bald_pe_names.chains.end_loop at first
  have found : Right (inst.call step) cyclic k e ∧ (∀ a ∈ path.val, Right (inst.call step) cyclic a e) ∧
      ∀ p ∈ ends1.entries, Right (inst.call step) cyclic p.1 p.2 ∨ p.1 ∈ path.val := by
    refine PartialLoop.returns (fun x : K × Map K E × alloc.vec.Vec K => (x.1 = k ∨ Reach (inst.call step) k x.1) ∧ (∀ a ∈ x.2.2.val, Reach (inst.call step) a x.1) ∧
        ∀ p ∈ x.2.1.entries, Right (inst.call step) cyclic p.1 p.2 ∨ p.1 ∈ x.2.2.val ∧ p.2 = cyclic)
      (fun y : Map K E × alloc.vec.Vec K × E => Right (inst.call step) cyclic k y.2.2 ∧ (∀ a ∈ y.2.1.val, Right (inst.call step) cyclic a y.2.2) ∧
        ∀ p ∈ y.1.entries, Right (inst.call step) cyclic p.1 p.2 ∨ p.1 ∈ y.2.1.val) ?_ ⟨.inl rfl, by simp, fun p mem => .inl (before p mem)⟩ first
    rintro ⟨a, m, done⟩ r ⟨here, passed, right⟩ turn
    dsimp only at here passed right turn
    have start {v : E} (h : Right (inst.call step) cyclic a v) : Right (inst.call step) cyclic k v := here.elim (fun e => e ▸ h) (·.right h)
    unfold bald_pe_names.chains.end_loop.body at turn
    obtain ⟨o, look, turn⟩ := bound turn
    cases o with
    | some v =>
      cases ok_injective turn
      obtain ⟨q, mem, rfl⟩ := got id (fun _ _ h => (ok_injective h).symm) lawful look
      have now : Right (inst.call step) cyclic q v := by
        rcases right _ mem with h | ⟨again, rfl⟩
        · exact h
        · exact (.inr ⟨rfl, q, .inl rfl, passed q again⟩)
      exact ⟨start now, fun b hb => (passed b hb).right now, fun p mem => (right p mem).imp_right (·.1)⟩
    | none =>
      obtain ⟨⟨_, m1⟩, ins, turn⟩ := bound turn
      obtain ⟨done1, push, turn⟩ := bound turn
      have push := pushed _ push
      obtain ⟨r1, next, turn⟩ := bound turn
      have entries : ∀ p ∈ m1.entries, Right (inst.call step) cyclic p.1 p.2 ∨ p.1 ∈ done1.val ∧ p.2 = cyclic := by
        intro p mem
        rw [push]
        rcases put lawful ins p mem with rfl | ⟨mem, _⟩
        · exact .inr ⟨by simp, rfl⟩
        · exact (right p mem).imp_right fun h => ⟨List.mem_append_left _ h.1, h.2⟩
      cases r1 with
      | Ok b =>
        cases ok_injective turn
        refine ⟨.inr (here.elim (fun e => .one (e ▸ next)) (·.snoc next)), fun c mem => ?_, entries⟩
        rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact (passed c mem).snoc next
        · rw [List.mem_singleton.mp mem]; exact .one next
      | Err v =>
        cases ok_injective turn
        have now : Right (inst.call step) cyclic a v := .inl ⟨0, .stop next⟩
        refine ⟨start now, fun c mem => ?_, fun p mem => (entries p mem).imp_right (·.1)⟩
        rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact (passed c mem).right now
        · rw [List.mem_singleton.mp mem]; exact now
  obtain ⟨at_, passed, right⟩ := found
  refine ⟨at_, ?_⟩
  intro p mem
  rcases puts lawful ((core.iter.traits.iterator.Iterator.Yields.ofVec path).map _ _ (fun x => (x, e)) (fun x _ => rfl)) second p mem with h | ⟨h, others⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact passed a ha
  · exact (right p h).elim id fun h => absurd rfl (others (p.1, e) (List.mem_map.mpr ⟨_, h, rfl⟩))

/-! ## Long chains -/

abbrev Bytes := Slice Std.U8

omit [Foreign σ] [Calls σ] in
theorem bytes_lawful : Lawful (Slice.Insts.CoreCmpEq core.cmp.EqU8) := by
  intro a b r run
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok r at run
  rw [core.slice.cmp.PartialEqSlice.eq_u8] at run
  cases ok_injective run
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    exact (Slice.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h)
  · rintro rfl; rfl

/-- **`follow` finds the end of a chain,** also of a long one, whose names it looks up in what `end` kept for all aliases. Any aliases will do: a
name that is none of them is followed step by step. -/
theorem chain_follow {I T A : Type} {copy : core.marker.Copy E} {names : core.iter.traits.iterator.Iterator I Bytes}
    {inst : core.ops.function.Fn T Bytes (core.result.Result Bytes E)} {aliases : core.ops.function.FnOnce A Unit I} {self : bald_pe_names.chains.Ends E}
    {k : Bytes} {step : T} {a : A} {e : E} (run : bald_pe_names.chains.Ends.follow copy names inst aliases self k cyclic step a = ok e) :
    Right (inst.call step) cyclic k e := by
  unfold bald_pe_names.chains.Ends.follow at run
  obtain ⟨⟨t, b⟩, loops, last⟩ := bound run
  have last : t = e := by cases b <;> exact ok_injective last
  subst last
  unfold bald_pe_names.chains.Ends.follow_loop0 at loops
  refine PartialLoop.returns (fun x : core.ops.range.Range Std.Usize × Bytes => x.2 = k ∨ Reach (inst.call step) k x.2)
    (fun y : E × Bool => Right (inst.call step) cyclic k y.1) ?_ (.inl rfl) loops
  rintro ⟨it, n⟩ r here turn
  dsimp only at here
  have start {v : E} (h : Right (inst.call step) cyclic n v) : Right (inst.call step) cyclic k v := here.elim (fun e => e ▸ h) (·.right h)
  unfold bald_pe_names.chains.Ends.follow_loop0.body at turn
  obtain ⟨⟨o, it'⟩, _, turn⟩ := bound turn
  cases o with
  | some _ =>
    obtain ⟨r1, next, turn⟩ := bound turn
    cases r1 with
    | Ok b => cases ok_injective turn; exact .inr (here.elim (fun e => .one (e ▸ next)) (·.snoc next))
    | Err v => cases ok_injective turn; exact start (.inl ⟨0, .stop next⟩)
  | none =>
    obtain ⟨kept, made, turn⟩ := bound turn
    obtain ⟨v, long, turn⟩ := bound turn
    cases ok_injective turn
    have right : ∀ p ∈ kept.entries, Right (inst.call step) cyclic p.1 p.2 := by
      unfold bald_par.Once.get_or_init at made
      dsimp only at made
      obtain ⟨ends, new, made⟩ := bound made
      cases ok_injective new
      obtain ⟨iter, _, made⟩ := bound made
      obtain ⟨ends1, all, made⟩ := bound made
      obtain ⟨iter1, order, made⟩ := bound made
      cases ok_injective order
      have all : ∀ p ∈ ends1.entries, Right (inst.call step) cyclic p.1 p.2 := by
        refine PartialLoop.returns (fun x : I × Map Bytes E => ∀ p ∈ x.2.entries, Right (inst.call step) cyclic p.1 p.2)
          (fun m : Map Bytes E => ∀ p ∈ m.entries, Right (inst.call step) cyclic p.1 p.2) ?_ (by simp) all
        rintro ⟨i, m⟩ r right turn
        obtain ⟨⟨o, i'⟩, _, turn⟩ := bound turn
        cases o with
        | none => cases ok_injective turn; exact right
        | some n =>
          obtain ⟨⟨_, m'⟩, one, turn⟩ := bound turn
          cases ok_injective turn
          exact (chain_end (copy := Shared0T.Insts.CoreMarkerCopy _) (copy' := copy) (fun a b r => bytes_lawful a b r) right one).2
      refine PartialLoop.returns (fun x : List (Bytes × E) × Map Bytes E => ∀ p, p ∈ x.1 ∨ p ∈ x.2.entries → Right (inst.call step) cyclic p.1 p.2)
        (fun m : Map Bytes E => ∀ p ∈ m.entries, Right (inst.call step) cyclic p.1 p.2) ?_
        (fun p mem => mem.elim (fun h => all p ((core.slice.Slice.ties _).property.mem_iff.mp h)) (by simp)) made
      rintro ⟨l, m⟩ r right turn
      obtain ⟨⟨o, l'⟩, next, turn⟩ := bound turn
      cases ok_injective next
      cases l with
      | nil => cases ok_injective turn; exact fun p mem => right p (.inr mem)
      | cons q l =>
        obtain ⟨n, v⟩ := q
        obtain ⟨n', same, turn⟩ := bound turn
        cases ok_injective same
        obtain ⟨⟨_, m'⟩, ins, turn⟩ := bound turn
        cases ok_injective turn
        intro p mem
        rcases mem with mem | mem
        · exact right p (.inl (List.mem_cons_of_mem _ mem))
        · rcases put (fun a b r => bytes_lawful a b r) ins p mem with rfl | ⟨mem, _⟩
          · exact right _ (.inl (by simp))
          · exact right p (.inr mem)
    unfold bald_pe_names.chains.Ends.follow_loop0_loop0 at long
    refine PartialLoop.returns (fun m : Bytes => m = k ∨ Reach (inst.call step) k m) (fun v : E => Right (inst.call step) cyclic k v) ?_ here long
    intro m r here turn
    have start {v : E} (h : Right (inst.call step) cyclic m v) : Right (inst.call step) cyclic k v := here.elim (fun e => e ▸ h) (·.right h)
    unfold bald_pe_names.chains.Ends.follow_loop0_loop0.body at turn
    obtain ⟨o, look, turn⟩ := bound turn
    cases o with
    | some v =>
      cases ok_injective turn
      obtain ⟨q, mem, rfl⟩ := got id (fun _ _ h => (ok_injective h).symm) bytes_lawful look
      exact start (right _ mem)
    | none =>
      obtain ⟨r1, next, turn⟩ := bound turn
      cases r1 with
      | Ok b => cases ok_injective turn; exact .inr (here.elim (fun e => .one (e ▸ next)) (·.snoc next))
      | Err v => cases ok_injective turn; exact start (.inl ⟨0, .stop next⟩)

#print axioms chain_end
#print axioms chain_follow
end PeNameChains
