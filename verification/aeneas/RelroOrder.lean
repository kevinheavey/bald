import OrderStage
import RelroPlace

/-! GNU ld's order without a script puts what RELRO protects before other writable sections. For a writable section the first
part of the key is its rank, or the rank of `.bss`, so each section only needs a rank that fits its protection. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order
open bald_layout_merge_types (OutputSection OutputSectionId)
namespace RelroOrder
open SectionKeys
variable {σ : Type} [Foreign σ]
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false

/-- No name that GNU ld gives another place in x86-64 links. -/
structure Named (s : OutputSection) : Prop where
  rank : s.rank.val ≤ 100
  parts : bald_layout_default_names.plt_parts s.name = ok none
  foreign : s.rank.val = 34 → bald_layout_default_names.foreign_table s.name 62#u16 = ok false

/-- Zero-filled sections that GNU ld's script does not name follow `.bss`. -/
def orphan (s : OutputSection) : Prop := gnu_nobits_orphan s = ok true

open Classical in
/-- The first part of the key. -/
noncomputable def place (s : OutputSection) : Nat := if orphan s then 160 else s.rank.val * 4

theorem small {n : Slice Std.U8} {r : Std.U32} (low : r.val ≤ 100) (parts : bald_layout_default_names.plt_parts n = ok none)
    (foreign : r.val = 34 → bald_layout_default_names.foreign_table n 62#u16 = ok false) :
    ∃ v, bald_layout_default_names.small_rank n 62#u16 false r = ok v ∧ v.val = r.val * 4 := by
  obtain ⟨v,run,is⟩ := Straight.result (U32.mul_spec (x := r) (y := 4#u32) (by scalar_tac))
  refine ⟨v,?_,by simpa using is⟩
  unfold bald_layout_default_names.small_rank
  simp only [Bool.false_eq_true,↓reduceIte,run,wraps is,lift,bind_ok]
  split
  · rename_i h; exact absurd h (by decide)
  split
  · rename_i h; exact absurd h (by decide)
  · simp only [parts,bind_ok]
    by_cases e : r = 34#u32
    · simp [e,foreign (by rw [e]; rfl)]
    · simp [e]
  · rename_i h; exact absurd h (by decide)
  · rename_i h _; exact absurd rfl h

theorem key_place (total : Total σ) (s : OutputSection) (n : Named s) (writes : s.flags &&& 1#u64 ≠ 0#u64) :
    ∃ k, key_for false s 62#u16 = ok k ∧ k.1.val = place s := by
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  have mask' : (2#u64 ||| 1024#u64 : Std.U64) = 1026#u64 := by decide
  have no : ¬ s.flags &&& 3#u64 = 2#u64 := fun h => writes (by
    have low : ∀ m : Std.U64, 3#u64 &&& m = m → s.flags &&& m = 2#u64 &&& m := fun m e => by
      rw [← h]; rw [UScalar.eq_equiv_bv_eq] at e ⊢
      show s.flags.bv &&& m.bv = (s.flags.bv &&& 3#64) &&& m.bv
      rw [BitVec.and_assoc]; exact congrArg (s.flags.bv &&& ·) e.symm
    rw [low 1#u64 (by decide)]; decide)
  have other : ¬ (62#u16 = bald_elf_types.EM_AARCH64) := by simp only [global_simps]; decide
  have cast_ : (core.convert.num.FromU32U16.from s.rank).val = s.rank.val := by simp
  obtain ⟨t,tie⟩ := gnu_tie_total total s (core.convert.num.FromU32U16.from s.rank)
  obtain ⟨b,named⟩ := ScriptNames.total s.name
  have orph : ∃ o, gnu_nobits_orphan s = ok o := by
    unfold gnu_nobits_orphan
    simp only [alloc_flag,tls_flag,lift,bind_ok,mask',named]
    split <;> (try split) <;> exact ⟨_,rfl⟩
  obtain ⟨o,orph⟩ := orph
  unfold place orphan key_for key
  simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte,ite_eq_right no,ite_eq_right other]
  cases o with
  | true =>
    obtain ⟨w,run,is⟩ := small (n := s.name) (r := 40#u32) (by decide) n.parts (fun h => absurd h (by decide))
    refine ⟨_,by simp only [↓reduceIte,bind_ok,uncurry,run]; rfl,?_⟩
    rw [is,ite_eq_left orph]; rfl
  | false =>
    obtain ⟨w,run,is⟩ := small (n := s.name) (r := core.convert.num.FromU32U16.from s.rank) (by rw [cast_]; exact n.rank) n.parts
      (fun h => n.foreign (by rw [← cast_]; exact h))
    refine ⟨_,by simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,run]; rfl,?_⟩
    rw [is,cast_,ite_eq_right (by rw [orph]; simp)]

/-- The order of writable sections follows `place`. -/
theorem sorted (total : Total σ) (secs : Slice OutputSection) (order out : Slice OutputSectionId)
    (ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ Ranked s ∧ Sound s ∧ Usual s)
    (named : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 ≠ 0#u64 → Named s)
    (run : sort false secs order none 62#u16 = ok out) :
    out.val.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
      s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 → place s ≤ place t := by
  obtain ⟨key,out',is,go,eq⟩ := SectionOrder.keyed_some (K := Key)
    (sort.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32BoolU8 false)
    (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8) ((secs,62#u16) : Slice OutputSection × Std.U16) order num
    (fun i k => ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 ≠ 0#u64 → k.1.val = place s) (fun i h => by
      obtain ⟨s,hs,r,o,u⟩ := ready i h
      obtain ⟨j,isJ,seek⟩ := SectionOrder.at_index secs i s hs
      obtain ⟨k,run,m⟩ : ∃ k, key_for false s 62#u16 = ok k ∧ (s.flags &&& 1#u64 ≠ 0#u64 → k.1.val = place s) := by
        by_cases w : s.flags &&& 1#u64 = 0#u64
        · obtain ⟨k,run,-⟩ := gnu_key total s r o u
          exact ⟨k,run,fun h => absurd w h⟩
        · obtain ⟨k,run,m⟩ := key_place total s (named i h s hs w) w
          exact ⟨k,run,fun _ => m⟩
      refine ⟨k,?_,fun s' h' => by rw [hs] at h'; cases h'; exact m⟩
      exact (Straight.pass isJ _).trans ((Straight.pass seek _).trans ((Straight.pass run _).trans rfl))) num_cmp
  obtain rfl : out' = out := by simpa using go.symm.trans run
  rw [eq]
  have by_ := List.pairwise_mergeSort (le := fun a b => decide (num (key a) ≤ num (key b)))
    (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) order.val
  have mem : ∀ a ∈ order.val.mergeSort fun a b => decide (num (key a) ≤ num (key b)), a ∈ order.val := fun a h => (List.mergeSort_perm _ _).subset h
  refine by_.imp_of_mem fun {a b} ma mb le s t hs ht ws wt => ?_
  rw [← is a (mem a ma) s hs ws,← is b (mem b mb) t ht wt]
  simp only [decide_eq_true_eq] at le
  have x : (key a).2.2.val < 256 := by scalar_tac
  have y : (key b).2.2.val < 256 := by scalar_tac
  have z : (key a).2.1.toNat ≤ 1 := by cases (key a).2.1 <;> decide
  have z' : (key b).2.1.toNat ≤ 1 := by cases (key b).2.1 <;> decide
  unfold num at le
  omega

#print axioms sorted

open LoadStage OrderStage in
/-- The rank fits the protection. The driver gives `.igot` and foreign `.toc` a rank of their own for this. -/
structure Fits (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits)
    (s : Step.Section) : Prop where
  kept : (rules.relro && (T s).relro) = true → place (OrderStage.sorted s) ≤ 140
  lazy : (T s).lazy = true → place (OrderStage.sorted s) = 140
  free : s.flags &&& 1#u64 ≠ 0#u64 → LoadPlace.overlay s = false → ¬LoadPlace.Guarded rules (T s) → 144 ≤ place (OrderStage.sorted s)

open LoadStage OrderStage in
/-- The clause `before` of `RelroPlace.Ahead`. At most one section has the rank of `.got.plt`. -/
theorem before {rules : bald_layout_builtin_step.plain.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    {secs : Slice OutputSection} {order : List OutputSectionId} {ss : List Step.Section}
    (row : order.map (fun i => secs.val[i.val]?) = ss.map fun s => some (OrderStage.sorted s))
    (pairs : order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
      s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 → place s ≤ place t)
    (fits : ∀ s ∈ ss, Fits rules T s) (one : ss.Pairwise fun s t => place (OrderStage.sorted s) = 140 → place (OrderStage.sorted t) ≠ 140)
    (writes : ∀ s ∈ ss, loaded s → LoadPlace.Guarded rules (T s) → s.flags &&& 1#u64 ≠ 0#u64) {i j : Nat} {s t : Step.Section} (lt : i < j)
    (hs : ss[i]? = some s) (ht : ss[j]? = some t) (lives : loaded t) (own : LoadPlace.overlay s = false) (w : s.flags &&& 1#u64 ≠ 0#u64)
    (guard : LoadPlace.Guarded rules (T t)) : (rules.relro && (T s).relro) = true := by
  have at_ {k : Nat} {s : Step.Section} (h : ss[k]? = some s) : ∃ i, order[k]? = some i ∧ secs.val[i.val]? = some (OrderStage.sorted s) := by
    have e := congrArg (·[k]?) row
    simp only [List.getElem?_map,h,Option.map_some] at e
    cases o : order[k]? with
    | none => rw [o] at e; cases e
    | some i => rw [o] at e; exact ⟨i,rfl,Option.some.inj e⟩
  have pair {α : Type} {R : α → α → Prop} {l : List α} (p : l.Pairwise R) {a b} (ha : l[i]? = some a) (hb : l[j]? = some b) : R a b := by
    obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact List.pairwise_iff_getElem.mp p i j x y lt
  obtain ⟨a,ha,is⟩ := at_ hs
  obtain ⟨b,hb,it⟩ := at_ ht
  have ms := List.mem_of_getElem? hs
  have mt := List.mem_of_getElem? ht
  have le := pair pairs ha hb _ _ is it w (writes t mt lives guard)
  by_contra no
  have low : place (OrderStage.sorted t) ≤ 140 := by
    rcases guard with g|g
    · exact (fits t mt).kept g
    · exact ((fits t mt).lazy g).le
  by_cases z : (T s).lazy = true
  · have here := (fits s ms).lazy z
    exact pair one hs ht here (by omega)
  · have := (fits s ms).free w own (fun h => h.elim no z)
    omega

#print axioms before
end RelroOrder
