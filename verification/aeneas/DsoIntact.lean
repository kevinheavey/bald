import DsoFields
import DsoIdentity
import Mathlib.Data.List.Dedup

/-! What the claim asks of a library, in the terms of the proofs. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_dynamic
open bald_dso_tables
open bald_elf_abi (Shdr)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile)
open SystemLink.Stages (intact chained evenAsks evenNeeds answers)

theorem chained_ok {b : ByteArray} {stop names : Nat} : ∀ {count p : Nat}, chained b stop names count p = true → Chained b count p
  | 0, _, h => by cases h
  | count+1, p, h => by
    unfold chained at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,small⟩,_⟩,_⟩,_⟩,_⟩,_⟩,rest⟩ := h
    refine ⟨small,?_⟩
    by_cases last : count = 0
    · rw [ite_eq_left (by simpa using last)] at rest
      rw [ite_eq_left last]; simpa using rest
    · rw [ite_eq_right (by simpa using last)] at rest
      rw [ite_eq_right last]
      simp only [Bool.and_eq_true,bne_iff_ne] at rest
      exact ⟨rest.1.1,chained_ok rest.2⟩

theorem evenAsks_ok {b : ByteArray} : ∀ {count q : Nat}, evenAsks b count q = true → aligned_asks b count q
  | 0, _, _ => trivial
  | count+1, q, h => by
    unfold evenAsks at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    exact ⟨h.1,fun some_ => evenAsks_ok (h.2.resolve_left some_)⟩

theorem evenNeeds_ok {b : ByteArray} : ∀ {count p : Nat}, evenNeeds b count p = true → aligned_needs b count p
  | 0, _, _ => trivial
  | count+1, p, h => by
    unfold evenNeeds at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    exact ⟨h.1.1,evenAsks_ok h.1.2,fun some_ => evenNeeds_ok (h.2.resolve_left some_)⟩

theorem set_nodup {l : List String} (size : (Std.HashSet.ofList l).size = l.length) : l.Nodup := by
  have distinct : (Std.HashSet.ofList l).toList.Nodup :=
    (Std.HashSet.distinct_toList (m := Std.HashSet.ofList l)).imp fun h => by simpa using h
  have sub : (Std.HashSet.ofList l).toList ⊆ l.dedup := fun a mem => by
    rw [List.mem_dedup]
    simpa [Std.HashSet.mem_ofList] using Std.HashSet.mem_toList.mp mem
  have le := (distinct.subperm sub).length_le
  rw [Std.HashSet.length_toList,size] at le
  rw [← (List.dedup_sublist l).eq_of_length_le le]
  exact List.nodup_dedup l

/-- What `intact` says, part by part. -/
structure Intact (b : ByteArray) (file : SharedFile) (f : FileInfo) : Prop where
  one : ∃ dyn, f.sections.toList.filter (·.kind == 6) = [dyn] ∧
    ∀ i ∈ [14,15,29], ((SharedFile.tags .x86 b dyn).filter (·.1 == i)).length ≤ 1
  usual : Usual b f
  needs : ∀ x y, f.sections.toList.find? (·.kind == 0x6ffffffe) = some x → f.sections.toList.find? (·.kind == 6) = some y →
    x.link = y.link ∧ x.start+x.size ≤ b.size ∧ aligned_needs b x.info x.start
  once : (file.symbols.toList.flatMap answers).Nodup
  aligned : ∀ i < f.sections.size, ∃ k ≤ 30, max 1 (number b (number b 40 8+64*i+48) 8) = 2^k
  access : ∀ i, 0 < i → i < f.symbols.size → f.symbols[i]!.binding ≠ 0 → f.symbols[i]!.sect ≠ 0 →
    ¬ Hides f.symbols[i]!.sect f.symbols[i]!.other → f.symbols[i]!.sect = 0xfff1 ∨
    ∃ h, f.sections[f.symbols[i]!.sect]? = some h ∧ (f.symbols[i]!.kind = 6 ∨
      (h.flags &&& 1 != 0) = !within f.symbols[i]!.value (if h.flags &&& 1 != 0 then frozen b else file.readonly))

theorem intact_ok {b : ByteArray} {file : SharedFile} {f : FileInfo} (info : (Machine.format .x86).readInfo 3 62 b 11 = .ok f)
    (ok : intact b file = true) : Intact b file f := by
  unfold intact at ok
  rw [info] at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩,a9⟩,a10⟩ := ok
  have dyn : ∃ dyn, f.sections.toList.filter (·.kind == 6) = [dyn] := List.length_eq_one_iff.mp (by simpa using a1)
  obtain ⟨dyn,only_⟩ := dyn
  have is {k : Nat} {x : Section} (h : f.sections.toList.find? (·.kind == k) = some x) : x ∈ f.sections.toList ∧ x.kind = k :=
    ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩
  have links {x y : Section} (hx : x ∈ f.sections.toList) (kind : x.kind = 0x6ffffffd ∨ x.kind = 0x6ffffffe)
      (hy : f.sections.toList.find? (·.kind == 6) = some y) : x.link = y.link := by
    have own : ∀ z ∈ f.sections.toList, z.kind = 6 → z = dyn := fun z mem k => by
      have : z ∈ f.sections.toList.filter (·.kind == 6) := List.mem_filter.mpr ⟨mem,by simpa using k⟩
      rw [only_] at this; exact List.mem_singleton.mp this
    have h := List.all_eq_true.mp a3 x hx
    rw [Bool.or_eq_true] at h
    rcases h with no | h
    · rcases kind with k | k <;> simp [k] at no
    · obtain ⟨z,mem,h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      rw [← h.2,own z mem h.1,own y (is hy).1 (is hy).2]
  have shows {i : Nat} (own : f.symbols[i]!.binding ≠ 0) (open_ : ¬ Hides f.symbols[i]!.sect f.symbols[i]!.other) :
      ¬ (f.symbols[i]!.binding == 0 || f.symbols[i]!.sect != 0 && (f.symbols[i]!.other%4 == 1 || f.symbols[i]!.other%4 == 2)) = true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    exact fun h => h.elim own open_
  -- The rows behind the first one, one by one.
  have row (i : Nat) (some_ : 0 < i) (inside : i < f.symbols.size) := (Bool.or_eq_true _ _).mp <| List.all_eq_true.mp a10 i (by
    rw [List.range_eq_range']
    cases n : f.symbols.size with
    | zero => omega
    | succ n => rw [List.range'_succ,List.tail_cons,List.mem_range'_1]; omega)
  have first : 0 < f.symbols.size → f.symbols[0]!.binding = 0 := fun h => by
    rw [getElem?_pos f.symbols 0 h] at a9
    rw [getElem!_pos f.symbols 0 h]; simpa using a9
  refine ⟨⟨dyn,only_,fun i mem => ?_⟩,⟨?_,?_,?_,first,?_⟩,?_,set_nodup (by simpa using a7),?_,?_⟩
  · have := List.all_eq_true.mp a2 i mem
    rw [only_,List.flatMap_cons,List.flatMap_nil,List.append_nil] at this
    exact of_decide_eq_true this
  · exact fun x y hx hy => links (is hx).1 (.inl (is hx).2) hy
  · intro x hx
    have h := List.all_eq_true.mp a4 x (is hx).1
    rw [Bool.or_eq_true] at h
    exact chained_ok (h.resolve_left (by simp [(is hx).2]))
  · intro h mem kind i inside low
    have h := List.all_eq_true.mp a8 h mem
    rw [Bool.or_eq_true] at h
    have := List.all_eq_true.mp (h.resolve_left (by simp [kind])) i (List.mem_range.mpr inside)
    rw [Bool.or_eq_true] at this
    simpa using this.resolve_left (by simpa using low)
  · intro i inside own open_
    have some_ : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd (first inside) own
      · exact h
    have h := (row i some_ inside).resolve_left (shows own open_)
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨named,_⟩,vis⟩,place⟩ := h
    have vis : f.symbols[i]!.other % 4 = 0 ∨ f.symbols[i]!.other % 4 = 3 := by simpa using vis
    refine ⟨fun e => by simp [e] at named,by omega,by omega,fun some_ v hv => ?_⟩
    rw [Bool.or_eq_true] at place
    have := place.resolve_left (by simpa using some_)
    rw [Bool.and_eq_true,hv,Option.all_some] at this
    simpa using this.1
  · intro x y hx hy
    have h := List.all_eq_true.mp a5 x (is hx).1
    rw [Bool.or_eq_true] at h
    have h := h.resolve_left (by simp [(is hx).2])
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨links (is hx).1 (.inr (is hx).2) hy,h.1,evenNeeds_ok h.2⟩
  · intro i inside
    have h := List.all_eq_true.mp a6 i (List.mem_range.mpr inside)
    generalize number b (number b 40 8+64*i+48) 8 = n at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with rfl | ⟨small,power⟩
    · exact ⟨0,by decide,by decide⟩
    · refine ⟨n.log2,?_,?_⟩
      · by_contra big
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 31 ≤ n.log2 by omega)
        omega
      · rw [power]; have := Nat.two_pow_pos n.log2; omega
  · intro i some_ inside own there open_
    have h := (row i some_ inside).resolve_left (shows own open_)
    rw [Bool.and_eq_true,Bool.or_eq_true] at h
    have h := h.2.resolve_left (by simpa using there)
    rw [Bool.and_eq_true,Bool.or_eq_true] at h
    rcases h.2 with abs | h
    · exact .inl (by simpa using abs)
    · cases at_ : f.sections[f.symbols[i]!.sect]? with
      | none => rw [at_] at h; cases h
      | some s =>
      rw [at_,Option.any_some] at h
      refine .inr ⟨s,rfl,?_⟩
      by_cases six : f.symbols[i]!.kind = 6
      · exact .inl six
      · rw [ite_eq_right (by simpa using six)] at h
        exact .inr (beq_iff_eq.mp h)

/-- The claim is about files smaller than 4 GiB. -/
theorem intact_small {b : ByteArray} {file : SharedFile} (ok : intact b file = true) : b.size < 2^32 := by
  unfold intact at ok
  split at ok
  · cases ok
  · dsimp only at ok
    simp only [Bool.and_eq_true] at ok
    simpa using ok.1.1.1.1.1.1.1.1.1.1

#print axioms intact_ok

end bald_dynamic
