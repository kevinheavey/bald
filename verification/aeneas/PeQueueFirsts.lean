import PeQueueGive

/-! The first place of each name among many (`first_places`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The first place of the name in the list, if the name is open, or `u32::MAX`. -/
def placeOf (O : Nat → Bool) (l : List Nat) (i : Nat) : Nat := if O i then (l.findIdx? (· = i)).getD (2^32-1) else 2^32-1

variable {T T1 T2 : Type} {idf : core.ops.function.Fn T1 T Std.Usize} {opf : core.ops.function.Fn T2 Std.Usize Bool} {idc : T1} {opc : T2} {N : T → Nat} {O : Nat → Bool}

theorem places_go (id_ : ∀ x i, idf.call idc x = ok i → i.val = N x) (open_ : ∀ i b, opf.call opc i = ok b → b = O i.val) : ∀ (xs : List T) (ps : List Nat) {t t' : List Std.U32},
    bald_pe_extract_fresh.first_places.go idf opf idc opc ps.length xs t = ok t' → (∀ i < t.length, entryAt t i = placeOf O ps i) →
    (∀ i < t.length, O i = true → ∀ k, ps.findIdx? (· = i) = some k → k < 2^32-1) →
    t'.length = t.length ∧ (∀ x ∈ xs, N x < t.length) ∧ (∀ i < t.length, entryAt t' i = placeOf O (ps ++ xs.map N) i) ∧
      ∀ i < t.length, O i = true → ∀ k, (ps ++ xs.map N).findIdx? (· = i) = some k → k < 2^32-1
  | [], ps, t, t', h, here, low => by cases same h; simpa using ⟨here,low⟩
  | x::xs, ps, t, t', h, here, low => by
    unfold bald_pe_extract_fresh.first_places.go at h
    obtain ⟨i,call,h⟩ := bind_ok.mp h
    have i_ := id_ x i call
    cases get : t[i.val]? with
    | none => rw [get] at h; simp at h
    | some old =>
    rw [get] at h
    obtain ⟨new,made,h⟩ := bind_ok.mp h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    have now := here _ lt
    have old_ : entryAt t i.val = old.val := by unfold entryAt; rw [get]; rfl
    rw [old_] at now
    have snoc : ∀ j, (ps ++ [N x]).findIdx? (· = j) = (ps.findIdx? (· = j)).or (if N x = j then some ps.length else none) := fun j => by
      rw [List.findIdx?_append]
      congr 1
      by_cases e : N x = j <;> simp [List.findIdx?_cons,e]
    -- The number of this item, if it is the first with its ID.
    have both : new.val = placeOf O (ps ++ [N x]) i.val ∧ (O i.val = true → ∀ k, (ps ++ [N x]).findIdx? (· = i.val) = some k → k < 2^32-1) := by
      unfold placeOf at now ⊢
      rw [snoc]
      split at made
      · rename_i free
        have free : old.val = 2^32-1 := by rw [free]; rfl
        obtain ⟨b,call2,made⟩ := bind_ok.mp made
        have b_ := open_ i b call2
        cases b with
        | false =>
          cases same made
          rw [← b_] at now ⊢
          exact ⟨now,fun x => absurd x Bool.false_ne_true⟩
        | true =>
          rw [← b_] at now ⊢
          have none_ : ps.findIdx? (· = i.val) = none := by
            cases f : ps.findIdx? (· = i.val) with
            | none => rfl
            | some k =>
              have := low _ lt b_.symm k f
              rw [f,free] at now
              simp at now; omega
          rw [none_,← i_,Option.none_or,ite_eq_left rfl]
          simp only [Bool.not_true,Bool.false_eq_true,ite_false] at made
          split at made
          · rename_i less
            refine ⟨?_,fun _ k e => by rw [ite_eq_left rfl] at e; exact Option.some.inj e ▸ less⟩
            have := UScalar.tryMk_eq .U32 ps.length
            rw [made] at this
            simpa using this.1
          · simp at made
      · rename_i set
        cases same made
        have set : old.val ≠ 2^32-1 := fun e => set (UScalar.eq_of_val_eq e)
        cases o : O i.val with
        | false => rw [o] at now; exact absurd now set
        | true =>
          rw [o] at now
          cases f : ps.findIdx? (· = i.val) with
          | none => rw [f] at now; exact absurd now set
          | some k => rw [f] at now; exact ⟨now,fun _ j e => by cases e; exact low _ lt o k f⟩
    have others : ∀ j, j ≠ i.val → placeOf O (ps ++ [N x]) j = placeOf O ps j ∧ (ps ++ [N x]).findIdx? (· = j) = ps.findIdx? (· = j) := fun j ne => by
      have same_ : (ps ++ [N x]).findIdx? (· = j) = ps.findIdx? (· = j) := by
        have off : ¬N x = j := fun e => ne (e.symm.trans i_.symm)
        rw [snoc,ite_eq_right off,Option.or_none]
      unfold placeOf
      rw [same_]
      exact ⟨rfl,rfl⟩
    have := places_go id_ open_ xs (ps ++ [N x]) (t := t.set i.val new) (t' := t') (by rw [List.length_append,List.length_singleton]; exact h)
      (fun j less => by
        rw [List.length_set] at less
        unfold entryAt
        by_cases e : j = i.val
        · subst e; rw [List.getElem?_set_self lt]; exact both.1
        · rw [List.getElem?_set_ne (Ne.symm e),(others j e).1]; exact here j less)
      (fun j less o k f => by
        rw [List.length_set] at less
        by_cases e : j = i.val
        · subst e; exact both.2 o k f
        · rw [(others j e).2] at f; exact low j less o k f)
    rw [List.length_set,List.append_assoc] at this
    obtain ⟨a,b,c,d⟩ := this
    exact ⟨a,fun y mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [← i_]; exact lt
      · exact b y mem,c,d⟩

/-- **`first_places`** -/
theorem places_ok {par} {lists : Slice (Slice T)} {count : Std.Usize} {first : alloc.vec.Vec Std.U32} (id_ : ∀ x i, idf.call idc x = ok i → i.val = N x)
    (open_ : ∀ i b, opf.call opc i = ok b → b = O i.val) (h : bald_pe_extract_fresh.first_places idf opf par lists count idc opc = ok first) :
    let items := (lists.val.flatMap (·.val)).map N
    first.val.length = count.val ∧ (∀ i ∈ items, i < count.val) ∧ (∀ i < count.val, entryAt first.val i = placeOf O items i) ∧
      ∀ i < count.val, O i = true → ∀ k, items.findIdx? (· = i) = some k → k < 2^32-1 := by
  unfold bald_pe_extract_fresh.first_places at h
  obtain ⟨t,ran,h⟩ := bind_ok.mp h
  have := places_go id_ open_ _ [] ran (fun i lt => by
    unfold entryAt placeOf
    rw [List.length_replicate] at lt
    rw [List.getElem?_replicate_of_lt lt]
    split <;> rfl) (by simp)
  rw [List.length_replicate] at this
  rw [ParLaws.vec_val h]
  obtain ⟨a,b,c,d⟩ := this
  exact ⟨a,fun i mem => by obtain ⟨x,there,rfl⟩ := List.mem_map.mp mem; exact b x there,c,d⟩

end PeQueueRust
