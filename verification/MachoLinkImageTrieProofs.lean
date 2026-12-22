import MachoLinkImageTrie

/-! dyld's search and the list of all exports agree. A name is found if and
only if the list has it, with the same meaning. -/
namespace MachoLink.Image
open CoreLink

variable {read : List UInt8 → Nat → Result Node}

/-- Names reached from the node at `p`, which `path` leads to. -/
def Reaches (read : List UInt8 → Nat → Result Node) (path : List UInt8) (p : Nat) (rest : List UInt8) (t : Terminal) : Prop :=
  ∃ fuel, search read fuel path rest p = some t

/-- More steps do not change what a search finds. -/
theorem search_mono : ∀ {n m path rest p t}, search read n path rest p = some t → n ≤ m →
    search read m path rest p = some t
  | 0, _, _, _, _, _, h, _ => by simp [search] at h
  | n+1, 0, _, _, _, _, _, le => by omega
  | n+1, m+1, path, rest, p, t, h, le => by
    simp only [search] at h ⊢
    split at h
    · simp at h
    · split at h
      · simp [*]
      · split at h
        · simp at h
        · simp only [*,Bool.false_eq_true,ite_false]
          exact search_mono h (by omega)

theorem search_same {n m path rest p s t} (h : search read n path rest p = some s)
    (k : search read m path rest p = some t) : s = t := by
  have h := search_mono h (Nat.le_max_left n m)
  have k := search_mono k (Nat.le_max_right n m)
  exact Option.some.inj (h ▸ k)

/-- An edge that a name starts with is the one that the search takes. -/
theorem edge_found {n : Node} (clear : n.clear) {e} (mem : e ∈ n.edges) (rest : List UInt8) :
    n.edges.find? (fun f => f.1.isPrefixOf (e.1 ++ rest)) = some e := by
  obtain ⟨full,once⟩ := clear
  generalize n.edges = es at mem full once ⊢
  induction es with
  | nil => simp at mem
  | cons f fs ih =>
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · have own : e.1.isPrefixOf (e.1 ++ rest) = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)
      simp only [own]
    · have ne : f.1.isPrefixOf (e.1 ++ rest) = false := by
        apply Bool.eq_false_iff.mpr
        intro pre
        have fe := full f List.mem_cons_self
        have ee := full e (List.mem_cons_of_mem _ mem)
        simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at once
        apply once.1 e mem
        cases hf : f.1 with
        | nil => exact absurd hf fe
        | cons a as =>
          cases he : e.1 with
          | nil => exact absurd he ee
          | cons c cs =>
            rw [hf,he] at pre
            simp only [List.cons_append,List.isPrefixOf,Bool.and_eq_true,beq_iff_eq] at pre
            simp [pre.1]
      simp only [ne]
      exact ih mem (fun g hg => full g (List.mem_cons_of_mem _ hg)) (by
        simp only [List.map_cons,List.nodup_cons] at once; exact once.2)

/-- One step of the search, from either side. -/
theorem reaches_step {path p n} (ok : read path p = .ok n) (clear : n.clear) {rest t} :
    Reaches read path p rest t ↔
      (rest = [] ∧ n.terminal = some t) ∨ ∃ e ∈ n.edges, ∃ more, rest = e.1 ++ more ∧ Reaches read (path ++ e.1) e.2 more t := by
  constructor
  · rintro ⟨fuel,h⟩
    cases fuel with
    | zero => simp [search] at h
    | succ fuel =>
      simp only [search,ok] at h
      split at h
      · rename_i none
        exact .inl ⟨List.isEmpty_iff.mp none,h⟩
      · split at h
        · simp at h
        · rename_i e he
          refine .inr ⟨e,List.mem_of_find?_eq_some he,rest.drop e.1.length,?_,fuel,h⟩
          have pre := List.find?_some he
          obtain ⟨more,rfl⟩ := List.isPrefixOf_iff_prefix.mp pre
          simp
  · rintro (⟨rfl,h⟩ | ⟨e,mem,more,rfl,fuel,h⟩)
    · exact ⟨1,by simp [search,ok,h]⟩
    · refine ⟨fuel+1,?_⟩
      have some_ : (e.1 ++ more).isEmpty = false := by
        have := clear.1 e mem
        cases h : e.1 with
        | nil => exact absurd h this
        | cons => rfl
      simp only [search,ok,some_,Bool.false_eq_true,ite_false,edge_found clear mem more]
      simpa using h

/-- The list has the exports found so far, and all that can be reached
from the nodes still to visit. -/
theorem collect_exact (clears : ∀ {path p n}, read path p = .ok n → n.clear) :
    ∀ {fuel work out all}, collect read fuel work out = .ok all → ∀ name t,
      ((name,t) ∈ all ↔ (name,t) ∈ out ∨ ∃ w ∈ work, ∃ rest, name = w.1 ++ rest ∧ Reaches read w.1 w.2 rest t)
  | fuel, [], out, all, h, name, t => by
    cases fuel <;> simp only [collect,Except.ok.injEq] at h <;> simp [← h]
  | 0, _ :: _, _, _, h, _, _ => by simp [collect] at h
  | fuel+1, (path,p) :: work, out, all, h, name, t => by
    simp only [collect,bind,Except.bind] at h
    split at h
    · simp at h
    · rename_i n ok
      rw [collect_exact clears h name t]
      have step := fun rest => reaches_step ok (clears ok) (rest := rest) (t := t)
      have here : (name,t) ∈ keep path n.terminal out ↔
          (name = path ∧ n.terminal = some t) ∨ (name,t) ∈ out := by
        cases n.terminal with
        | none => simp [keep]
        | some s => simp [keep,eq_comm]
      rw [here]
      constructor
      · rintro ((⟨rfl,found⟩ | h) | ⟨w,mem,rest,rfl,r⟩)
        · exact .inr ⟨_,List.mem_cons_self,[],by simp,(step []).mpr (.inl ⟨rfl,found⟩)⟩
        · exact .inl h
        · rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
            exact .inr ⟨_,List.mem_cons_self,e.1 ++ rest,by simp,(step _).mpr (.inr ⟨e,he,rest,rfl,r⟩)⟩
          · exact .inr ⟨w,List.mem_cons_of_mem _ mem,rest,rfl,r⟩
      · rintro (h | ⟨w,mem,rest,rfl,r⟩)
        · exact .inl (.inr h)
        · rcases List.mem_cons.mp mem with rfl | mem
          · rcases (step rest).mp r with ⟨rfl,h⟩ | ⟨e,he,more,rfl,found⟩
            · exact .inl (.inl ⟨by simp,h⟩)
            · exact .inr ⟨(path ++ e.1,e.2),List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩),more,by simp,found⟩
          · exact .inr ⟨w,List.mem_append_right _ mem,rest,rfl,r⟩

theorem node_clear {b base start stop path p n} (h : node b base start stop path p = .ok n) : n.clear := by
  unfold node at h
  split at h
  · simp at h
  · split at h
    · rename_i c
      cases h
      exact c
    · simp at h

/-- Every step uses up a letter, so a search needs one step more than the
name has letters. -/
theorem search_short (clears : ∀ {path p n}, read path p = .ok n → n.clear) :
    ∀ {fuel path rest p t}, search read fuel path rest p = some t →
      search read (rest.length+1) path rest p = some t
  | 0, _, _, _, _, h => by simp [search] at h
  | fuel+1, path, rest, p, t, h => by
    simp only [search] at h ⊢
    split at h
    · simp at h
    · rename_i n ok
      split at h
      · simp [*]
      · split at h
        · simp at h
        · rename_i e he
          simp only [*,Bool.false_eq_true,ite_false]
          have mem := List.mem_of_find?_eq_some he
          have pre := List.find?_some he
          have pre := (List.isPrefixOf_iff_prefix.mp pre).length_le
          have pos := List.length_pos_iff.mpr ((clears ok).1 e mem)
          exact search_mono (search_short clears h) (by rw [List.length_drop]; omega)

/-- **The listed exports are exactly what dyld finds**, for every name. -/
theorem exports_exact {b : ByteArray} {base : Nat} {t : Table} {all} (h : exports b base t = .ok all)
    (name : List UInt8) (e : Terminal) : (name,e) ∈ all ↔ lookup b base t name = some e := by
  simp only [exports,bind,Except.bind,require] at h
  split at h
  · contradiction
  · rw [collect_exact (fun h => node_clear h) h name e]
    unfold lookup
    constructor
    · rintro (h | ⟨w,mem,rest,rfl,fuel,r⟩)
      · simp at h
      · simp only [List.mem_singleton] at mem
        subst mem
        exact search_short (fun h => node_clear h) r
    · intro h
      exact .inr ⟨_,List.mem_singleton.mpr rfl,name,by simp,_,h⟩

/-- So no name has two meanings. -/
theorem exports_once {b : ByteArray} {base : Nat} {t : Table} {all} (h : exports b base t = .ok all)
    {name : List UInt8} {e f : Terminal} (he : (name,e) ∈ all) (hf : (name,f) ∈ all) : e = f := by
  rw [exports_exact h] at he hf
  exact Option.some.inj (he ▸ hf)

end MachoLink.Image
