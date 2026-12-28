import LldStubs

/-! Export tagging follows the resolver's location. Each map key is
visited, including names that no longer own a physical slot. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases AllPaths
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_input_types (InputSymbolId)
open bald_iplt_table (IpltTable)
open std.collections.hash.set (HashSet)

variable {σ : Type} [Foreign σ]
variable (files : Slice (bald_input_types.ObjectFile (σ := σ))) (r : origins.Origins (σ := σ))

def localName (s : InputSymbolId) : GotTarget := .Local s.file s.sym

def Located (xs : List InputSymbolId) (p : Place) : Prop :=
  ∃ x ∈ xs, resolver_place files r.resolution (localName x) = ok (some p)

private theorem addKey {K : Type} [DecidableEq K] (eq : core.cmp.Eq K)
    (s : HashSet K) (k : K) (cmp : ∀ y, eq.partialEqInst.eq y k = ok (decide (y = k))) :
    ∃ b u, HashSet.insert eq s k = ok (b,u) ∧ ∀ j, j ∈ u.keys ↔ j ∈ s.keys ∨ j = k := by
  refine ⟨_,_,HashSet.insert.spec eq s k cmp,fun j => ?_⟩
  split
  · rename_i old
    exact ⟨.inl,fun x => x.elim id fun e => e ▸ old⟩
  · simp only [List.mem_cons]; tauto

private theorem exports_all (h : Right r) (xs : Slice InputSymbolId) :
    ∀ (todo : List InputSymbolId) (i : Nat) (s : HashSet Place), xs.val.drop i = todo →
      Every (exported.mark_words_loop0 r ⟨xs,i⟩ files r.known s) fun out =>
        ∀ p, p ∈ out.keys ↔ p ∈ s.keys ∨ Located files r todo p := by
  intro todo
  induction todo with
  | nil =>
    intro i s rest
    unfold exported.mark_words_loop0
    refine looped_ ?_
    simp only [exported.mark_words_loop0.body]
    exact Every.known (LoopRounds.noItem xs i rest) (Every.value (by simp [Located]))
  | cons x todo ih =>
    intro i s rest
    obtain ⟨next_,rest',_⟩ := LoopRounds.item xs i x todo rest
    unfold exported.mark_words_loop0
    refine looped_ ?_
    simp only [exported.mark_words_loop0.body,next_,bind_ok,uncurry,place_right h]
    refine Every.step fun o e => ?_
    change resolver_place files r.resolution (localName x) = ok o at e
    cases o with
    | none =>
      refine Every.value ((ih _ s rest').imp fun out post p => ?_)
      rw [post]
      simp [Located,e]
    | some q =>
      obtain ⟨b,u,put,mem⟩ := addKey _ s q (fun y => place_eq y q)
      refine Every.known put (Every.value ((ih _ u rest').imp fun out post p => ?_))
      rw [post,mem]
      simp [Located,e,or_assoc,eq_comm]

def Matches (s : HashSet Place) (k : GotTarget) : Prop :=
  ∃ p ∈ s.keys, resolver_place files r.resolution k = ok (some p)

private theorem names_all (h : Right r) (s : HashSet Place) :
    ∀ (todo : List (GotTarget × bald_iplt_table.IpltSlotId)) (words : HashSet GotTarget),
      Every (exported.mark_words_loop1 r todo files r.known words s) fun out =>
        ∀ k, k ∈ out.keys ↔ k ∈ words.keys ∨ k ∈ todo.map Prod.fst ∧ Matches files r s k := by
  intro todo
  induction todo with
  | nil =>
    intro words
    unfold exported.mark_words_loop1
    refine looped_ ?_
    simp only [exported.mark_words_loop1.body,std.collections.hash.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,List.head?_nil,List.tail_nil,Option.map_none,bind_ok,uncurry]
    exact Every.value (by simp)
  | cons pair todo ih =>
    obtain ⟨x,slot⟩ := pair
    intro words
    unfold exported.mark_words_loop1
    refine looped_ ?_
    simp only [List.map_cons]
    conv => arg 1; simp only [exported.mark_words_loop1.body,std.collections.hash.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,List.head?_cons,List.tail_cons,Option.map_some,bind_ok,uncurry,place_right h files x]
    refine Every.step fun o e => ?_
    have next (w : HashSet GotTarget) (keep : ∀ k, k ∈ w.keys ↔ k ∈ words.keys ∨ k = x ∧ Matches files r s x) :
        Every (exported.mark_words_loop1 r todo files r.known w s) fun out =>
          ∀ k, k ∈ out.keys ↔ k ∈ words.keys ∨ k ∈ x :: todo.map Prod.fst ∧ Matches files r s k := by
      refine (ih w).imp fun out post k => ?_
      rw [post,keep,List.mem_cons]
      grind
    cases o with
    | none => exact Every.value (next words (by simp [Matches,e]))
    | some p =>
      have test := HashSet.contains.spec (core.borrow.Borrow.Blanket Place)
        (TupleVUT.Insts.CoreCmpEq bald_input_types.FileId.Insts.CoreCmpEq
          (core.option.Option.Insts.CoreCmpEq bald_input_types.SectionId.Insts.CoreCmpEq) core.cmp.EqU64)
        s p id (fun _ _ => rfl) (fun y => place_eq y p)
      simp only [List.map_id] at test
      refine Every.known test ?_
      by_cases m : p ∈ s.keys
      · obtain ⟨b,w,put,mem⟩ := addKey _ words x (fun y => target_eq y x)
        simp only [m,decide_true,ite_true]
        exact Every.known put (Every.value (next w (by simpa [Matches,e,m] using mem)))
      · simp only [m,decide_false,Bool.false_eq_true,ite_false]
        exact Every.value (next words (by simp [Matches,e,m]))

/-- The complete write set, including pre-existing marks. No slots,
representatives or canonical bits change. -/
theorem words_exact (h : Right r) (xs : Slice InputSymbolId) (t : IpltTable) :
    Every (exported.mark_words files r xs t) fun u =>
      u = {t with resolver_words := u.resolver_words} ∧
      ∀ k, k ∈ u.resolver_words.keys ↔ k ∈ t.resolver_words.keys ∨
        look t.slots k ≠ none ∧ ∃ p, Located files r xs.val p ∧
          resolver_place files r.resolution k = ok (some p) := by
  unfold exported.mark_words
  refine Every.step fun b e => Every.either (fun empty => ?_) (fun _ => ?_)
  · subst b
    have no : xs.val = [] := by simpa [core.slice.Slice.is_empty] using e
    exact Every.value ⟨rfl,by simp [no,Located]⟩
  · refine Every.known rfl (Every.known rfl (Every.known rfl (Every.step fun s got => ?_)))
    have places := exports_all files r h xs xs.val 0 ⟨[]⟩ rfl s got
    refine Every.known rfl (Every.step fun w ran => Every.value ⟨rfl,?_⟩)
    have post := names_all files r h s t.slots.entries t.resolver_words w ran
    intro k
    rw [post]
    simp [Matches,places,look,List.find?_eq_none]

#print axioms words_exact
end IfuncSlots
