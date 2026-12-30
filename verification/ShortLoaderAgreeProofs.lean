import ShortLoaderAgree
import ShortLoaderConditionProofs

/-! The test of `ShortLoaderAgree` is sound: it gives all that `names_settled` assumes about the inputs. -/
namespace Short.Agree
open SystemLink (ObjectFile InputSymbol SharedFile SharedSymbol)
open SystemLink.Meaning
open CoreLink (letters ofLetters)

theorem mention_sound {s : Symbol} {y : InputSymbol} (ok : mention s y = true) : y.binding = s.bind ∧ (y.location = .undefined ↔ s.place = 0) ∧
    (y.location = .common ↔ s.common = true) ∧ (y.location = .undefined → letters (SystemLink.referenceName y.name) = s.name) ∧
    (y.location = .common → letters ((SystemLink.definedNames y.name).headD y.name) = s.name) ∧
    (y.location ≠ .undefined → ∀ m ∈ SystemLink.definedNames y.name, letters m = s.name ∨ (splitName (letters m)).2.isSome = true ∧ (splitName (letters m)).1 = s.name) := by
  unfold mention at ok
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine ⟨a,?_,?_,fun u => d.resolve_left fun no => no u,fun u => e.resolve_left fun no => no u,fun no => f.resolve_left no⟩
  · rw [← beq_iff_eq (a := y.location),b,beq_iff_eq]
  · rw [← beq_iff_eq (a := y.location),c]

theorem mentions_sound {o : Object} {f : ObjectFile} (ok : mentions o f = true) : RequestObject o f := by
  unfold mentions at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true] at ok
  obtain ⟨⟨size,first⟩,rows⟩ := ok
  have row : ∀ (i : Nat) (s : Symbol), o.symbols[i]? = some s → i ≠ 0 → mention s f.symbols[i]! = true := by
    intro i s at_ ne
    have := (rows i (Array.getElem?_eq_some_iff.mp at_).1).resolve_left ne
    rwa [getElem!_def o.symbols,at_] at this
  refine ⟨size,fun s at_ => ?_,fun i s at_ ne => ?_,fun i s at_ ne => ?_⟩
  · rw [at_] at first; simpa using first
  · obtain ⟨a,b,c,d,e,_⟩ := mention_sound (row i s at_ ne); exact ⟨a,b,c,d,e⟩
  · exact (mention_sound (row i s at_ ne)).2.2.2.2.2

theorem hidden_private {r : NameRow} : hidden r = true ↔ Private r := by
  unfold hidden Private
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor <;> intro h <;> grind

theorem row_sound {r : NameRow} {y : SharedSymbol} (ok : row r y = true) : SameShared r y := by
  unfold row at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩ := ok
  exact ⟨a,b,c,d,by rw [e]; simp,by rw [f]; simp,g,h,i,j⟩

/-- Lists of one length that agree place by place. -/
theorem zip_agree {α β : Type} {R : α → β → Prop} {t : α × β → Bool} (sound : ∀ a b, t (a,b) = true → R a b) : ∀ {as : List α} {bs : List β}, as.length = bs.length →
    (as.zip bs).all t = true → Agree R as bs
  | [], [], _, _ => .nil
  | [], _ :: _, len, _ => by cases len
  | _ :: _, [], len, _ => by cases len
  | a :: as, b :: bs, len, all => by
    rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
    exact .cons (sound a b all.1) (zip_agree sound (by simpa using len) all.2)

theorem library_sound {o : Object} {l : SharedFile} (ok : library o.rows l = true) : SharedAlike o l := by
  unfold library at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨len,rows⟩,usual⟩ := ok
  have pairs := zip_agree (R := SameShared) (fun r y => row_sound) (by simpa using len) rows
  have usual : ∀ r ∈ o.rows, ([0,1,2,10].contains r.bind = true ∧ (r.place ≠ 0 ∨ r.hidden = false)) ∧ r.visibility < 4 := by
    simpa [List.all_eq_true] using usual
  refine ⟨⟨fun y my => ?_,fun r mr known => ?_⟩,fun r mr => ⟨by simpa using (usual r mr).1.1,fun z => (usual r mr).1.2.resolve_left fun no => no z⟩,fun r mr => (usual r mr).2⟩
  · obtain ⟨r,mr,same⟩ := pairs.mem_right (Array.mem_toList_iff.mpr my)
    obtain ⟨mr,shown⟩ := List.mem_filter.mp mr
    exact ⟨r,mr,same,fun p => by rw [hidden_private.mpr p] at shown; cases shown⟩
  · obtain ⟨y,my,same⟩ := pairs.mem_left (List.mem_filter.mpr ⟨mr,by rw [Bool.not_eq_true',← Bool.not_eq_true]; exact fun h => known (hidden_private.mp h)⟩)
    exact ⟨y,Array.mem_toList_iff.mp my,same⟩

theorem once_sub : ∀ {os : List Object} {o : Object}, o ∈ once os → o ∈ os
  | _ :: _, _, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (once_sub (List.mem_filter.mp mem).1)

/-- **If the test holds, both descriptions have the same link.** -/
theorem link_sound {x : Inputs} {r : Request} {c : Case} {files : Array ObjectFile} (ok : link x r c files = true) : SameLink x r c files := by
  unfold link parts at ok
  have each := List.all_eq_true.mp ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at each
  obtain ⟨both,storage,roots,command,count,libraries_,shared,defs⟩ := each
  obtain ⟨size,objects_⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨⟨beq_iff_eq.mp size,fun f lt => mentions_sound (List.all_eq_true.mp objects_ f (List.mem_range.mpr lt))⟩,fun o mo s ms common weak => ?_,fun n mem => ?_,?_,
    ?_,beq_iff_eq.mp shared,?_⟩
  · have := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp storage o mo) s ms
    simp [common,weak] at this
  · have := List.all_eq_true.mp roots _ mem
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    rw [← SystemLink.letters_injective this.1]
    exact List.contains_iff_mem.mp (by simpa using this.2)
  · intro i s inside at_ open_ n mn asked
    have := List.all_eq_true.mp command i (List.mem_range.mpr inside)
    simp only [open_,at_,bne_self_eq_false,Bool.false_or,Option.all_some] at this
    have := List.all_eq_true.mp this n mn
    rw [Std.HashSet.contains_ofList,List.contains_iff_mem.mpr asked] at this
    exact List.contains_iff_mem.mp (by simpa using this)
  · obtain ⟨pairs,repeated⟩ := Bool.and_eq_true_iff.mp libraries_
    have pairs := zip_agree (R := SharedAlike) (fun _ _ => library_sound) (by simpa using count) pairs
    refine ⟨fun o mo => ?_,fun l ml => ?_⟩
    · obtain ⟨u,mu,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp repeated o mo)
      have bytes : o.bytes = u.bytes := beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2
      obtain ⟨l,ml,a⟩ := pairs.mem_left mu
      have rows : o.rows = u.rows := by unfold Object.rows; rw [bytes]
      exact ⟨l,ml,rows ▸ a.same,rows ▸ a.usual,rows ▸ a.small⟩
    · obtain ⟨o,mo,a⟩ := pairs.mem_right ml
      exact ⟨o,once_sub mo,a⟩
  · rw [beq_iff_eq.mp defs,List.contains_iff_mem]

end Short.Agree
