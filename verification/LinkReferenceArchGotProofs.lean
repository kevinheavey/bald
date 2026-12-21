import LinkReferenceArch

/-! The static instruction backends share one 64-bit pointer per live
key, including an all-zero pointer when a weak definition is absent. -/
namespace LinkReference.Arch.Got
open LinkObjects LinkPlan LinkResolve LinkLayout Relr.Elf

private theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons k ks =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem keys (j : Job) (uses : List Nat) :
    ((part j uses.eraseDups).block.sites.map Site.key).Nodup ∧
    ∀ k, some k ∈ (part j uses.eraseDups).block.sites.map Site.key ↔ k ∈ uses := by
  have eq : (part j uses.eraseDups).block.sites.map Site.key =
      (if anchored j.source.input || uses.eraseDups.isEmpty then [none] else []) ++
        uses.eraseDups.map some := by
    simp only [part,makePart,List.map_append]
    congr 1
    · split <;> rfl
    · apply List.ext_getElem
      · simp
      · intro i a b
        simp [slot,List.getElem_indexed]
  rw [eq]
  have unique : (uses.eraseDups.map some).Nodup := by
    simp only [List.Nodup,List.pairwise_map,ne_eq,Option.some.injEq]
    exact distinct uses
  split <;> simp [unique]

theorem location {j k a} (ok : address j k = .ok a) :
    ∃ off weak, off % 8 = 0 ∧ a = (atId (layout j) (owner j)).address + off ∧
      ⟨owner j,off,.abs64,some k,0,weak⟩ ∈ sites j.source (oracle j.source.input) := by
  unfold address at ok
  dsimp only at ok
  cases h : (sites j.source (oracle j.source.input)).find? (matchesKey j k) with
  | none => simp [h] at ok
  | some s =>
    simp [h,pure,Except.pure] at ok
    have mem := List.mem_of_find?_eq_some h
    have matchKey := List.find?_some h
    rcases s with ⟨id,off,kind,name,add,weak⟩
    simp only [matchesKey,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at matchKey
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,aligned⟩ := matchKey
    exact ⟨off,weak,aligned,ok.symm,mem⟩

/-- Looking up a static GOT address also identifies the checked
eight bytes containing the final symbol value, or zero. -/
theorem read {arch j b k a} (ok : (image arch j).encode = some b)
    (atSlot : address j k = .ok a) :
    ∃ off, off % 8 = 0 ∧ a = (atId (layout j) (owner j)).address + off ∧
      number b ((atId (layout j) (owner j)).file + off) 8 =
        ((lookup j.source.input k).map (target (layout j))).getD 0 := by
  obtain ⟨off,_,aligned,addr,mem⟩ := location atSlot
  refine ⟨off,aligned,addr,?_⟩
  have field := List.mem_map_of_mem (f := place (layout j) (oracle j.source.input)) mem
  rw [lookup_oracle]
  have ptr := pointer_ok (Runtime.Image.correct ok).2.valid field rfl rfl
  simp only [place,Option.bind_some,targetFor,Kind.isSize,Bool.false_eq_true,ite_false] at ptr
  exact ptr

end LinkReference.Arch.Got
