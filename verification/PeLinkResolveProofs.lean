import PeLinkResolve

/-! What choosing files and definitions has achieved: each name that a file
needs has a definition, and it is one that a file of the link really makes. -/
namespace PeLink
open CoreLink

/-- The row of a file's symbols defines the name for other files. Rows 0 and
1 of an import record are the slot and the function or constant itself. -/
def Loaded.Defines : Loaded → Nat → String → Prop
  | .object o, k, name => ∃ s, o.symbols[k]? = some s ∧ s.name = name ∧ s.isGlobal = true ∧ s.needs = false
  | .import i, k, name => k = 0 ∧ name = "__imp_" ++ i.symbol ∨ k = 1 ∧ name = i.symbol

/-- The summary is of this file. -/
private def Describes : Loaded → Summary Claim → Prop
  | .object o, s => ∃ lost, s = o.summary lost
  | .import i, s => s = i.summary

private theorem describes_offer {f : Loaded} {s : Summary Claim} (h : Describes f s) {o : Offer Claim}
    (ho : o ∈ s.offers) : f.Defines o.symbol o.name := by
  cases f with
  | «import» i =>
    cases h
    simp only [ImportFile.summary] at ho
    split at ho <;> simp at ho
    · subst ho; exact .inl ⟨rfl,rfl⟩
    · rcases ho with rfl | rfl
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  | object f =>
    obtain ⟨lost,rfl⟩ := h
    simp only [ObjectFile.summary,List.mem_toArray,List.mem_filterMap] at ho
    obtain ⟨k,_,ho⟩ := ho
    obtain ⟨s,hs,ho⟩ := Option.bind_eq_some_iff.mp ho
    split at ho
    · cases ho
    · rename_i isGlobal
      have isGlobal : s.isGlobal = true := by simpa using isGlobal
      split at ho <;> (try split at ho) <;> (try split at ho) <;> cases ho <;>
        exact ⟨s,hs,rfl,isGlobal,by simp_all [Symbol.needs]⟩

/-- The files so far, with their summaries. -/
private def Known (r : Resolved) : Prop :=
  ∃ ss, r.table.Sound ss ∧ ss.length = r.files.size ∧
    ∀ (i : Nat) f, r.files[i]? = some f → ∃ s, ss[i]? = some s ∧ Describes f s

private theorem Known.ask {r t : Resolved} {names : List String} (h : Known r) (ok : r.ask names = .ok t) :
    Known t ∧ t.files = r.files := by
  obtain ⟨ss,sound,size,each⟩ := h
  obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨⟨ss,Table.need_sound sound ht,size,each⟩,rfl⟩

private theorem Known.push {r : Resolved} {table : Table Claim} {f : Loaded} {s : Summary Claim} (h : Known r)
    (d : Describes f s) (ok : r.table.add Claim.join s = .ok table) :
    Known {r with table, files := r.files.push f} := by
  obtain ⟨ss,sound,size,each⟩ := h
  refine ⟨ss++[s],Table.add_sound sound ok,by simp [size],fun i g hg => ?_⟩
  simp only [Array.getElem?_push] at hg
  split at hg
  · rename_i e
    cases hg
    exact ⟨s,by simp [e,← size],d⟩
  · obtain ⟨t,ht,e⟩ := each i g hg
    exact ⟨t,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ht).1]; exact ht,e⟩

/-- The summary that a candidate carries is its own. -/
private def Honest : Candidate → Prop
  | .object f _ s => s = f.summary {}
  | .import f _ s => s = f.summary
  | .other .. => True

private theorem Known.load {r t : Resolved} {c : Candidate} (h : Known r) (honest : Honest c)
    (ok : r.load c = .ok t) : Known t := by
  cases c with
  | other => cases ok
  | «import» f _ s =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    cases ok
    exact h.push honest ht
  | object f _ s =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    refine (Known.ask (h.push (f := .object f) ?_ ht) ok).1
    split
    · exact ⟨_,honest⟩
    · exact ⟨_,rfl⟩

private theorem loads_known {r t : Resolved} {cs : List Candidate} (l : Resolved.search.Loads r cs t) (h : Known r)
    (honest : ∀ c ∈ cs, Honest c) : Known t := by
  induction l with
  | none => exact h
  | more _ ok _ ih =>
    exact ih (h.load (honest _ List.mem_cons_self) ok) fun c hc => honest c (List.mem_cons_of_mem _ hc)

mutual
private theorem honest_input (always : Bool) : ∀ i : Input, ∀ c ∈ i.candidates always, Honest c
  | .object f, c, h => by simp only [Input.candidates,List.mem_singleton] at h; subst h; rfl
  | .import f, c, h => by simp only [Input.candidates,List.mem_singleton] at h; subst h; rfl
  | .other .., c, h => by simp only [Input.candidates,List.mem_singleton] at h; subst h; trivial
  | .archive _ ⟨members⟩ whole, c, h => by
    simp only [Input.candidates] at h
    exact honest_inputs whole members c h
private theorem honest_inputs (always : Bool) : ∀ is : List Input, ∀ c ∈ Input.candidates.go always is, Honest c
  | [], c, h => by simp only [Input.candidates.go,List.not_mem_nil] at h
  | i::is, c, h => by
    simp only [Input.candidates.go,List.mem_append] at h
    exact h.elim (honest_input always i c) (honest_inputs always is c)
end

private theorem run_known {inputs : List Input} {roots : List String} {r : Resolved}
    (ok : Resolved.run inputs roots = .ok r) : Known r := by
  obtain ⟨s,asked,ok⟩ := bind_ok.mp ok
  obtain ⟨loaded,rest,loads,split⟩ := Search.run_exact ok
  have start : Known {} := ⟨[],Table.empty_sound,rfl,by simp⟩
  refine loads_known loads (start.ask asked).1 fun c hc => ?_
  have := split.subset (List.mem_append_left rest hc)
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_flatten,List.mem_map] at this
  obtain ⟨_,⟨i,_,rfl⟩,h⟩ := this
  exact honest_input true i c h

/-- If no name is left undefined, each symbol that a file needs from
elsewhere has a definition with its name in a file of the link. -/
theorem Resolved.run_exact {inputs : List Input} {roots : List String} {r : Resolved}
    (ok : Resolved.run inputs roots = .ok r) (none : r.table.undefined = []) {i k : Nat} {o : ObjectFile} {s : Symbol}
    (ho : r.files[i]? = some (.object o)) (hs : o.symbols[k]? = some s) (needs : s.needs = true) :
    ∃ g c f, r.table.find? s.name = some g ∧ g.chosen = some c ∧ r.files[c.file]? = some f ∧
      f.Defines c.symbol s.name := by
  obtain ⟨ss,sound,size,each⟩ := run_known ok
  obtain ⟨u,hu,lost,rfl⟩ := each i _ ho
  have hd : (⟨s.name,k,true,true⟩ : Demand) ∈ (o.summary lost).demands := by
    simp only [ObjectFile.summary,List.mem_toArray,List.mem_filterMap,List.mem_range]
    exact ⟨k,(Array.getElem?_eq_some_iff.mp hs).1,by
      simp only [hs,Option.filter_some,needs,ite_true,Option.map_some]⟩
  obtain ⟨g,c,t,hg,hc,ht,p,hp,name,symbol⟩ := Table.resolved sound none (List.mem_of_getElem? hu) hd rfl
  have lt : c.file < r.files.size := size ▸ (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨t',ht',d⟩ := each c.file _ (Array.getElem?_eq_getElem lt)
  cases ht.symm.trans ht'
  exact ⟨g,c,_,hg,hc,Array.getElem?_eq_getElem lt,by
    have := describes_offer d hp
    rw [symbol,name] at this
    exact this⟩

end PeLink
