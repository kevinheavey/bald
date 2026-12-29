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
    (d : Describes f s) (ok : r.table.add r.join s = .ok table) :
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

private theorem Known.load {r t : Resolved} {x : Input} (h : Known r) (ok : r.load x = .ok t) : Known t := by
  cases x with
  | other | archive => cases ok
  | «import» f =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    cases ok
    exact h.push rfl ht
  | object f =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    exact (Known.ask (h.push (f := .object f) ⟨_,rfl⟩ ht) ok).1

/-- Files were loaded one after the other and names asked for, and nothing else was done to the table. How the files
were chosen does not matter. -/
inductive Resolved.Built : Resolved → Prop
  | start (lax : Bool) (weaks : WeakRule) : Built {lax, weaks}
  | load {r t : Resolved} {x : Input} (built : Built r) (ok : r.load x = .ok t) : Built t
  | ask {r t : Resolved} {names : List String} (built : Built r) (ok : r.ask names = .ok t) : Built t
  | other {r : Resolved} (built : Built r) (roots : List String) (automatic : Std.HashSet Nat) : Built {r with roots, automatic}

private theorem Resolved.Built.known {r : Resolved} (h : r.Built) : Known r := by
  induction h with
  | start => exact ⟨[],Table.empty_sound,rfl,by simp⟩
  | load _ ok ih => exact ih.load ok
  | ask _ ok ih => exact (ih.ask ok).1
  | other _ _ _ ih => exact ih

private theorem load_built {c d : Choosing} {x : Input} {asked : List Nat} (h : c.resolved.Built)
    (ok : c.load x = .ok (d,asked)) : d.resolved.Built := by
  obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
  have := Resolved.Built.load h hr
  cases x <;> cases ok <;> exact this

theorem substitute_built {names : List (String × String)} {c d : Choosing} {asked : List Nat} (h : c.resolved.Built)
    (ok : c.substitute names = .ok (d,asked)) : d.resolved.Built := by
  induction names generalizing c asked with
  | nil => cases ok; exact h
  | cons a as ih =>
    unfold Choosing.substitute at ok
    split at ok
    · obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
      cases ok
      exact ih (load_built h he) hf
    · exact ih h ok

private theorem substituteReady_built {names : List (String × String)} {c d : Choosing} {asked : List Nat} (h : c.resolved.Built)
    (ok : c.substituteReady names = .ok (d,asked)) : d.resolved.Built := by
  induction names generalizing c asked with
  | nil => cases ok; exact h
  | cons a as ih =>
    unfold Choosing.substituteReady at ok
    split at ok
    · obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
      cases ok
      exact ih (load_built h he) hf
    · exact ih h ok

private theorem supply_built {file : String → ObjectFile} {names : List String} {c d : Choosing} {asked : List Nat}
    (h : c.resolved.Built) (ok : c.supply file names = .ok (d,asked)) : d.resolved.Built := by
  induction names generalizing c asked with
  | nil => cases ok; exact h
  | cons n ns ih =>
    obtain ⟨⟨e,_⟩,he,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨f,_⟩,hf,ok⟩ := bind_ok.mp ok
    cases ok
    exact ih (load_built h he) hf

private theorem step_built (c : Choosing) (t : Task) (d : Choosing) (asked : List Nat) (h : c.resolved.Built)
    (ok : Choosing.walk.step c t = .ok (d,asked)) : d.resolved.Built := by
  cases t with
  | load x => exact load_built h ok
  | offer | libraries => cases ok; exact h
  | ask names =>
    obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
    cases ok
    exact .ask h hr
  | alternates last =>
    cases last
    · obtain ⟨⟨_,_⟩,one,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨_,_⟩,two,ok⟩ := bind_ok.mp ok
      cases ok
      exact substitute_built (substituteReady_built h one) two
    · obtain ⟨⟨_,_⟩,one,ok⟩ := bind_ok.mp ok
      obtain ⟨⟨_,_⟩,two,ok⟩ := bind_ok.mp ok
      cases ok
      exact substitute_built (substitute_built h one) two
  | ready => exact substituteReady_built h ok
  | automatic => refine supply_built ?_ ok; exact .other h _ _
  | locals => exact supply_built h ok

theorem walk_built {c d : Choosing} {pool rest : Pool Task} {work : List Task} (h : c.resolved.Built)
    (ok : Choosing.walk.run c pool work = .ok (d,rest)) : d.resolved.Built :=
  Walk.run_keep (P := fun c => c.resolved.Built) ok step_built h

theorem settle_built {fuel : Nat} {c : Choosing} {pool : Pool Task} {r : Resolved} (h : c.resolved.Built)
    (ok : c.settle fuel pool = .ok r) : r.Built := by
  induction fuel generalizing c pool with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨⟨_,_⟩,he,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨_,_⟩,hd,ok⟩ := bind_ok.mp ok
    have := walk_built (walk_built h he) hd
    dsimp only at ok
    split at ok
    · exact ih this ok
    · obtain ⟨⟨_,_⟩,he,ok⟩ := bind_ok.mp ok
      have := walk_built this he
      dsimp only at ok
      split at ok
      · exact ih this ok
      · obtain ⟨⟨_,_⟩,he,ok⟩ := bind_ok.mp ok
        cases ok
        exact walk_built this he

theorem Resolved.run_built {q : Request} {r : Resolved} (ok : Resolved.run q = .ok r) : r.Built := by
  have start : Resolved.Built {lax := q.lax, weaks := q.weaks} := .start _ _
  obtain ⟨⟨_,_⟩,one,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,two,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,three,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,four,ok⟩ := bind_ok.mp ok
  exact settle_built (walk_built (walk_built (walk_built (walk_built start one) two) three) four) ok

theorem Resolved.choose_built {fuel : Nat} {q : Request} {r : Resolved} (ok : Resolved.choose q fuel = .ok r) : r.Built := by
  induction fuel generalizing q with
  | zero => cases ok
  | succ fuel ih =>
    unfold Resolved.choose at ok
    split at ok
    · rename_i done; cases ok; exact run_built done
    · split at ok
      · cases ok
      rename_i done
      split at ok
      · split at ok <;> cases ok
        exact run_built done
      · exact ih ok

/-- Each symbol that a file needs from elsewhere, if its name is not left undefined, has a definition with its name in a file of the link. -/
theorem Resolved.Built.exact {r : Resolved} (built : r.Built)
    {i k : Nat} {o : ObjectFile} {s : Symbol} (ho : r.files[i]? = some (.object o)) (hs : o.symbols[k]? = some s)
    (needs : s.needs = true) (there : s.name ∉ r.table.undefined) :
    ∃ g c f, r.table.find? s.name = some g ∧ g.chosen = some c ∧ r.files[c.file]? = some f ∧
      f.Defines c.symbol s.name := by
  obtain ⟨ss,sound,size,each⟩ := built.known
  obtain ⟨u,hu,lost,rfl⟩ := each i _ ho
  have hd : (⟨s.name,k,true,true⟩ : Demand) ∈ (o.summary lost).demands := by
    simp only [ObjectFile.summary,List.mem_toArray,List.mem_filterMap,List.mem_range]
    exact ⟨k,(Array.getElem?_eq_some_iff.mp hs).1,by
      simp only [hs,Option.filter_some,needs,ite_true,Option.map_some]⟩
  obtain ⟨g,c,t,hg,hc,ht,p,hp,name,symbol⟩ := Table.defined sound (List.mem_of_getElem? hu) hd rfl there
  have lt : c.file < r.files.size := size ▸ (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨t',ht',d⟩ := each c.file _ (Array.getElem?_eq_getElem lt)
  cases ht.symm.trans ht'
  exact ⟨g,c,_,hg,hc,Array.getElem?_eq_getElem lt,by
    have := describes_offer d hp
    rw [symbol,name] at this
    exact this⟩

end PeLink
