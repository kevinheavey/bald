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
  -- Names of the linker's own file can come last.
  | .object o, s => ∃ lost, s = o.summary lost ∨ ∃ p, s = {o.summary lost with offers := (o.summary lost).offers.filter p}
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
    obtain ⟨lost,h⟩ := h
    replace ho : o ∈ (f.summary lost).offers := by
      rcases h with rfl | ⟨p,rfl⟩
      · exact ho
      · exact (Array.mem_filter.mp ho).1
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
    exact (Known.ask (h.push (f := .object f) ⟨_,.inl rfl⟩ ht) ok).1

private theorem Known.begin {r t : Resolved} {o : ObjectFile} {late : String → Bool} (h : Known r) (ok : r.begin o late = .ok t) : Known t := by
  obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
  cases ok
  exact h.push (f := .object o) ⟨_,.inr ⟨_,rfl⟩⟩ ht

/-- What `finish` does to a table: names that it goes through get a definition, and everything else is kept. -/
private theorem gives {rule : WeakRule} {xs : List (Offer Claim)} {t u : Table Claim} (exact_ : t.Exact)
    (ok : xs.foldlM (fun t x => t.put x.name (Resolved.give rule x)) t = .ok u) : u.Exact ∧ u.files = t.files ∧
      (∀ n g, t.find? n = some g → ∃ g', u.find? n = some g' ∧ (g.chosen.isSome → g'.chosen.isSome) ∧ (g.pulls → g'.pulls) ∧ (g.strict → g'.strict)) ∧
      (∀ x ∈ xs, ∃ g, u.find? x.name = some g ∧ g.chosen.isSome) ∧
      ∀ n g c, u.find? n = some g → g.chosen = some c → (∃ g', t.find? n = some g' ∧ g'.chosen = some c) ∨ ∃ x ∈ xs, x.name = n ∧ c.file = 0 ∧ c.symbol = x.symbol := by
  induction xs generalizing t with
  | nil => cases ok; exact ⟨exact_,rfl,fun n g h => ⟨g,h,id,id,id⟩,by simp,fun n g c h hc => .inl ⟨g,h,hc⟩⟩
  | cons x xs ih =>
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g',hf,look⟩ := Table.put_exact exact_ (fun g g' h => by cases h; split <;> rfl) one
    obtain ⟨eu,fu,keeps,all,from_⟩ := ih ev ok
    have some_ : g'.chosen.isSome := by
      cases hf
      split
      · rfl
      · rename_i no
        simp only [Bool.or_eq_true,not_or,Option.isNone_iff_eq_none] at no
        exact Option.isSome_iff_ne_none.mpr no.1
    refine ⟨eu,fu.trans fv,fun n g is => ?_,fun y mem => ?_,fun n g c is hc => ?_⟩
    · by_cases e : n = x.name
      · subst e
        rw [is] at hf
        obtain ⟨g'',h,a,b,c⟩ := keeps x.name g' (by simp [look])
        refine ⟨g'',h,fun _ => a some_,fun p => b ?_,fun p => c ?_⟩ <;> · cases hf; split <;> exact p
      · exact keeps n g (by rw [look,ite_eq_right e]; exact is)
    · rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨g'',h,a,_⟩ := keeps y.name g' (by simp [look])
        exact ⟨g'',h,a some_⟩
      · exact all y mem
    · rcases from_ n g c is hc with ⟨g1,h1,hc1⟩ | ⟨y,mem,h⟩
      · rw [look] at h1
        split at h1
        · rename_i e
          cases h1
          subst e
          cases hf
          split at hc1
          · cases hc1; exact .inr ⟨x,List.mem_cons_self,rfl,rfl,rfl⟩
          · cases old : t.find? x.name with
            | none => simp [old] at hc1
            | some g0 => exact .inl ⟨g0,rfl,by simpa [old] using hc1⟩
        · exact .inl ⟨g1,h1,hc1⟩
      · exact .inr ⟨y,List.mem_cons_of_mem _ mem,h⟩

/-- A symbol offers no less if no group has lost. -/
private theorem offer_free {o : ObjectFile} {lost : Std.HashSet Nat} {k : Nat} {x : Offer Claim} (h : o.offer lost k = some x) :
    o.offer {} k = some x := by
  unfold ObjectFile.offer at h ⊢
  cases hs : o.symbols[k]? with
  | none => simp [hs] at h
  | some s =>
    simp only [hs,Option.bind_eq_bind,Option.bind_some] at h ⊢
    split at h
    · cases h
    · rename_i isGlobal
      rw [ite_eq_right isGlobal]
      cases loc : s.location with
      | inside n =>
        simp only [loc] at h ⊢
        split at h <;> rename_i led <;> (try simp only [led])
        · exact h
        · split at h
          · cases h
          · simpa using h
      | _ => simpa only [loc] using h

private theorem Known.finish {r t : Resolved} {o : ObjectFile} (h : Known r) (first : r.files[0]? = some (.object o)) (ok : r.finish o = .ok t) :
    Known t := by
  obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨ss,sound,size,each⟩ := h
  obtain ⟨eu,fu,keeps,all,from_⟩ := gives sound.exact ht
  obtain ⟨s0,hs0,_⟩ := each 0 _ first
  -- From now on the first file says what it defines.
  have nonempty : 0 < ss.length := (List.getElem?_eq_some_iff.mp hs0).1
  have same : s0.demands = (o.summary {}).demands ∧ ∀ x ∈ s0.offers, x ∈ (o.summary {}).offers := by
    obtain ⟨s1,h1,lost,d⟩ := each 0 _ first
    cases hs0.symm.trans h1
    suffices s0.demands = (o.summary {}).demands ∧ ∀ x ∈ s0.offers, x ∈ (o.summary lost).offers by
      refine ⟨this.1,fun x mem => ?_⟩
      replace mem := this.2 x mem
      simp only [ObjectFile.summary,List.mem_toArray,List.mem_filterMap] at mem ⊢
      obtain ⟨k,small,is⟩ := mem
      exact ⟨k,small,offer_free is⟩
    rcases d with rfl | ⟨p,rfl⟩
    · exact ⟨rfl,fun _ mem => mem⟩
    · exact ⟨rfl,fun _ mem => (Array.mem_filter.mp mem).1⟩
  have at0 : (ss.set 0 (o.summary {}))[0]? = some (o.summary {}) := List.getElem?_set_self nonempty
  have others : ∀ i, i ≠ 0 → (ss.set 0 (o.summary {}))[i]? = ss[i]? := fun i ne => List.getElem?_set_ne (Ne.symm ne)
  have either : ∀ s ∈ ss.set 0 (o.summary {}), s = o.summary {} ∨ s ∈ ss := fun s mem => (List.mem_or_eq_of_mem_set mem).symm
  refine ⟨ss.set 0 (o.summary {}),⟨eu,by rw [fu,List.length_set]; exact sound.files,fun n g is c hc => ?_,fun s mem x hx => ?_,fun s mem d hd => ?_⟩,
    by rw [List.length_set]; exact size,fun i f hf => ?_⟩
  · have named := Table.find_name eu is
    rcases from_ n g c is hc with ⟨g0,h0,hc0⟩ | ⟨x,mem,name,file,row⟩
    · obtain ⟨s,hs,x,hx,name,row⟩ := sound.real n g0 h0 c hc0
      have named0 := Table.find_name sound.exact h0
      by_cases e : c.file = 0
      · rw [e] at hs ⊢
        cases hs0.symm.trans hs
        exact ⟨_,at0,x,same.2 x hx,by rw [name,named0,named],row⟩
      · exact ⟨s,by rw [others _ e]; exact hs,x,hx,by rw [name,named0,named],row⟩
    · exact ⟨_,by rw [file]; exact at0,x,Array.mem_toList_iff.mp mem,by rw [name,named],row.symm⟩
  · rcases either s mem with rfl | mem
    · exact all x (Array.mem_toList_iff.mpr hx)
    · obtain ⟨g,hg,some_⟩ := sound.offered s mem x hx
      obtain ⟨g',hg',a,_⟩ := keeps _ _ hg
      exact ⟨g',hg',a some_⟩
  · obtain ⟨s',mem',hd'⟩ : ∃ s' ∈ ss, d ∈ s'.demands := by
      rcases either s mem with rfl | mem
      · exact ⟨s0,List.mem_of_getElem? hs0,by rw [same.1]; exact hd⟩
      · exact ⟨s,mem,hd⟩
    obtain ⟨g,hg,a,b⟩ := sound.demanded s' mem' d hd'
    obtain ⟨g',hg',_,a',b'⟩ := keeps _ _ hg
    exact ⟨g',hg',a' ∘ a,b' ∘ b⟩
  · by_cases e : i = 0
    · subst e
      cases first.symm.trans hf
      exact ⟨_,at0,_,.inl rfl⟩
    · obtain ⟨s,hs,d⟩ := each i f hf
      exact ⟨s,by rw [others _ e]; exact hs,d⟩

/-- Files were loaded one after the other and names asked for, and nothing else was done to the table. How the files
were chosen does not matter. -/
inductive Resolved.Built : Resolved → Prop
  | start (lax : Bool) (weaks : WeakRule) : Built {lax, weaks}
  | load {r t : Resolved} {x : Input} (built : Built r) (ok : r.load x = .ok t) : Built t
  | begin {r t : Resolved} {o : ObjectFile} {late : String → Bool} (built : Built r) (new : r.files = #[]) (ok : r.begin o late = .ok t) : Built t
  | finish {r t : Resolved} {o : ObjectFile} (built : Built r) (own : r.own = true) (first : r.files[0]? = some (.object o)) (ok : r.finish o = .ok t) : Built t
  | ask {r t : Resolved} {names : List String} (built : Built r) (ok : r.ask names = .ok t) : Built t
  | other {r : Resolved} (built : Built r) (roots : List String) (automatic : Std.HashSet Nat) (wanted : List String) :
      Built {r with roots, automatic, wanted}

private theorem Resolved.Built.known {r : Resolved} (h : r.Built) : Known r := by
  induction h with
  | start => exact ⟨[],Table.empty_sound,rfl,by simp⟩
  | load _ ok ih => exact ih.load ok
  | begin _ _ ok ih => exact ih.begin ok
  | finish _ _ first ok ih => exact ih.finish first ok
  | ask _ ok ih => exact (ih.ask ok).1
  | other _ _ _ _ ih => exact ih

private theorem load_built {c d : Choosing} {x : Input} {asked : List Nat} (h : c.resolved.Built)
    (ok : c.load x = .ok (d,asked)) : d.resolved.Built := by
  obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
  have := Resolved.Built.load h hr
  cases x <;> cases ok
  · exact .other this _ _ _
  all_goals exact this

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

private theorem substituteReady_built {there : Choosing → String → Bool} {names : List (String × String)} {c d : Choosing} {asked : List Nat} (h : c.resolved.Built)
    (ok : c.substituteReady there names = .ok (d,asked)) : d.resolved.Built := by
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

theorem step_built (c : Choosing) (t : Task) (d : Choosing) (asked : List Nat) (h : c.resolved.Built)
    (ok : c.step t = .ok (d,asked)) : d.resolved.Built := by
  cases t with
  | load x => exact load_built h ok
  | offer => cases ok; exact h
  | libraries => cases ok; exact .other h _ _ _
  | ask names =>
    obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
    cases ok
    exact .ask h hr
  | offered names =>
    obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
    cases ok
    exact .ask h hr
  | ready | chains =>
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    exact substituteReady_built h ok
  | guesses => exact substitute_built h ok
  | automatic => refine supply_built ?_ ok; exact .other h _ _ _
  | own =>
    simp only [Choosing.step] at ok
    split at ok
    · rename_i own first
      obtain ⟨r,hr,ok⟩ := bind_ok.mp ok
      cases ok
      exact .finish h own first hr
    · cases ok; exact h
  | locals => exact supply_built h ok

theorem walk_built {c d : Choosing} {pool rest : Pool Task} {work : List Task} (h : c.resolved.Built)
    (ok : Choosing.walk.run c pool work = .ok (d,rest)) : d.resolved.Built :=
  Walk.run_keep (P := fun c => c.resolved.Built) ok step_built h

theorem settle_built {offered : List String} {fuel : Nat} {last : Bool} {c : Choosing} {pool : Pool Task} {work : List Task} {r : Resolved}
    (h : c.resolved.Built) (ok : c.settle offered fuel last pool work = .ok r) : r.Built := by
  induction fuel generalizing c pool work last with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨⟨d,_⟩,round,ok⟩ := bind_ok.mp ok
    have built := step_built _ _ _ _ h round
    dsimp only at ok
    split at ok
    · obtain ⟨⟨_,_⟩,ran,ok⟩ := bind_ok.mp ok
      cases ok
      exact walk_built built ran
    · obtain ⟨⟨e,_⟩,asks,ok⟩ := bind_ok.mp ok
      have built := step_built _ _ _ _ built asks
      dsimp only at ok
      split at ok <;>
      · obtain ⟨⟨_,_⟩,ran,ok⟩ := bind_ok.mp ok
        exact ih (walk_built built ran) ok

theorem Resolved.run_built {q : Request} {r : Resolved} (ok : Resolved.run q = .ok r) : r.Built := by
  obtain ⟨first,own,ok⟩ := bind_ok.mp ok
  have start : first.Built := by
    cases o : q.own with
    | none => rw [o] at own; cases own; exact .start _ _
    | some => rw [o] at own; exact .begin (late := fun _ => true) (.start _ _) rfl own
  obtain ⟨⟨_,_⟩,one,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,two,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,three,ok⟩ := bind_ok.mp ok
  exact settle_built (step_built _ _ _ _ (walk_built (walk_built start one) two) three) ok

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

/-- The table finds each name. -/
theorem Resolved.Built.finds {r : Resolved} (built : r.Built) : r.table.Exact := by
  obtain ⟨_,sound,_⟩ := built.known
  exact sound.exact

/-- Each symbol that a file needs from elsewhere, if its name is not left undefined, has a definition with its name in a file of the link. -/
theorem Resolved.Built.exact {r : Resolved} (built : r.Built)
    {i k : Nat} {o : ObjectFile} {s : Symbol} (ho : r.files[i]? = some (.object o)) (hs : o.symbols[k]? = some s)
    (needs : s.needs = true) (there : s.name ∉ r.table.undefined) :
    ∃ g c f, r.table.find? s.name = some g ∧ g.chosen = some c ∧ r.files[c.file]? = some f ∧
      f.Defines c.symbol s.name := by
  obtain ⟨ss,sound,size,each⟩ := built.known
  obtain ⟨u,hu,lost,which⟩ := each i _ ho
  have hd : (⟨s.name,k,true,true⟩ : Demand) ∈ u.demands := by
    rw [show u.demands = (o.summary lost).demands by rcases which with rfl | ⟨_,rfl⟩ <;> rfl]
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
