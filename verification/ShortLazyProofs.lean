import ShortSelectProofs
import ShortLazyEarly

/-! Static archive selection in LLD mode. The reference's rules have no fuel.
Charge each nested fetch to a previously untaken member. -/
namespace Short.Ahead
open SystemLink (Choosing)
open SystemLink.Lazy
open CoreLink (letters Summary Demand)
open Std

def supplies (n : Name) (m : Candidate) : Bool :=
  m.1.symbols.any fun s => s.name == n && s.bind != 0 && s.place != 0

def strongRef (n : Name) (o : Object) : Bool :=
  o.symbols.any fun s => s.name == n && s.bind != 0 && s.bind != 2 && s.place == 0

def firstRef (n : Name) (o : Object) : Option Bool :=
  (o.symbols.find? fun s => s.name == n && s.bind != 0 && (false || s.place == 0)).map fun s =>
    if s.place == 0 then s.bind != 2 else s.value != 2

/-- An ordinary object. A weak undefined row cannot hide a later strong
reference of the same name from the short search. -/
structure Plain (o : Object) : Prop where
  static : isLibrary o = false
  consistent : ∀ n, firstRef n o = some true ↔ strongRef n o = true

private theorem needed_static {x : Inputs} (all : ∀ o ∈ x, Plain o) (a : List Name) (n : Name) :
    needed a x n = true ↔ a.contains n = true ∨ x.any (strongRef n) = true := by
  have libs : (x.toList.filterMap fun o => if isLibrary o != true then none else
      (o.symbols.find? fun s => s.name == n && s.bind != 0 && (true || s.place == 0)).map fun s =>
        if s.place == 0 then s.bind != 2 else s.value != 2) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro o ho
    simp [(all o (by simpa using ho)).static]
  unfold needed
  dsimp only
  rw [libs]
  simp only [List.head?_nil,reduceCtorEq,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,and_false,or_false,
    List.contains_iff_mem,List.mem_filterMap,Array.any_eq_true',Array.mem_toList_iff]
  apply or_congr_right
  exact exists_congr fun o => and_congr_right fun ho => by
    rw [ite_eq_right (by simp [(all o ho).static])]
    simpa only [firstRef,beq_iff_eq] using (all o ho).consistent n

private theorem strongest_zero (x : Inputs) (n : Name) :
    strongest x n = 0 ↔ (List.range x.size).all (fun i =>
      x[i]!.symbols.all fun s => s.name != n || strength x i s == 0) = true := by
  have rows (i : Nat) (ss : List Symbol) (k : Nat) :
      ss.foldl (fun k s => if s.name = n then max k (strength x i s) else k) k = 0 ↔
      k = 0 ∧ ss.all (fun s => s.name != n || strength x i s == 0) = true := by
    induction ss generalizing k with
    | nil => simp
    | cons s ss ih =>
      rw [List.foldl_cons,ih]
      by_cases h : s.name = n <;> simp [h,Nat.max_eq_zero_iff,and_assoc]
  unfold strongest
  suffices ∀ (is : List Nat) (k : Nat),
      is.foldl (fun k i => x[i]!.symbols.foldl (fun k s => if s.name = n then max k (strength x i s) else k) k) k = 0 ↔
      k = 0 ∧ is.all (fun i => x[i]!.symbols.all fun s => s.name != n || strength x i s == 0) = true by
    simpa using this (List.range x.size) 0
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
    intro k
    rw [List.foldl_cons,ih,← Array.foldl_toList,rows]
    simp [and_assoc]

theorem waiting {x : Inputs} (all : ∀ o ∈ x, Plain o) (a : List Name) (n : Name) :
    awaited a x n = missing a x n := by
  rw [Bool.eq_iff_iff,awaited,Bool.and_eq_true,beq_iff_eq,strongest_zero,needed_static all,missing,
    Bool.and_eq_true,Bool.or_eq_true,and_comm]
  rfl

variable [Tag]

/-- Local checks on a single input, before selection. -/
structure File (m : Candidate) (d : SystemLink.Candidate) : Prop extends Fits m d where
  plain : Plain m.1
  listed : ∀ n, supplies (letters n) m = true ↔ n ∈ d.listed
  names : ∀ s ∈ m.1.symbols, s.bind ≠ 0 → ∃ n, s.name = letters n
  mentions : m.1.needs = (SystemLink.Lazy.mentions d).map letters
  bound : d.summary.demands.size ≤ m.1.symbols.size

variable {base : Summary SystemLink.Claim} {needs : List Demand} {a : List Name}

/-- The marks are indexed by position, even when two members are identical. -/
structure Match (base : Summary SystemLink.Claim) (needs : List Demand) (z : Search) (s : State) : Prop where
  loaded : Stands base needs z.1 s.chosen
  plain : ∀ o ∈ z.1, Plain o
  size : z.2.length = s.members.size
  member : ∀ i (h : i < z.2.length), ∃ d, s.members[i]? = some d ∧
    File (z.2[i].1,false) d ∧ z.2[i].2 = s.taken.contains i
  index : ∀ n, z.2.findIdx? (supplies (letters n)) = s.offers[n]?
  fresh : ∀ i, s.members.size ≤ i → s.taken.contains i = false

def cost (s : State) := owed s.taken.contains 0 s.members.toList

variable {z : Search} {s u t : State} {d : SystemLink.Candidate} {m : Candidate}

theorem enters (h : Match base needs z s) (q : Asked a base needs) (f : File m d) :
    (m.2 || m.1.symbols.any fun y => y.bind != 0 && y.place != 0 && awaited a z.1 y.name) = s.wants d := by
  obtain ⟨es,like,past,_⟩ := h.loaded
  have eq (n : String) : awaited a z.1 (letters n) = true ↔ (s.chosen.table.find? n).any CoreLink.Global.missing = true := by
    rw [waiting h.plain,missing_iff like q,past.open_iff]
  obtain ⟨g,rfl,_⟩ := f.shape
  rw [Bool.eq_iff_iff]
  simp only [State.wants,Bool.or_eq_true,Array.any_eq_true',List.any_eq_true,Bool.and_eq_true,bne_iff_ne]
  apply or_congr_right
  constructor
  · rintro ⟨y,hy,⟨b,p⟩,w⟩
    obtain ⟨n,e⟩ := f.names y hy b
    rw [e] at w
    exact ⟨n,(f.listed n).mp (by simp only [supplies,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne]; exact ⟨y,hy,⟨e,b⟩,p⟩),(eq n).mp w⟩
  · rintro ⟨n,hn,w⟩
    have l := (f.listed n).mpr hn
    simp only [supplies,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at l
    obtain ⟨y,hy,⟨e,b⟩,p⟩ := l
    exact ⟨y,hy,⟨b,p⟩,e.symm ▸ (eq n).mpr w⟩

theorem load (h : Match base needs z s) (f : File m d) (ok : s.load d = .ok u) :
    Match base needs (z.1.push m.1,z.2) u ∧ cost u = cost s := by
  simp only [State.load,State.split_exact,CoreLink.bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨c,loaded,rfl⟩ := ok
  refine ⟨⟨load_stands h.loaded f.toFits loaded,?_,h.size,h.member,h.index,h.fresh⟩,rfl⟩
  intro o ho
  exact (Array.mem_push.mp ho).elim (h.plain o) (fun e => e.symm ▸ f.plain)

theorem keep (h : Match base needs z s) (f : File m d) (no : s.wants d = false) (ok : add 0 s d = .ok u) :
    Match base needs (z.1,z.2 ++ [(m.1,false)]) u ∧ cost u = cost s + d.summary.demands.size := by
  obtain ⟨g,rfl,_⟩ := f.shape
  have flag : m.2 = false := (Bool.or_eq_false_iff.mp no).1
  unfold add at ok
  rw [no] at ok
  cases ok
  let d := SystemLink.Candidate.object g m.2 (g.summary {})
  have sz := h.size
  refine ⟨⟨h.loaded,h.plain,by simp [sz],?_,?_,?_⟩,?_⟩
  · intro i hi
    by_cases lt : i < z.2.length
    · obtain ⟨v,hv,fit,mark⟩ := h.member i lt
      rw [List.getElem_append_left lt]
      exact ⟨v,by rw [Array.getElem?_push,ite_eq_right (show i ≠ s.members.size by omega)]; exact hv,fit,mark⟩
    · simp only [List.length_append,List.length_singleton] at hi
      have e : i = z.2.length := by omega
      subst i
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      have fit : File (m.1,false) d := by rw [← flag]; exact f
      exact ⟨d,by simp [sz,d],fit,by rw [sz,h.fresh _ (Nat.le_refl _)]⟩
  · intro n
    change _ = (d.listed.foldl (fun t k => t.insertIfNew k s.members.size) s.offers)[n]?
    rw [offers_fold,List.findIdx?_append,h.index,sz,List.findIdx?_cons]
    have same : supplies (letters n) (m.1,false) = true ↔ n ∈ d.listed := f.listed n
    by_cases mem : n ∈ s.offers
    · simp [mem]
    · rw [HashMap.getElem?_eq_none mem,ite_eq_right mem]
      by_cases e : n ∈ d.listed <;> simp [same,e]
  · intro i hi
    apply h.fresh
    simp only [Array.size_push] at hi
    omega
  · change owed s.taken.contains 0 (s.members.push d).toList = _
    rw [Array.toList_push,owed_append,Array.length_toList,Nat.zero_add,h.fresh _ (Nat.le_refl _)]
    rfl

theorem mark {i : Nat} (h : Match base needs z s) (lt : i < z.2.length)
    (at_ : s.members[i]? = some d) (free : s.taken.contains i = false) :
    let u := {s with taken := s.taken.insert i}
    Match base needs (z.1,z.2.set i (z.2[i].1,true)) u ∧ cost u + d.summary.demands.size = cost s := by
  have sz := h.size
  have ins (j : Nat) : (s.taken.insert i).contains j = (s.taken.contains j || j == i) := by
    rw [HashSet.contains_insert,Bool.or_comm]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,eq_comm]
  refine ⟨⟨h.loaded,h.plain,by simp [sz],?_,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨v,hv,fit,held⟩ := h.member j (by simpa using hj)
    rw [List.getElem_set]
    by_cases e : i = j
    · subst j
      exact ⟨v,hv,by simpa using fit,by simp⟩
    · exact ⟨v,hv,by simpa [e] using fit,by simp [e,ins,Ne.symm e,held]⟩
  · intro n
    have project (p : Pool) : p.findIdx? (supplies (letters n)) =
        (p.map Prod.fst).findIdx? (fun o => supplies (letters n) (o,false)) := by rw [List.findIdx?_map]; rfl
    rw [← h.index,project,project z.2,List.map_set]
    have e := List.set_getElem_self (as := z.2.map Prod.fst) (i := i) (by simpa using lt)
    rw [List.getElem_map] at e
    rw [e]
  · intro j hj
    change s.members.size ≤ j at hj
    simp [ins,h.fresh j hj,show j ≠ i by omega]
  · exact owed_take (i := 0) (k := i) (t := s.taken.contains) (u := (s.taken.insert i).contains)
      (xs := s.members.toList) (by simpa using at_) (by simpa using free) (by simpa using ins)

def AskedFor (a : List Name) (x : Inputs) (ns : List String) :=
  ∀ n ∈ ns, letters n ∈ a ∨ ∃ o ∈ x, letters n ∈ o.needs

theorem moreNames (f : File m d) {x : Inputs} {ns : List String} (was : AskedFor a x ns) :
    AskedFor a (x.push m.1) (SystemLink.Lazy.mentions d ++ ns) := by
  intro n hn
  rcases List.mem_append.mp hn with hn | hn
  · exact .inr ⟨_,Array.mem_push_self ..,by rw [f.mentions]; exact List.mem_map_of_mem hn⟩
  · exact (was n hn).imp_right fun ⟨o,ho,h⟩ => ⟨o,Array.mem_push.mpr (.inl ho),h⟩

theorem demanded (h : Match base needs z s) (q : Asked a base needs) {n : String}
    (ask : letters n ∈ a ∨ ∃ o ∈ z.1, letters n ∈ o.needs) :
    missing [letters n] z.1 (letters n) = (s.chosen.table.find? n).any CoreLink.Global.missing := by
  obtain ⟨es,like,past,_⟩ := h.loaded
  have yes : (a.contains (letters n) || z.1.any (strongRef (letters n))) = true := by
    rw [Bool.or_eq_true,List.contains_iff_mem,Array.any_eq_true']
    apply ask.imp_right
    rintro ⟨o,ho,mem⟩
    refine ⟨o,ho,?_⟩
    simp only [Object.needs,List.mem_map,List.mem_filter,Array.mem_toList_iff,Bool.and_eq_true] at mem
    obtain ⟨y,⟨hy,⟨b,w⟩,p⟩,e⟩ := mem
    exact Array.any_eq_true'.mpr ⟨y,hy,by simp [e,b,w,p]⟩
  rw [Bool.eq_iff_iff,past.open_iff,← missing_iff like q]
  unfold missing
  unfold strongRef at yes
  rw [yes]
  simp

theorem pulls (q : Asked a base needs) {ns : List String} (run : Pulls s ns t) (h : Match base needs z s)
    (asked : AskedFor a z.1 ns) {fuel : Nat} (enough : ns.length + cost s ≤ fuel) :
    Match base needs (fetch fuel z (ns.map letters)) t ∧ cost t ≤ cost s := by
  induction run generalizing z fuel with
  | done =>
    cases fuel <;> simp [fetch,h]
  | @pass s t n ns no _ ih =>
    simp only [List.length_cons] at enough
    cases fuel with
    | zero => omega
    | succ k =>
      have rest := ih h (fun y hy => asked y (List.mem_cons_of_mem _ hy)) (fuel := k) (by omega)
      have eq := demanded h q (asked n List.mem_cons_self)
      rcases z with ⟨x,p⟩
      rw [List.map_cons,fetch]
      have idx : p.findIdx? (supplies (letters n)) = s.offers[n]? := h.index n
      unfold supplies at idx
      rw [idx]
      cases hi : s.offers[n]? with
      | none => exact rest
      | some i =>
        rw [hi] at idx
        obtain ⟨lt,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
        obtain ⟨v,hv,_,held⟩ := h.member i lt
        have skip : (p[i]!.2 || !missing [letters n] x (letters n)) = true := by
          rw [getElem!_pos p i lt,held,eq]
          unfold State.offer at no
          cases e : (s.chosen.table.find? n).any CoreLink.Global.missing <;>
            cases b : s.taken.contains i <;> simp [e,b,hi,hv] at no ⊢
        simp only [skip,ite_true]
        exact rest
  | @take s u t n ns i d some_ ok _ ih =>
    simp only [List.length_cons] at enough
    cases fuel with
    | zero => omega
    | succ k =>
      have eq := demanded h q (asked n List.mem_cons_self)
      unfold State.offer at some_
      split at some_
      · cases some_
      rename_i yes
      split at some_
      · cases some_
      rename_i j hj
      split at some_
      · cases some_
      rename_i free
      simp only [Option.map_eq_some_iff,Prod.mk.injEq] at some_
      obtain ⟨v,hv,rfl,rfl⟩ := some_
      rcases z with ⟨x,p⟩
      have idx : p.findIdx? (supplies (letters n)) = some j := (h.index n).trans hj
      obtain ⟨lt,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
      obtain ⟨w,hw,f,held⟩ := h.member j lt
      rw [hv] at hw
      cases hw
      have skip : (p[j]!.2 || !missing [letters n] x (letters n)) = false := by
        rw [getElem!_pos p j lt,held,eq]
        simp_all only [Bool.not_eq_true',Bool.not_true,Bool.false_or]
      obtain ⟨next,same⟩ := load h f ok
      have members : u.members = s.members ∧ u.taken = s.taken := by
        simp only [State.load,State.split_exact,CoreLink.bind_ok,pure,Except.pure,Except.ok.injEq] at ok
        obtain ⟨_,_,rfl⟩ := ok
        exact ⟨rfl,rfl⟩
      obtain ⟨taken,paid⟩ := mark next lt (d := v) (by rw [members.1,hv]) (by rw [members.2]; simpa using free)
      have asks := moreNames f (x := x) (ns := ns) (a := a) (fun y hy => asked y (List.mem_cons_of_mem _ hy))
      obtain ⟨out,le⟩ := ih taken asks (fuel := k) (by rw [List.length_append]; have := mentions_le v; omega)
      unfold supplies at idx
      rw [List.map_cons,fetch,idx]
      simp only [skip,Bool.false_eq_true,ite_false]
      rw [getElem!_pos p j lt]
      rw [List.map_append,← f.mentions] at out
      exact ⟨out,by omega⟩

def step (a : List Name) (fuel : Nat) : Search → Candidate → Search := fun (x,p) m =>
  if m.2 || m.1.symbols.any fun y => y.bind != 0 && y.place != 0 && awaited a x y.name then
    fetch fuel (x.push m.1,p) m.1.needs
  else (x,p ++ [(m.1,false)])

def budget (ms : Pool) := (ms.map (·.1.symbols.size)).sum

theorem safe_step (h : Match base needs z s) (safe : Safe a z) (fuel : Nat) (m : Candidate) :
    Safe a (step a fuel z m) := by
  rcases z with ⟨x,p⟩
  simp only [step]
  split
  · exact safe_fetch (safe_push safe _) _ _
  next no =>
    intro v hv y hy b pl ha
    rcases List.mem_append.mp hv with hv | hv
    · exact safe v hv y hy b pl ha
    cases List.mem_singleton.mp hv
    apply Bool.eq_false_iff.mpr
    intro yes
    apply no
    rw [Bool.or_eq_true,Array.any_eq_true']
    exact .inr ⟨y,hy,by simp [waiting h.plain,missing,b,pl,ha] at yes ⊢; exact yes⟩

theorem reads (q : Asked a base needs) {ds : List SystemLink.Candidate} {ms : Pool}
    (run : Reads s ds t) (files : SystemLink.Choosing.Pairs File ms ds) (h : Match base needs z s)
    (safe : Safe a z) {fuel : Nat} (enough : cost s + budget ms ≤ fuel) :
    Match base needs (ms.foldl (step a fuel) z) t ∧ cost t ≤ cost s + budget ms ∧ Safe a (ms.foldl (step a fuel) z) := by
  induction run generalizing z ms with
  | done => cases files; exact ⟨h,Nat.le_refl _,safe⟩
  | @load s u v t d ds yes ok pulled _ ih =>
    cases files with
    | @cons m _ _ _ f rest =>
      have bound := f.bound
      simp only [budget,List.map_cons,List.sum_cons] at enough ⊢
      obtain ⟨next,same⟩ := load h f ok
      have asks := moreNames f (ns := []) (x := z.1) (a := a) (by simp [AskedFor])
      rw [List.append_nil] at asks
      obtain ⟨after,le⟩ := pulls q pulled next asks (fuel := fuel) (by have := mentions_le d; omega)
      have safe' := safe_step h safe fuel m
      have eq' : step a fuel z m = fetch fuel (z.1.push m.1,z.2) m.1.needs := by
        rcases z with ⟨x,p⟩; simp only [step]; rw [enters h q f,yes]; rfl
      rw [List.foldl_cons,eq',f.mentions]
      rw [eq',f.mentions] at safe'
      obtain ⟨done,b,kept⟩ := ih rest after safe' (by unfold budget; omega)
      unfold budget at b
      exact ⟨done,by omega,kept⟩
  | @offer s u t d ds no ok _ ih =>
    cases files with
    | @cons m _ _ _ f rest =>
      have bound := f.bound
      simp only [budget,List.map_cons,List.sum_cons] at enough ⊢
      obtain ⟨next,eq⟩ := keep h f no ok
      have safe' := safe_step h safe fuel m
      have eq' : step a fuel z m = (z.1,z.2 ++ [(m.1,false)]) := by
        rcases z with ⟨x,p⟩; simp only [step]; rw [enters h q f,no]; rfl
      rw [List.foldl_cons,eq']
      rw [eq'] at safe'
      obtain ⟨done,b,kept⟩ := ih rest next safe' (by unfold budget; omega)
      unfold budget at b
      exact ⟨done,by omega,kept⟩

omit [Tag] in
/-- The two-pass driver keeps all static inputs, so it runs only one search. -/
theorem one_pass {r : SystemLink.Request} {xs : List SystemLink.Input}
    (static : ∀ i ∈ xs.flatMap flatten, ∀ l b, i ≠ .shared l b)
    {out : SystemLink.Resolved × Option SystemLink.Scripted.Source} (ok : run r xs = .ok out) :
    ∃ c, SystemLink.Lazy.pass r (xs.flatMap flatten) = .ok c ∧ out = r.finish (r.collect c) := by
  unfold run at ok
  generalize xs.flatMap flatten = ys at *
  have all : (ys.map fun | .shared l _ => SystemLink.Input.shared l false | x => x) = ys := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    cases i with
    | shared l b => exact absurd rfl (static _ hi l b)
    | _ => rfl
  dsimp only at ok
  erw [all] at ok
  obtain ⟨c,first,ok⟩ := CoreLink.bind_ok.mp ok
  have kept : (ys.filter fun | .shared l _ => SystemLink.Lazy.needed (r.collect c) l || firm ys l | _ => true) = ys := by
    apply List.filter_eq_self.mpr
    intro i hi
    cases i with
    | shared l b => exact absurd rfl (static _ hi l b)
    | _ => rfl
  erw [kept,ite_eq_left (by simp)] at ok
  exact ⟨c,first,SystemLink.Lazy.close_ok (by simpa using ok)⟩

/-- Search from the flattened input candidates. No wrapping or library retry.
The reference repeats early names after the late roots. These requests are redundant. -/
theorem reference_selects {r : SystemLink.Request} {xs : List SystemLink.Input}
    (static : ∀ i ∈ xs.flatMap flatten, ∀ l b, i ≠ .shared l b)
    (plain : r.assigned = []) (early : ∀ n : String, letters n ∈ a ↔ n ∈ r.wanted ∧ n ∈ r.early)
    {late extra : List String} (roots : r.wanted = late ++ extra) (again : extra ⊆ r.early)
    {ms : Pool} (files : SystemLink.Choosing.Pairs File ms ((xs.flatMap flatten).flatMap fun x => (x.pools r.supplied).flatten))
    {out : SystemLink.Resolved × Option SystemLink.Scripted.Source} (ok : run r xs = .ok out) :
    let x := (selectAhead a (late.map letters) [] ms).1
    ∃ c es, c.History r.base r.needs es ∧ Numbered c ∧ out = r.finish (r.collect c) ∧ Like x es ∧
      c.files.size = x.size ∧ ∀ i < x.size, Labelled x[i]! c.files[i]! := by
  obtain ⟨c,pass_,eq⟩ := one_pass static ok
  obtain ⟨_,_,_,⟨b,e,s,t,u,start,first,scan,last,pull_,rfl⟩,_⟩ := pass_chooses pass_
  obtain ⟨past,_,_⟩ := SystemLink.Request.begin_history start
  have past : Choosing.History r.base r.firstNeeds {b with table := e} [] := by simpa using past.need first
  have init : Match r.base r.firstNeeds (#[],[]) {chosen := {b with table := e}} := by
    refine ⟨⟨[],⟨rfl,by simp⟩,past,?_⟩,by simp,rfl,by simp,by simp,by simp⟩
    intro i f ha
    have := past.length
    have := (Array.getElem?_eq_some_iff.mp ha).1
    simp only [List.length_nil] at *
    omega
  have before : Asked a r.base r.firstNeeds := by
    refine ⟨by simp [SystemLink.Request.base,plain],fun n => ?_⟩
    rw [early]
    simp [SystemLink.Request.firstNeeds]
    constructor
    · rintro ⟨_,⟨k,mem,rfl⟩,rfl,_⟩; exact mem
    · intro mem; exact ⟨_,⟨n,mem,rfl⟩,rfl,rfl⟩
  let fuel := 1 + (late.map letters).length + 3 * ([] : List Name).length + budget ms
  obtain ⟨h,le,safe⟩ := reads before scan files init (by simp [Safe]) (fuel := fuel) (by simp [cost,owed,fuel])
  have after : Asked (r.wanted.map letters) r.base r.needs := by
    refine ⟨before.script,fun n => ?_⟩
    simp [SystemLink.Request.needs,letters_eq]
    constructor
    · rintro ⟨_,⟨k,mem,rfl⟩,rfl,_⟩; exact mem
    · intro mem; exact ⟨_,⟨n,mem,rfl⟩,rfl,rfl⟩
  have added : Match r.base r.needs (ms.foldl (step a fuel) (#[],[])) {s with chosen := {s.chosen with table := t}} := by
    obtain ⟨es,like,history,num⟩ := h.loaded
    refine ⟨⟨es,like,(history.need last).same ?_,num⟩,h.plain,h.size,h.member,h.index,h.fresh⟩
    intro d
    rw [List.mem_append]
    refine ⟨fun p => p.elim (fun hd => ?_) id,.inr⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    exact List.mem_map_of_mem (List.mem_filter.mp hn).1
  obtain ⟨mid,prefix_,suffix_⟩ := split_queue pull_ roots
  obtain ⟨part,_⟩ := pulls after prefix_ added (fun n hn => .inl (List.mem_map_of_mem (by rw [roots]; exact List.mem_append_left _ hn))) (fuel := fuel) (by
    change late.length + cost s ≤ fuel
    simp [cost,owed] at le
    simp only [fuel,List.length_map,List.length_nil]
    unfold cost
    omega)
  obtain ⟨done,_⟩ := pulls after suffix_ part (fun n hn => .inl (List.mem_map_of_mem (by rw [roots]; exact List.mem_append_right _ hn)))
    (Nat.le_refl _)
  rw [redundant (safe_fetch safe _ _) _ (ns := extra.map letters) (by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hn
    exact (early k).mpr ⟨by rw [roots]; exact List.mem_append_right _ hk,again hk⟩)] at done
  obtain ⟨es,like,history,num⟩ := done.loaded
  exact ⟨_,es,history,num,eq,like,like.files history⟩

#print axioms reference_selects
end Short.Ahead
