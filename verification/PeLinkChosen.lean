import PeLinkResolveProofs
import CoreLinkClaims
import PeLinkFallback

/-! Which weak definition counts for a name that nothing else defines: the one that wins the contest between all weak definitions of that name, in
the order of the files (`weak_chosen`). The files that the Lean linker makes for `/alternatename` are among them, so this covers alternate names too.
See clanker-docs/pe-link-claim.md. -/
namespace PeLink
open CoreLink
set_option linter.unusedSimpArgs false

/-- The name of a fallback if other files can see it, and whether it is only a null one. -/
def ObjectFile.stand (o : ObjectFile) (w : Weak) : Claim :=
  let t := o.symbols[w.fallback]!
  .fallback (if t.isGlobal then some t.name else none) (t.location == .absolute && t.value == 0) w.search

/-- What row `k` of an object says of the name `n` if it is a weak definition of it. -/
def ObjectFile.weakAt (o : ObjectFile) (n : String) (k : Nat) : Option (Offer Claim) :=
  (o.symbols[k]?).bind fun s => if s.isGlobal && s.location == .undefined && s.name == n then s.weak.map fun w => ⟨n,k,o.stand w⟩ else none

def ObjectFile.weaksOf (o : ObjectFile) (n : String) : List (Offer Claim) := (List.range o.symbols.size).filterMap (o.weakAt n)

def Loaded.weaksOf (n : String) : Loaded → List (Offer Claim)
  | .object o => o.weaksOf n
  | .import _ => []

/-- All weak definitions of a name, each with the number of its file. -/
def Resolved.weaksOf (r : Resolved) (n : String) : List (Nat × Offer Claim) := r.files.toList.zipIdx.flatMap fun (f,i) => (f.weaksOf n).map (i,·)

/-- No symbol of the file defines the name, except as a weak one. -/
def Loaded.Silent (n : String) : Loaded → Prop
  | .object o => ∀ (k : Nat) s, o.symbols[k]? = some s → s.isGlobal = true → s.name = n → s.location = .undefined ∨ s.location = .debug
  | .import i => n ≠ "__imp_" ++ i.symbol ∧ (n = i.symbol → i.kind = .data)

/-- Neither does any file of the link, and the linker's own file says nothing of it at all. -/
structure Resolved.Silent (r : Resolved) (n : String) : Prop where
  files : ∀ f ∈ r.files, f.Silent n
  own : r.own = true → ∀ f, r.files[0]? = some f → f.weaksOf n = []

/-- What such a file offers of the name are its weak definitions. -/
theorem ObjectFile.offers_weak {o : ObjectFile} {n : String} (silent : (Loaded.object o).Silent n) (lost : Std.HashSet Nat) :
    (o.summary lost).offers.toList.filter (·.name == n) = o.weaksOf n := by
  simp only [ObjectFile.summary,ObjectFile.weaksOf,List.filter_filterMap]
  refine congrArg (List.filterMap · _) (funext fun k => ?_)
  unfold ObjectFile.offer ObjectFile.weakAt
  cases hs : o.symbols[k]? with
  | none => simp [hs]
  | some s =>
    have silent := silent k s hs
    simp only [Option.bind_eq_bind,Option.bind_some]
    by_cases g : s.isGlobal = true
    case neg => simp [g]
    by_cases name : s.name = n
    · rcases silent g name with loc | loc
      · cases w : s.weak <;> simp [g,loc,name,w,ObjectFile.stand,Option.filter]
      · simp [g,loc,name]
    · simp only [g,name,Bool.not_true,Bool.false_eq_true,ite_false,beq_iff_eq,Bool.and_false,beq_eq_false_iff_ne.mpr name]
      split <;> (try split) <;> (try split) <;> simp_all [Option.filter]

variable {δ : Type} {join : Join δ}

theorem define_wins {files : Array String} {file : Nat} {o : Offer δ} {g g' : Global δ} (ok : Table.define join files file o g = .ok g') :
    contest join g.name g.chosen (file,o) = .ok g'.chosen ∧ g'.name = g.name := by
  unfold Table.define at ok
  unfold contest
  split at ok
  · rename_i e; cases ok; simp [e]
  · rename_i c e
    rw [e]
    simp only
    split at ok
    · cases ok
    · rename_i j; cases ok; simp [j]

/-- A round of offers, for one name. -/
theorem offers_win {n : String} {files : Array String} {file : Nat} : ∀ {os : List (Offer δ)} {t u : Table δ} {es : List (Nat × Offer δ)}, t.Exact →
    winner join n es = .ok ((t.find? n).bind (·.chosen)) → os.foldlM (fun t o => t.put o.name (Table.define join files file o)) t = .ok u →
    u.Exact ∧ u.files = t.files ∧ winner join n (es ++ (os.filter (·.name == n)).map (file,·)) = .ok ((u.find? n).bind (·.chosen))
  | [], t, u, es, exact_, won, ok => by cases ok; exact ⟨exact_,rfl,by simpa using won⟩
  | o::os, t, u, es, exact_, won, ok => by
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g,hg,look⟩ := Table.put_exact exact_ (fun _ _ e => (define_wins e).2) one
    have won' := (define_wins hg).1
    have here : winner join n (es ++ if o.name == n then [(file,o)] else []) = .ok ((v.find? n).bind (·.chosen)) := by
      rw [look n]
      by_cases e : n = o.name
      · subst e
        have same : ((t.find? o.name).getD {name := o.name}).name = o.name := by
          cases h : t.find? o.name with
          | none => rfl
          | some g => exact Table.find_name exact_ h
        have : ((t.find? o.name).getD {name := o.name}).chosen = (t.find? o.name).bind (·.chosen) := by cases t.find? o.name <;> rfl
        rw [same,this] at won'
        unfold winner at won ⊢
        simp [List.foldlM_append,won,won',Bind.bind,Except.bind,pure,Except.pure]
      · rw [show (o.name == n) = false by simpa using Ne.symm e,ite_eq_right e]
        simpa using won
    obtain ⟨eu,fu,cu⟩ := offers_win ev here ok
    refine ⟨eu,fu.trans fv,?_⟩
    rw [← cu]
    congr 1
    by_cases e : (o.name == n) = true <;> simp [e]

/-- Requests change no choice. -/
theorem need_same {n : String} : ∀ {ds : List Demand} {t u : Table δ}, t.Exact → t.need ds = .ok u →
    u.Exact ∧ u.files = t.files ∧ (u.find? n).bind (·.chosen) = (t.find? n).bind (·.chosen)
  | [], _, _, exact_, ok => by cases ok; exact ⟨exact_,rfl,rfl⟩
  | d::ds, t, u, exact_, ok => by
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [Table.need,List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g,hg,look⟩ := Table.put_exact exact_ (fun _ _ e => by cases e; rfl) one
    obtain ⟨eu,fu,cu⟩ := need_same (n := n) ev ok
    refine ⟨eu,fu.trans fv,cu.trans ?_⟩
    cases hg
    rw [look n]
    split
    · rename_i e; subst e; cases t.find? d.name <;> rfl
    · rfl

theorem add_win {n : String} {t u : Table δ} {s : Summary δ} {es : List (Nat × Offer δ)} (exact_ : t.Exact) (won : winner join n es = .ok ((t.find? n).bind (·.chosen)))
    (ok : t.add join s = .ok u) : u.Exact ∧ u.files.size = t.files.size+1 ∧
      winner join n (es ++ (s.offers.toList.filter (·.name == n)).map (t.files.size,·)) = .ok ((u.find? n).bind (·.chosen)) := by
  obtain ⟨v,offers,needs⟩ := bind_ok.mp ok
  obtain ⟨ev,fv,cv⟩ := offers_win (t := {t with files := t.files.push s.path}) exact_ won offers
  obtain ⟨eu,fu,cu⟩ := need_same (n := n) ev needs
  exact ⟨eu,by rw [fu,fv]; simp,by rw [cu]; exact cv⟩

/-! ## The files of a link -/

/-- What is known of a name while files are read. -/
structure Resolved.Weighs (r : Resolved) (n : String) : Prop where
  exact_ : r.table.Exact
  files : r.table.files.size = r.files.size
  won : winner r.join n (r.weaksOf n) = .ok ((r.table.find? n).bind (·.chosen))

theorem Resolved.weaksOf_push {r : Resolved} {f : Loaded} {table own n} : Resolved.weaksOf {r with table, files := r.files.push f, own} n =
    r.weaksOf n ++ (f.weaksOf n).map (r.files.size,·) := by simp [Resolved.weaksOf,List.zipIdx_append]

theorem Resolved.Silent.before {r : Resolved} {n : String} {f : Loaded} {own : Bool} {table} (h : ({r with table, files := r.files.push f, own} : Resolved).Silent n)
    (same : own = r.own) : r.Silent n ∧ f.Silent n := by
  refine ⟨⟨fun g mem => h.files g (Array.mem_push_of_mem f mem),fun is g hg => ?_⟩,h.files f (Array.mem_push_self)⟩
  refine h.own (same.trans is) g ?_
  have lt := (Array.getElem?_eq_some_iff.mp hg).1
  rw [Array.getElem?_push_lt lt]
  exact (Array.getElem?_eq_getElem lt).symm.trans hg

theorem ask_weighs {r t : Resolved} {names : List String} {n : String} (h : r.Weighs n) (ok : r.ask names = .ok t) : t.Weighs n := by
  obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨e,f,c⟩ := need_same (n := n) h.exact_ ht
  exact ⟨e,by rw [f]; exact h.files,by rw [c]; exact h.won⟩

theorem load_weighs {r t : Resolved} {x : Input} {n : String} (ih : r.Silent n → r.Weighs n) (silent : t.Silent n) (ok : r.load x = .ok t) : t.Weighs n := by
  cases x with
  | other | archive => cases ok
  | «import» i =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨before,quiet⟩ := silent.before rfl
    obtain ⟨e,f,c⟩ := add_win (ih before).exact_ (ih before).won ht
    refine ⟨e,by rw [f,(ih before).files]; simp,?_⟩
    rw [← c,Resolved.weaksOf_push]
    have none_ : i.summary.offers.toList.filter (·.name == n) = [] := by
      obtain ⟨slot,data⟩ := quiet
      unfold ImportFile.summary
      by_cases d : i.kind = .data
      · simp [d,Ne.symm slot]
      · have other : ¬i.symbol = n := fun e => d (data e.symm)
        simp [d,Ne.symm slot,other]
    rw [none_]
    rfl
  | object o =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    obtain ⟨table',ht',ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨before,quiet⟩ : r.Silent n ∧ (Loaded.object o).Silent n := Resolved.Silent.before (table := table') ⟨silent.files,silent.own⟩ rfl
    obtain ⟨e,f,c⟩ := add_win (ih before).exact_ (ih before).won ht
    refine ask_weighs (r := {r with table, files := r.files.push (.object o)}) ⟨e,by rw [f,(ih before).files]; simp,?_⟩ (bind_ok.mpr ⟨table',ht',rfl⟩)
    rw [← c,Resolved.weaksOf_push,ObjectFile.offers_weak quiet,(ih before).files]
    rfl

/-- The linker's own names change no other. -/
theorem gives_same {how : WeakRule} {n : String} : ∀ {xs : List (Offer Claim)} {t u : Table Claim}, xs.filter (·.name == n) = [] → t.Exact →
    xs.foldlM (fun t x => t.put x.name (Resolved.give how x)) t = .ok u →
    u.Exact ∧ u.files = t.files ∧ (u.find? n).bind (·.chosen) = (t.find? n).bind (·.chosen)
  | [], _, _, _, exact_, ok => by cases ok; exact ⟨exact_,rfl,rfl⟩
  | x::xs, t, u, none_, exact_, ok => by
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,fv,_,_,look⟩ := Table.put_exact exact_ (fun _ _ e => by cases e; split <;> rfl) one
    have other : (x.name == n) = false := by
      cases h : x.name == n with
      | false => rfl
      | true => simp [h] at none_
    obtain ⟨eu,fu,cu⟩ := gives_same (n := n) (by simpa [other] using none_) ev ok
    refine ⟨eu,fu.trans fv,cu.trans ?_⟩
    rw [look n,ite_eq_right (fun e => by simp [e] at other)]

/-- **The choice for a name that nothing defines** is the contest between its weak definitions, in the order of the files. -/
theorem Resolved.Built.weighs {r : Resolved} (built : r.Built) {n : String} (silent : r.Silent n) : r.Weighs n := by
  induction built with
  | start => exact ⟨Table.empty_sound.exact,rfl,by simp [Resolved.weaksOf,winner,Table.find?,pure,Except.pure]⟩
  | load _ ok ih => exact load_weighs ih silent ok
  | @begin r _ o _ _ new ok ih =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    cases ok
    have before : r.Silent n := ⟨fun f mem => by rw [new] at mem; simp at mem,fun _ f h => by simp [new] at h⟩
    obtain ⟨e,f,c⟩ := add_win (ih before).exact_ (ih before).won ht
    refine ⟨e,by rw [f,(ih before).files]; simp,?_⟩
    have none_ := silent.own rfl (.object o) (by simp [new])
    have offers : (o.summary {}).offers.toList.filter (·.name == n) = [] := by
      rw [ObjectFile.offers_weak (silent.files (.object o) (by simp))]; exact none_
    have fewer (p : Offer Claim → Bool) : ((o.summary {}).offers.toList.filter p).filter (·.name == n) = [] :=
      List.filter_eq_nil_iff.mpr fun x h => List.filter_eq_nil_iff.mp offers x (List.mem_filter.mp h).1
    rw [← c,Resolved.weaksOf_push,none_,Array.toList_filter,fewer]
    rfl
  | @finish r _ o _ own first ok ih =>
    obtain ⟨table,ht,ok⟩ := bind_ok.mp ok
    cases ok
    have before : r.Silent n := ⟨silent.files,silent.own⟩
    obtain ⟨e,f,c⟩ := gives_same (n := n) (xs := (o.summary {}).offers.toList) (by
      rw [ObjectFile.offers_weak (silent.files _ (Array.mem_of_getElem? first))]
      exact silent.own own _ first) (ih before).exact_ ht
    exact ⟨e,by rw [f]; exact (ih before).files,by rw [c]; exact (ih before).won⟩
  | ask _ ok ih =>
    refine ask_weighs (ih ?_) ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact ⟨silent.files,silent.own⟩
  | other _ _ _ _ ih => exact ⟨(ih ⟨silent.files,silent.own⟩).exact_,(ih ⟨silent.files,silent.own⟩).files,(ih ⟨silent.files,silent.own⟩).won⟩

/-! ## The one that wins -/

/-- Of weak definitions one wins, with what it says itself. -/
theorem winner_weak {lax : Bool} {rule : WeakRule} {n : String} : ∀ {es : List (Nat × Offer Claim)} {a c : Option (Choice Claim)}, (∀ e ∈ es, ∃ x y z, e.2.claim = .fallback x y z) →
    (∀ d, a = some d → ∃ x y z, d.claim = .fallback x y z) → es.foldlM (contest (if lax then Claim.lax rule else Claim.join rule) n) a = .ok c →
    ∀ d, c = some d → a = some d ∨ ∃ e ∈ es, d = ⟨e.1,e.2.symbol,e.2.claim⟩
  | [], a, c, _, _, ok => by cases ok; exact fun d h => .inl h
  | e::es, a, c, weak, old, ok => by
    obtain ⟨b,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨x,y,z,claim⟩ := weak e List.mem_cons_self
    have step : ∀ d, b = some d → a = some d ∨ d = ⟨e.1,e.2.symbol,e.2.claim⟩ := by
      unfold contest at one
      cases a with
      | none => cases one; exact fun d h => .inr (Option.some.inj h).symm
      | some a =>
        obtain ⟨p,q,s,was⟩ := old a rfl
        have joined : ∀ {j}, (if lax then Claim.lax rule else Claim.join rule) n a.claim e.2.claim = .ok j → j = (false,a.claim) ∨ j = (true,e.2.claim) := by
          intro j h
          have plain : ∀ {j}, Claim.join rule n a.claim e.2.claim = .ok j → j = (false,a.claim) ∨ j = (true,e.2.claim) := by
            intro j h
            rw [was,claim] at h ⊢
            obtain ⟨r,_,h⟩ := bind_ok.mp h
            cases h
            cases r <;> simp
          cases lax with
          | false => exact plain h
          | true =>
            simp only [ite_true,Claim.lax] at h
            split at h
            · rename_i ran; cases h; exact plain ran
            · cases h; exact .inl rfl
        dsimp only at one
        split at one
        · cases one
        · rename_i r cl h
          cases one
          rcases joined h with e | e <;> cases e
          · exact fun d h => .inl (by simpa using h)
          · exact fun d h => .inr (by simpa using h.symm)
    intro d h
    rcases winner_weak (fun e he => weak e (List.mem_cons_of_mem _ he)) (fun d hd => by
        rcases step d hd with h | rfl
        · exact old d h
        · exact ⟨x,y,z,claim⟩) ok d h with h | ⟨e',mem,h⟩
    · exact (step d h).imp_right fun h => ⟨e,List.mem_cons_self,h⟩
    · exact .inr ⟨e',List.mem_cons_of_mem _ mem,h⟩

/-- An entry of the list is a symbol of its file. -/
theorem Resolved.mem_weaksOf {r : Resolved} {n : String} {i : Nat} {x : Offer Claim} (h : (i,x) ∈ r.weaksOf n) :
    ∃ o y w, r.files[i]? = some (.object o) ∧ o.symbols[x.symbol]? = some y ∧ y.isGlobal = true ∧ y.name = n ∧ y.weak = some w ∧ x.claim = o.stand w := by
  simp only [Resolved.weaksOf,List.mem_flatMap,List.mem_map,Prod.exists,List.mem_zipIdx_iff_getElem?,Prod.mk.injEq] at h
  obtain ⟨f,j,at_,x',mem,rfl,rfl⟩ := h
  have at_ : r.files[j]? = some f := by simpa using at_
  cases f with
  | «import» => cases mem
  | object o =>
    simp only [Loaded.weaksOf,ObjectFile.weaksOf,List.mem_filterMap,List.mem_range] at mem
    obtain ⟨k,_,mem⟩ := mem
    obtain ⟨y,hy,mem⟩ := Option.bind_eq_some_iff.mp mem
    split at mem
    · rename_i is
      simp only [Bool.and_eq_true,beq_iff_eq] at is
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp mem
      exact ⟨o,y,w,at_,hy,is.1.1,is.2,hw,rfl⟩
    · cases mem

#print axioms Resolved.Built.weighs
end PeLink

namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- **The weak definition that counts leads to its fallback by a name**, if the claim says that other files can see that name. -/
theorem weakly_chosen {r : Resolved} (built : r.Built) {n m : String} (silent : r.Silent n) {d : Choice Claim} {null : Bool} {search : Nat}
    (chosen : (r.table.find? n).bind (·.chosen) = some d) (is : d.claim = .fallback (some m) null search) :
    ∃ o y z w, Weakly r n m d.file d.symbol o y z w := by
  have won := (built.weighs silent).won
  rw [chosen] at won
  have weak : ∀ e ∈ r.weaksOf n, ∃ x y z, e.2.claim = .fallback x y z := fun ⟨i,x⟩ mem => by
    obtain ⟨o,_,w,_,_,_,_,_,claim⟩ := Resolved.mem_weaksOf mem
    exact ⟨_,_,_,claim⟩
  rcases winner_weak (lax := r.lax) (rule := r.weaks) weak (fun _ h => by cases h) won d rfl with h | ⟨⟨i,x⟩,mem,rfl⟩
  · cases h
  · obtain ⟨o,y,w,file,symbol,shared,name,weak,claim⟩ := Resolved.mem_weaksOf mem
    have stands : o.stand w = .fallback (some m) null search := claim.symm.trans is
    unfold ObjectFile.stand at stands
    simp only [Claim.fallback.injEq] at stands
    obtain ⟨called,_⟩ := stands
    split at called
    case isFalse => cases called
    rename_i seen
    cases there : o.symbols[w.fallback]? with
    | none => rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,there] at seen; exact absurd seen (by decide)
    | some z =>
      have same : o.symbols[w.fallback]! = z := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,there]; rfl
      rw [same] at seen called
      exact ⟨o,y,z,w,⟨_,chosen,rfl,rfl⟩,file,symbol,shared,name,weak,there,seen,Option.some.inj called⟩

#print axioms weakly_chosen
end PeLink.Meaning
