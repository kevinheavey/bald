import PeQueueSettle

/-! Bald follows chains of fallbacks (`chains::end`): whether one leads to a name that is there. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State Member Asked)
set_option linter.unusedSectionVars false

/-- Following the fallbacks from a name leads to one that is there. -/
inductive Leads (here : Nat → Bool) (next : Nat → Option Nat) : Nat → Prop
  | here {n : Nat} (yes : here n = true) : Leads here next n
  | next {n m : Nat} (is : next n = some m) (rest : Leads here next m) : Leads here next n

/-- The names passed from `a` to `n`. None of them is there. -/
inductive Path (here : Nat → Bool) (next : Nat → Option Nat) (a : Nat) : List Nat → Nat → Prop
  | nil : Path here next a [] a
  | snoc {l : List Nat} {n m : Nat} (sofar : Path here next a l n) (no : here n = false) (is : next n = some m) : Path here next a (l ++ [n]) m

section
variable {here : Nat → Bool} {next : Nat → Option Nat}

theorem Path.steps {a n : Nat} {l : List Nat} (h : Path here next a l n) :
    ∀ x ∈ l, here x = false ∧ ∃ y, next x = some y ∧ (y ∈ l ∨ y = n) := by
  induction h with
  | nil => simp
  | @snoc l n m _ no is ih =>
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨no,y,is,on⟩ := ih x mem
      exact ⟨no,y,is,.inl (List.mem_append.mpr (on.imp id (by simp)))⟩
    · cases List.mem_singleton.mp mem
      exact ⟨no,m,is,.inr rfl⟩

/-- A cycle leads nowhere. -/
theorem Path.cycle {a n : Nat} {l : List Nat} (h : Path here next a l n) (again : n ∈ l) : ¬Leads here next n := by
  have no : ∀ {x}, Leads here next x → x ∉ l := by
    intro x lead
    induction lead with
    | here yes => intro mem; rw [(h.steps _ mem).1] at yes; cases yes
    | next is _ ih =>
      intro mem
      obtain ⟨_,y,is',on⟩ := h.steps _ mem
      cases is.symm.trans is'
      exact ih (on.elim id (fun e => e ▸ again))
  exact fun lead => no lead again

theorem Leads.step {n m : Nat} (no : here n = false) (is : next n = some m) : Leads here next n ↔ Leads here next m :=
  ⟨fun h => by cases h with
    | here yes => rw [no] at yes; cases yes
    | next is' rest => cases is.symm.trans is'; exact rest,.next is⟩

/-- All names of the path lead to the same. -/
theorem Path.same {a n : Nat} {l : List Nat} (h : Path here next a l n) : (Leads here next a ↔ Leads here next n) ∧ ∀ x ∈ l, Leads here next x ↔ Leads here next n := by
  induction h with
  | nil => simp
  | snoc _ no is ih =>
    have one := Leads.step no is
    refine ⟨ih.1.trans one,fun x mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact (ih.2 x mem).trans one
    · cases List.mem_singleton.mp mem; exact one
end

/-- What a map has for a key. -/
def look {V : Type} (m : std.collections.hash.map.HashMap Std.Usize V) (x : Std.Usize) : Option V := (m.entries.find? (·.1 = x)).map Prod.snd

theorem look_cons {V : Type} {es : List (Std.Usize × V)} {k x : Std.Usize} {v : V} : look ⟨(k,v)::es⟩ x = if k = x then some v else look ⟨es⟩ x := by
  unfold look; rw [List.find?_cons]; by_cases e : k = x <;> simp [e]

theorem get_usize {V : Type} {m : std.collections.hash.map.HashMap Std.Usize V} {x : Std.Usize} {o : Option V}
    (h : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize m x = ok o) :
    o = look m x := by
  rw [std.collections.hash.map.HashMap.get.spec _ _ _ _ id (fun _ _ => rfl) (fun _ => rfl)] at h
  rw [← same h]
  unfold look
  congr 2
  funext e
  simp [eq_comm]

/-- What a map has after the pairs of an iterator went in, last first. -/
theorem put_yields {V S B I : Type} {hash : core.hash.Hash Std.Usize} {build : core.hash.BuildHasher S B} {it : core.iter.traits.iterator.Iterator I (Std.Usize × V)}
    {i : I} {xs : List (Std.Usize × V)} {m t : std.collections.hash.map.HashMap Std.Usize V} (yields : it.Yields i xs)
    (h : std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend core.cmp.EqUsize hash build
      (core.iter.traits.collect.IntoIterator.Blanket it) m i = ok t) : t.entries = xs.reverse ++ m.entries := by
  unfold std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  refine PartialLoop.returns_any
    (fun x : I × std.collections.hash.map.HashMap Std.Usize V => ∃ seen rest, xs = seen ++ rest ∧ it.Yields x.1 rest ∧
      x.2.entries = seen.reverse ++ m.entries)
    (fun x => x.entries = xs.reverse ++ m.entries) ?_ ⟨[],xs,rfl,yields,rfl⟩ h
  rintro ⟨i,m'⟩ out ⟨seen,rest,rfl,yields,sofar⟩ one
  dsimp only at one sofar yields
  obtain ⟨⟨o,i'⟩,next,one⟩ := bind_ok.mp one
  cases yields with
  | nil stop =>
    cases same (stop.symm.trans next)
    cases same one
    rw [List.append_nil]; exact sofar
  | @cons _ t x rest step tail =>
    cases same (step.symm.trans next)
    obtain ⟨⟨b,s1⟩,ran,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨_,_,ran⟩ := bind_ok.mp ran
    cases same ran
    exact ⟨seen ++ [x],rest,by simp,tail,by dsimp only; rw [sofar]; simp⟩

/-- What is remembered is right, but for the names just passed, which count as leading nowhere until the end is known. -/
def Known (here : Nat → Bool) (next : Nat → Option Nat) (m : std.collections.hash.map.HashMap Std.Usize Bool) (l : List Nat) : Prop :=
  ∀ x b, look m x = some b → (x.val ∈ l ∧ b = false) ∨ (b = true ↔ Leads here next x.val)

/-- **`chains::end`** says whether the name leads to one that is there, and remembers the names passed. -/
theorem end_ok {F : Type} {step : core.ops.function.Fn F Std.Usize (core.result.Result Std.Usize Bool)} {f : F} {here : Nat → Bool} {next : Nat → Option Nat}
    (steps : ∀ x r, step.call f x = ok r → match r with
      | .Ok y => here x.val = false ∧ next x.val = some y.val
      | .Err b => b = here x.val ∧ (here x.val = false → next x.val = none))
    {copy1 copy2 hash_} {ends ends' : std.collections.hash.map.HashMap Std.Usize Bool} {x : Std.Usize} {b : Bool} (known : Known here next ends [])
    (h : bald_pe_names.chains.end copy1 core.cmp.EqUsize hash_ copy2 step ends x false f = ok (b,ends')) :
    (b = true ↔ Leads here next x.val) ∧ Known here next ends' [] := by
  unfold bald_pe_names.chains.end at h
  obtain ⟨⟨ends1,path,e⟩,ran,h⟩ := bind_ok.mp h
  unfold bald_pe_names.chains.end_loop at ran
  have found : Known here next ends1 (path.val.map (·.val)) ∧ (e = true ↔ Leads here next x.val) ∧
      ∀ y ∈ path.val, (e = true ↔ Leads here next y.val) := by
    refine PartialLoop.returns_any
      (fun y : Std.Usize × std.collections.hash.map.HashMap Std.Usize Bool × alloc.vec.Vec Std.Usize =>
        Path here next x.val (y.2.2.val.map (·.val)) y.1.val ∧ Known here next y.2.1 (y.2.2.val.map (·.val)))
      (fun y : std.collections.hash.map.HashMap Std.Usize Bool × alloc.vec.Vec Std.Usize × Bool =>
        Known here next y.1 (y.2.1.val.map (·.val)) ∧ (y.2.2 = true ↔ Leads here next x.val) ∧ ∀ z ∈ y.2.1.val, (y.2.2 = true ↔ Leads here next z.val))
      ?_ ⟨.nil,known⟩ ran
    rintro ⟨n,m,p⟩ out ⟨way,known⟩ one
    dsimp only at way known one
    unfold bald_pe_names.chains.end_loop.body at one
    obtain ⟨o,get,one⟩ := bind_ok.mp one
    have get := get_usize get
    cases o with
    | some b =>
      cases same one
      suffices right : b = true ↔ Leads here next n.val from
        ⟨known,right.trans way.same.1.symm,fun z mem => right.trans (way.same.2 z.val (List.mem_map_of_mem mem)).symm⟩
      rcases known _ _ get.symm with ⟨on,no⟩ | right
      · rw [no]
        exact iff_of_false Bool.false_ne_true (way.cycle on)
      · exact right
    | none =>
      obtain ⟨⟨old,m1⟩,put,one⟩ := bind_ok.mp one
      obtain ⟨_,_,put⟩ := bind_ok.mp put
      cases same put
      obtain ⟨p1,push,one⟩ := bind_ok.mp one
      obtain ⟨r,step_,one⟩ := bind_ok.mp one
      have pushed : p1.val = p.val ++ [n] := PartialLoop.pushed _ push
      have known' : Known here next ⟨(n,false) :: m.entries⟩ (p.val.map (·.val) ++ [n.val]) := fun x b is => by
        rw [look_cons] at is
        split at is
        · rename_i e; cases e; cases is; exact .inl ⟨by simp,rfl⟩
        · exact (known x b is).imp_left fun h => ⟨by simp [h.1],h.2⟩
      have is := steps _ _ step_
      cases r with
      | Ok y =>
        cases same one
        refine ⟨?_,?_⟩
        · dsimp only; rw [pushed,List.map_append]; exact .snoc way is.1 is.2
        · dsimp only; rw [pushed,List.map_append]; exact known'
      | Err b =>
        cases same one
        have right : b = true ↔ Leads here next n.val := by
          constructor
          · intro yes; exact .here (is.1 ▸ yes)
          · intro lead
            cases lead with
            | here yes => exact is.1.trans yes
            | next to_ _ =>
              by_cases yes : here n.val = true
              · exact is.1.trans yes
              · rw [is.2 (by simpa using yes)] at to_; cases to_
        refine ⟨?_,right.trans way.same.1.symm,fun z mem => ?_⟩
        · dsimp only; rw [pushed,List.map_append]; exact known'
        · rw [pushed] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact right.trans (way.same.2 z.val (List.mem_map_of_mem mem)).symm
          · cases List.mem_singleton.mp mem; exact right
  obtain ⟨known1,right,all⟩ := found
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨ends2,put,h⟩ := bind_ok.mp h
  cases same h
  have ys := put_yields ((core.iter.traits.iterator.Iterator.Yields.ofVec path).map _ _ (fun x => (x,b)) (fun x _ => rfl)) put
  refine ⟨right,fun y c is => .inr ?_⟩
  have found : ∀ {l : List Std.Usize} {es : List (Std.Usize × Bool)}, look ⟨(l.map fun x => (x,b)) ++ es⟩ y =
      if y ∈ l then some b else look ⟨es⟩ y := by
    intro l es
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.cons_append,look_cons,ih]
      by_cases e : a = y
      · simp [e]
      · simp [e,Ne.symm e]
  have ys : ends'.entries = (path.val.reverse.map fun x => (x,b)) ++ ends1.entries := by rw [ys,List.map_reverse]
  have ys : look ends' y = if y ∈ path.val.reverse then some b else look ends1 y := by
    rw [← found]; exact congrArg (fun es => look ⟨es⟩ y) ys
  rw [ys] at is
  split at is
  · rename_i mem
    cases is
    exact all y (List.mem_reverse.mp mem)
  · rename_i no
    rcases known1 y c is with ⟨on,_⟩ | right
    · obtain ⟨z,mem,e⟩ := List.mem_map.mp on
      exact absurd (List.mem_reverse.mpr (UScalar.eq_of_val_eq e ▸ mem)) no
    · exact right
/-- A name that something defines, or that a library offers. -/
def there (s : State) (id : Nat) : Bool := s.defined id || (s.provider id).isSome

/-- The fallback of a name. The first one counts. -/
def fallbackOf (l : List (Nat × Nat)) (id : Nat) : Option Nat := (l.find? (·.1 = id)).map (·.2)

open Classical in
/-- Whether a name gets its fallback because that leads to a name that is there. No library that was read may offer the name itself. -/
noncomputable def linked (l : List (Nat × Nat)) (s : State) (p : Nat × Nat) : Bool :=
  s.needed p.1 && !s.closed p.1 && (s.provider p.1).isNone && decide (Leads (there s) (fallbackOf l) p.2)

/-- A round over the chains. `l` are all fallbacks. -/
noncomputable def chained (l : List (Nat × Nat)) (s : State) (ps : List (Nat × Nat)) : State :=
  ps.foldl (fun s p => if linked l s p then s.alias p.1 p.2 else s) s

/-- Whether it sets any. -/
noncomputable def linksAny (l : List (Nat × Nat)) : State → List (Nat × Nat) → Bool
  | _, [] => false
  | s, p::ps => linked l s p || linksAny l (if linked l s p then s.alias p.1 p.2 else s) ps

theorem chained_append (l : List (Nat × Nat)) (s : State) (a : List (Nat × Nat)) (p : Nat × Nat) : chained l s (a ++ [p]) =
    if linked l (chained l s a) p then (chained l s a).alias p.1 p.2 else chained l s a := by
  unfold chained; rw [List.foldl_append]; rfl

theorem linksAny_append (l : List (Nat × Nat)) (a : List (Nat × Nat)) (p : Nat × Nat) : ∀ s : State,
    linksAny l s (a ++ [p]) = (linksAny l s a || linked l (chained l s a) p) := by
  induction a with
  | nil => intro s; simp [linksAny,chained]
  | cons b a ih => intro s; rw [List.cons_append]; simp only [linksAny,ih,Bool.or_assoc]; rfl

theorem alias_there (s : State) (a b : Nat) : there (s.alias a b) = there s := by
  have := PeQueue.refers_same [b] {s with aliased := PeQueue.mark s.aliased a, settled := PeQueue.mark s.settled a}
  unfold there State.alias
  simp only [List.foldl_cons,List.foldl_nil] at this
  rw [this.1,this.2.2.1]

theorem chained_there (l : List (Nat × Nat)) (ps : List (Nat × Nat)) (s : State) : there (chained l s ps) = there s :=
  PeQueue.fold_same there (fun s p => by split <;> [exact alias_there ..; rfl]) ps s

/-- What `Chains` has: the fallbacks, and right answers. -/
structure Follows (l : List (Nat × Nat)) (s : State) (c : Chains) : Prop where
  fallback : ∀ x : Std.Usize, (look c.fallback x).map (·.val) = fallbackOf l x.val
  known : Known (there s) (fallbackOf l) c.resolves []

/-- **`Chains::resolve`** says whether the name leads to one that is there. -/
theorem resolve_ok {spot} {q : Queue} {s : State} {l : List (Nat × Nat)} {c c' : Chains} {x : Std.Usize} {b} (shows : Shows spot q s) (follows : Follows l s c)
    (h : Chains.resolve c q.selection x = ok (b,c')) : (b = true ↔ Leads (there s) (fallbackOf l) x.val) ∧ Follows l s c' := by
  unfold Chains.resolve at h
  obtain ⟨⟨b1,m⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  have := end_ok (here := there s) (next := fallbackOf l) (fun y r call => ?_) follows.known ran
  · exact ⟨this.1,follows.fallback,this.2⟩
  · replace call : Chains.resolve.closure.Insts.CoreOpsFunctionFnTupleUsizeResultUsizeBool.call (q.selection,c.fallback) y = ok r := call
    unfold Chains.resolve.closure.Insts.CoreOpsFunctionFnTupleUsizeResultUsizeBool.call at call
    obtain ⟨d,target,call⟩ := bind_ok.mp call
    have target : d = there s y.val := by
      rw [target_ok target shows.anti]
      unfold there
      rw [shows.defined,shows.provider,shows.sound]
    cases d with
    | true =>
      cases same call
      exact ⟨target,fun no => by rw [← target] at no; cases no⟩
    | false =>
      obtain ⟨o,get,call⟩ := bind_ok.mp call
      have get := get_usize get
      obtain ⟨_,copy,call⟩ := bind_ok.mp call
      have is := follows.fallback y
      rw [← get] at is
      cases o with
      | none =>
        cases same copy
        cases same call
        exact ⟨target,fun _ => is.symm⟩
      | some z =>
        cases same copy
        cases same call
        exact ⟨target.symm,is.symm⟩

abbrev linker := chain_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError (σ := σ)

/-- What Bald knows in a round over the chains, after the fallbacks `seen`. -/
def Linked (spot : Place) (l : List (Nat × Nat)) (s : State) (seen : List (Nat × Nat)) (v : Bool) (c : chain_round.closure) : Prop :=
  v = linksAny l s seen ∧ Shows spot c.1 (chained l s seen) ∧ (∀ id : Std.Usize, (chained l s seen).aliased id.val = decide (id ∈ c.2.1.keys)) ∧
    Follows l (chained l s seen) c.2.2

/-- What the round does with one name. -/
theorem link_ok (wide : System.Platform.numBits = 64) {spot} {l : List (Nat × Nat)} {s : State} {seen f c c' v} {a b : Std.Usize}
    (before : Linked spot l s seen f c) (h : linker.call_mut c (a,b) = ok (.Ok v,c')) : Linked spot l s (seen ++ [(a.val,b.val)]) (f || v) c' ∧
      v = linked l (chained l s seen) (a.val,b.val) := by
  obtain ⟨q,hs,ch⟩ := c
  obtain ⟨flag,shows,aliased,follows⟩ := before
  dsimp only at shows aliased follows
  unfold Linked
  rw [linksAny_append,chained_append,← flag]
  generalize chained l s seen = t at shows aliased follows ⊢
  unfold linker chain_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError core.ops.function.FnMut.dropBack at h
  obtain ⟨⟨r1,c1,_,_,_⟩,call,e⟩ := bind_ok.mp h
  cases same e
  unfold chain_round.closure.Insts.CoreOpsFunctionFnMutPairUsizeUsizeResultBoolError.call_mut at call
  dsimp only at call
  obtain ⟨d1,ref,call⟩ := bind_ok.mp call
  have ref := referenced_ok ref
  rw [← shows.defined,← shows.needed] at ref
  have quiet : ∀ {ch'}, linked l t (a.val,b.val) = false → Follows l t ch' → v = false → c' = (q,hs,ch') →
      ((f || v) = (f || linked l t (a.val,b.val)) ∧ Shows spot c'.1 (if linked l t (a.val,b.val) then t.alias a.val b.val else t) ∧
        (∀ id : Std.Usize, (if linked l t (a.val,b.val) then t.alias a.val b.val else t).aliased id.val = decide (id ∈ c'.2.1.keys)) ∧
          Follows l (if linked l t (a.val,b.val) then t.alias a.val b.val else t) c'.2.2) ∧ v = linked l t (a.val,b.val) := by
    rintro ch' no fol rfl rfl
    rw [no]
    exact ⟨⟨rfl,shows,aliased,fol⟩,rfl⟩
  cases d1 with
  | false =>
    cases same call
    refine quiet ?_ follows rfl rfl
    cases n : t.needed a.val with
    | false => simp [linked,n]
    | true =>
      cases d : t.defined a.val with
      | false => rw [d,n] at ref; cases ref
      | true => simp [linked,State.closed,d]
  | true =>
  obtain ⟨d,n⟩ : t.defined a.val = false ∧ t.needed a.val = true := by
    cases d : t.defined a.val <;> cases n : t.needed a.val <;> rw [d,n] at ref <;> first | exact ⟨rfl,rfl⟩ | cases ref
  obtain ⟨d2,al,call⟩ := bind_ok.mp call
  have al := contains_ok al
  rw [← aliased] at al
  cases d2 with
  | true =>
    cases same call
    refine quiet ?_ follows rfl rfl
    have : t.closed a.val = true := by unfold State.closed; rw [d,← al]; rfl
    simp [linked,this]
  | false =>
  have open_ : t.closed a.val = false := by unfold State.closed; rw [d,← al]; rfl
  obtain ⟨d5,offers_,call⟩ := bind_ok.mp call
  have offers_ : d5 = (t.provider a.val).isSome := by rw [provides_ok offers_,← shows.sound,← shows.provider]
  cases d5 with
  | true =>
    cases same call
    refine quiet ?_ follows rfl rfl
    cases p : t.provider a.val with
    | none => rw [p] at offers_; cases offers_
    | some _ => simp [linked,p]
  | false =>
  have nobody : t.provider a.val = none := by simpa using offers_.symm
  obtain ⟨⟨d3,ch1⟩,res,call⟩ := bind_ok.mp call
  obtain ⟨leads,fol⟩ := resolve_ok shows follows res
  cases d3 with
  | false =>
    cases same call
    refine quiet ?_ fol rfl rfl
    have : ¬Leads (there t) (fallbackOf l) b.val := fun x => Bool.false_ne_true (leads.mpr x)
    simp [linked,this]
  | true =>
  have yes : linked l t (a.val,b.val) = true := by simp [linked,n,open_,nobody,leads.mp rfl]
  rw [yes,ite_eq_left rfl]
  obtain ⟨⟨_,hs1⟩,ins,call⟩ := bind_ok.mp call
  have ins := (insert_ok ins).2
  obtain ⟨p,settle,call⟩ := bind_ok.mp call
  obtain ⟨⟨r2,q1⟩,refer,call⟩ := bind_ok.mp call
  obtain ⟨o1,o2⟩ := settle_offers settle
  have before : Shows spot {q with selection := {q.selection with lazy := p}}
      {t with aliased := PeQueue.mark t.aliased a.val, settled := PeQueue.mark t.settled a.val} := by
    have := shows.relisted (p := p) (provider := t.provider) (settled := PeQueue.mark t.settled a.val)
      (fun x => by rw [o1]; exact shows.provider x) (fun x => by rw [o2,← shows.settled]; rfl) (settle_sound settle shows.sound)
    exact ⟨this.defined,this.needed,this.provider,this.settled,this.queue,this.read,this.sound,this.plain,this.pulled,this.order,this.anti,this.noted⟩
  cases r2 with
  | Err x =>
    obtain ⟨_,e,call⟩ := bind_ok.mp call
    cases same e
    obtain ⟨_,err,call⟩ := bind_ok.mp call
    cases same call
    exact (residual_err err rfl).elim
  | Ok _ =>
    obtain ⟨_,e,call⟩ := bind_ok.mp call
    cases same e
    cases same call
    refine ⟨⟨rfl,reference_ok wide refer before,fun id => ?_,⟨fol.fallback,by rw [alias_there]; exact fol.known⟩⟩,rfl⟩
    have : (t.alias a.val b.val).aliased = PeQueue.mark t.aliased a.val := (PeQueue.refers_same [b.val] _).2.1
    rw [this]
    dsimp only
    rw [ins]
    unfold PeQueue.mark
    rw [aliased]
    congr 1
    simp [UScalar.eq_equiv]

/-- Setting a fallback changes only whether those near it can be set. -/
theorem linked_local (l : List (Nat × Nat)) : PeRounds.Local (linked l) (fun s p => s.alias p.1 p.2) fun _ => True := by
  have near : ∀ {s : State} {a b : Nat} {p : Nat × Nat}, linked l (s.alias a b) p = true → (linked l s p = true ∨ p.1 = b) ∧ p.1 ≠ a := by
    intro s a b p h
    obtain ⟨d,al,q,n⟩ := alias_same s a b
    unfold linked State.closed at h ⊢
    rw [alias_there] at h
    simp only [d,al,q,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at h ⊢
    obtain ⟨⟨⟨h1,h2,h3⟩,h4⟩,h5⟩ := h
    have xa : p.1 ≠ a := fun e => by rw [e] at h3; simp [PeQueue.mark] at h3
    have h3 : s.aliased p.1 = false := by simpa [PeQueue.mark,xa] using h3
    refine ⟨?_,xa⟩
    rcases n _ h1 with m | m
    · exact .inl ⟨⟨⟨m,h2,h3⟩,h4⟩,h5⟩
    · exact .inr m
  refine ⟨fun {s p} _ _ => ?_,fun {s p q} _ _ h => ?_,fun _ _ => trivial⟩
  · by_contra on
    exact (near (by simpa using on)).2 rfl
  · rcases (near h).1 with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inl h.symm)))

theorem linker_says (wide : System.Platform.numBits = 64) {spot} (l : List (Nat × Nat)) (s : State) :
    PeRoundsRust.Says (linked l) (fun s p => s.alias p.1 p.2) linker s fun seen f c => Linked spot l s seen f c := by
  constructor
  · intro seen f c c' v a b before call
    exact link_ok wide before call
  · rintro seen f c p ⟨is,shows,aliased,follows⟩ no
    have no : linked l (chained l s seen) p = false := no
    unfold Linked
    rw [linksAny_append,chained_append,no,Bool.or_false]
    exact ⟨is,shows,aliased,follows⟩

/-- **`chain_round`** -/
theorem chain_ok (wide : System.Platform.numBits = 64) {spot} {q q' : Queue} {hs hs'} {ch ch'} {rounds rounds'} {l : List (Nat × Nat)}
    {s : State} {v} (h : chain_round q hs ch rounds = ok (.Ok v,q',hs',ch',rounds')) (start : Linked spot l s [] false (q,hs,ch)) (kept : PeRoundsRust.Kept (linked l) rounds s) :
    rounds'.declared = rounds.declared ∧ Linked spot l s (pairs rounds.declared.val) v (q',hs',ch') ∧
      ∀ quiet, PeRoundsRust.Kept (linked l) {rounds' with quiet} (chained l s (pairs rounds.declared.val)) := by
  unfold chain_round at h
  obtain ⟨⟨r,rounds1,c⟩,next,h⟩ := bind_ok.mp h
  cases same h
  obtain ⟨a,_,b,c⟩ := PeRoundsRust.next_ok wide (linked_local l) (s := s) trivial (linker_says wide (spot := spot) l s) start next kept
  exact ⟨a,b,c⟩

open core.iter.traits.iterator in
/-- `rev` gives the items of a slice from the last to the first. -/
theorem reversed {T : Type} : ∀ (l : List T) (s : Slice T), s.val = l.reverse →
    (IteratorRev (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT T)).Yields ⟨⟨s,0⟩⟩ l
  | [], s, is => by
    refine .nil (t := ⟨⟨s,0⟩⟩) ?_
    change core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,core.slice.iter.IteratorSliceIter.next_back,is]
  | x :: l, s, is => by
    obtain ⟨⟨o,it⟩,run,o_,s_,i_⟩ := Straight.result (core.slice.iter.IteratorSliceIter.next_back.spec ⟨s,0⟩ (by simp [is]))
    dsimp only at o_ s_ i_
    obtain ⟨s',i'⟩ := it
    dsimp only at s_ i_
    subst i_
    refine .cons (t := ⟨⟨s',0⟩⟩) ?_ (reversed l s' (by rw [s_,is]; simp))
    change core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,run,bind_ok]
    rw [o_,is]; simp

/-- **`Chains::new`**: the first fallback of each name counts, and nothing is remembered yet. -/
theorem new_ok {declared : Slice (Slice Std.U8 × (Std.Usize × Std.Usize))} {c : Chains} {s : State} (h : Chains.new declared = ok c) :
    Follows (pairs declared.val) s c := by
  unfold Chains.new at h
  obtain ⟨_,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨_,rev,h⟩ := bind_ok.mp h
  cases same rev
  obtain ⟨_,map,h⟩ := bind_ok.mp h
  cases same map
  obtain ⟨m,collect,h⟩ := bind_ok.mp h
  obtain ⟨_,none_,h⟩ := bind_ok.mp h
  cases same none_
  cases same h
  have yields := (reversed declared.val.reverse declared (by simp)).map
    Chains.new.closure.Insts.CoreOpsFunctionFnMutTupleShared1TupleArcSliceU8UsizeUsizePairUsizeUsize () (fun x => x.2) (fun x _ => rfl)
  have all := put_yields (m := ⟨[]⟩) (hash := Usize.Insts.CoreHashHash (σ := σ)) (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) yields collect
  refine ⟨fun x => ?_,fun x b is => by simp [look] at is⟩
  show (look m x).map (·.val) = _
  have : m = ⟨declared.val.map (·.2)⟩ := by
    obtain ⟨es⟩ := m
    congr 1
    rw [show es = _ from all]; simp
  rw [this]
  unfold pairs fallbackOf
  generalize declared.val = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨n,k,v⟩ := a
    rw [List.map_cons,look_cons,List.map_cons,List.find?_cons]
    by_cases e : k = x
    · simp [e]
    · have : ¬k.val = x.val := fun h => e (UScalar.eq_of_val_eq h)
      simp only [e,this,ite_false,decide_false]
      exact ih

/-- The rounds over the chains, with the runs of the queue between them. -/
inductive Follow (w : PeQueue.World) (key : Nat → List Nat) (optional : List Nat) : State → State → Prop
  | last {s : State} (none_ : linksAny (sorted key s) s (sorted key s) = false) : Follow w key optional s (chained (sorted key s) s (sorted key s))
  | more {s t u : State} (some_ : linksAny (sorted key s) s (sorted key s) = true)
      (run : State.Drains w (optional.foldl wish (chained (sorted key s) s (sorted key s))) t) (rest : Follow w key optional t u) : Follow w key optional s u

theorem chained_declared (l ps : List (Nat × Nat)) (s : State) : (chained l s ps).declared = s.declared :=
  PeQueue.fold_same State.declared (fun s a => by split <;> [exact PeQueue.refer_declared ..; rfl]) ps s

theorem wish_there (optional : List Nat) (s : State) : there (optional.foldl wish s) = there s :=
  PeQueue.fold_same there (fun s a => by
    unfold wish; split
    · have := PeQueue.refers_same [a] s
      simp only [List.foldl_cons,List.foldl_nil] at this
      unfold there; rw [this.1,this.2.2.1]
    · rfl) optional s

theorem wish_linked (l : List (Nat × Nat)) (ids : List Nat) (p : Nat × Nat) (s : State) : linked l (ids.foldl wish s) p = linked l s p := by
  unfold linked
  rw [wish_there]
  congr 1
  induction ids generalizing s with
  | nil => rfl
  | cons id ids ih =>
    rw [List.foldl_cons,ih]
    unfold wish
    split
    · rename_i on
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at on
      have same_ := PeQueue.refers_same [id] s
      simp only [List.foldl_cons,List.foldl_nil] at same_
      obtain ⟨d,al,q,_⟩ := same_
      unfold State.closed
      rw [d,al,q]
      by_cases e : p.1 = id
      · rw [e]
        cases q : s.provider id with
        | none => rw [q] at on; simp at on
        | some m => simp
      · have : (s.refer id).needed p.1 = s.needed p.1 := by
          unfold State.refer State.fetch
          dsimp only
          repeat' split
          all_goals simp [PeQueue.mark,e]
        rw [this]
    · rfl

theorem begin_quiet {q : Queue} {rounds rounds1 : bald_pe_extract_fresh.rounds.Rounds} (h : Selection.begin q.selection rounds = ok (true,rounds1)) :
    rounds.quiet = true := by
  unfold Selection.begin at h
  obtain ⟨b1,_,h⟩ := bind_ok.mp h
  obtain ⟨b2,_,h⟩ := bind_ok.mp h
  dsimp only at h
  unfold bald_pe_extract_fresh.rounds.Rounds.begin at h
  split at h
  · rename_i quiet
    simp only [Bool.and_eq_true] at quiet
    exact quiet.1
  · rename_i loud
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    exact absurd (Prod.mk.inj (same h)).1 loud

section
variable {L I N C : Type} {li : Load L C} {ii : core.ops.function.Fn I Std.Usize (Option bald_pe_library_index.LibraryIndex)}
  {ni : core.ops.function.Fn N (Std.Usize × Std.Usize) (Slice Std.U8)}

theorem grows_chained (l ps : List (Nat × Nat)) (s : State) : PeQueue.Grows s (chained l s ps) :=
  PeQueue.grows_fold (fun s p => by split <;> [exact PeQueue.grows_alias s _ _; exact .refl s]) ps s

theorem Due.chained {s : State} (h : PeQueue.Due s) (l ps : List (Nat × Nat)) : PeQueue.Due (chained l s ps) :=
  PeQueue.Due.fold (f := fun s p => if linked l s p then s.alias p.1 p.2 else s) (fun h p => by split <;> [exact h.alias _ _; exact h]) ps h

theorem Meant.chained {w : PeQueue.World} {s : State} (h : PeQueue.Meant w s) (l ps : List (Nat × Nat)) : PeQueue.Meant w (chained l s ps) :=
  PeQueue.Meant.fold (f := fun s p => if linked l s p then s.alias p.1 p.2 else s) (fun h p => by split <;> [exact h.alias _ _; exact h]) ps h

/-- **`Drain::follow_chains`**: rounds over the chains and runs of the queue follow each other as in the model. -/
theorem follow_ok (wide : System.Platform.numBits = 64) {spot : Place} {key : Nat → List Nat} {good : State → L → Prop}
    {d d' : Drain L I N} {q r : Queue} {hs hs' : std.collections.hash.set.HashSet Std.Usize} {optional : Slice Std.Usize} {back u} {s : State}
    (supplied : Supplied spot key li ii ni good d)
    (h : Drain.follow_chains li ii ni d q hs optional = ok (.Ok u,d',back,r,hs')) (held : Held spot good q d.load s)
    (aliased : ∀ id : Std.Usize, s.aliased id.val = decide (id ∈ hs.keys)) :
    Same d d' ∧ ∃ t, Follow spot.w spot.key (names optional.val) s t ∧ Held spot good r d'.load t ∧ ∀ id : Std.Usize, t.aliased id.val = decide (id ∈ hs'.keys) := by
  unfold Drain.follow_chains at h
  obtain ⟨rounds0,fresh,h⟩ := bind_ok.mp h
  have loud := loud_ok fresh
  obtain ⟨chains0,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨r1,d1,q1,hs1,b1⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold Drain.follow_chains_loop at ran
  let S := Follow spot.w spot.key (names optional.val)
  refine PartialLoop.returns_any
    (fun x : (Drain L I N → L) × Drain L I N × Queue × std.collections.hash.set.HashSet Std.Usize × bald_pe_extract_fresh.rounds.Rounds × Chains =>
      Same d x.2.1 ∧ ∃ t, (∀ u, S t u → S s u) ∧ Held spot good x.2.2.1 x.2.1.load t ∧
        (∀ id : Std.Usize, t.aliased id.val = decide (id ∈ x.2.2.2.1.keys)) ∧
        (x.2.2.2.2.1.quiet = true → pairs x.2.2.2.2.1.declared.val = sorted spot.key t ∧ Follows (sorted spot.key t) t x.2.2.2.2.2) ∧
        PeRoundsRust.Kept (linked (sorted spot.key t)) x.2.2.2.2.1 t)
    (fun x : core.result.Result Unit anyhow.Error × Drain L I N × Queue × std.collections.hash.set.HashSet Std.Usize × (Drain L I N → Drain L I N) =>
      ∀ u, x.1 = .Ok u → Same d x.2.1 ∧ ∃ t, S s t ∧ Held spot good x.2.2.1 x.2.1.load t ∧ ∀ id : Std.Usize, t.aliased id.val = decide (id ∈ x.2.2.2.1.keys))
    ?_ ⟨⟨rfl,rfl,rfl⟩,s,fun _ h => h,held,aliased,fun q => (by rw [loud] at q; cases q),new_kept fresh⟩ ran u rfl
  rintro ⟨bk,d1,q1,hs1,rounds,ch⟩ out ⟨kept,t,on,held,aliased,quiet,keep⟩ one
  dsimp only at kept held aliased quiet keep one
  have shows := held.shows
  unfold Drain.follow_chains_loop.body at one
  obtain ⟨⟨b,rounds1⟩,begin_,one⟩ := bind_ok.mp one
  have order := order_ok shows (fun q => (quiet q).1) begin_
  have keep := begin_kept begin_ keep
  obtain ⟨⟨rounds2,ch1⟩,chains,go⟩ := bind_ok.mp one
  clear one
  obtain ⟨rfl,follows⟩ : rounds2 = rounds1 ∧ Follows (sorted spot.key t) t ch1 := by
    cases b with
    | true =>
      cases same chains
      exact ⟨rfl,(quiet (begin_quiet begin_)).2⟩
    | false =>
      obtain ⟨_,made,chains⟩ := bind_ok.mp chains
      cases same chains
      refine ⟨rfl,?_⟩
      have := new_ok (s := t) made
      rwa [show (alloc.vec.Vec.deref rounds1.declared).val = rounds1.declared.val from deref_val _,order] at this
  dsimp only at go
  obtain ⟨⟨r2,q2,hs2,ch2,rounds3⟩,round,one⟩ := bind_ok.mp go
  cases r2 with
  | Err x =>
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨_,err,one⟩ := bind_ok.mp one
    cases same one
    exact fun v is => (residual_err err is).elim
  | Ok v =>
  obtain ⟨_,e,one⟩ := bind_ok.mp one
  cases same e
  obtain ⟨declared,⟨flag,shows2,aliased2,follows2⟩,keep2⟩ := chain_ok wide round ⟨rfl,shows,aliased,follows⟩ keep
  rw [order] at flag shows2 aliased2 follows2 keep2
  dsimp only at shows2 aliased2 follows2 one
  have after := held.next supplied.loader shows2 (Due.chained held.due _ _) (Meant.chained held.meant _ _) (grows_chained _ _ _)
  cases v with
  | false =>
    obtain ⟨b1,empty,one⟩ := bind_ok.mp one
    have : b1 = true := by
      rw [← same empty]
      have := shows2.noted.exports
      simpa [names] using this
    subst this
    cases same one
    exact fun _ _ => ⟨kept,_,on _ (.last flag.symm),after,aliased2⟩
  | true =>
  obtain ⟨⟨r3,q3⟩,exports,one⟩ := bind_ok.mp one
  cases r3 with
  | Err x =>
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨_,err,one⟩ := bind_ok.mp one
    cases same one
    exact fun v is => (residual_err err is).elim
  | Ok _ =>
  obtain ⟨_,e,one⟩ := bind_ok.mp one
  cases same e
  have shows3 := exports_ok wide exports shows2
  rw [shows2.noted.exports] at shows3
  obtain ⟨⟨r4,q4⟩,opt,one⟩ := bind_ok.mp one
  cases r4 with
  | Err x =>
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨_,err,one⟩ := bind_ok.mp one
    cases same one
    exact fun v is => (residual_err err is).elim
  | Ok _ =>
  obtain ⟨_,e,one⟩ := bind_ok.mp one
  cases same e
  have shows4 := optional_ok wide opt shows3
  obtain ⟨b1,empty,one⟩ := bind_ok.mp one
  obtain ⟨⟨r5,d2,bk2,q5⟩,run,one⟩ := bind_ok.mp one
  cases r5 with
  | Err x =>
    obtain ⟨_,e,one⟩ := bind_ok.mp one
    cases same e
    obtain ⟨_,err,one⟩ := bind_ok.mp one
    cases same one
    exact fun v is => (residual_err err is).elim
  | Ok _ =>
  obtain ⟨_,e,one⟩ := bind_ok.mp one
  cases same e
  cases same one
  obtain ⟨kept2,t2,drains,held5⟩ := run_ok wide (kept.supplied supplied) run (after.next supplied.loader shows4 (PeQueue.Due.fold Due.wish _ after.due) (PeQueue.Meant.fold Meant.wish _ after.meant) (PeQueue.grows_fold grows_wish _ _))
  refine ⟨kept.trans kept2,t2,fun u rest => on u (.more flag.symm drains rest),
    held5,fun id => ?_,fun q => ?_,?_⟩
  · rw [drains_aliased drains,PeQueue.fold_same State.aliased wish_aliased]; exact aliased2 id
  all_goals
    have idle : b1 = true → t2 = (names optional.val).foldl wish (chained (sorted spot.key t) t (sorted spot.key t)) := fun q => by
      rw [← same empty] at q
      have := shows4.queue.length_eq
      rw [List.isEmpty_iff.mp q] at this
      exact drained drains (List.length_eq_zero_iff.mp this)
    have same_ : sorted spot.key ((names optional.val).foldl wish (chained (sorted spot.key t) t (sorted spot.key t))) = sorted spot.key t := by
      unfold sorted
      rw [PeQueue.fold_same State.declared (fun s a => by unfold wish; split <;> [exact PeQueue.refer_declared ..; rfl]),chained_declared]
  · dsimp only at q ⊢
    rw [idle q,same_,declared,order]
    exact ⟨rfl,follows2.fallback,by rw [wish_there]; exact follows2.known⟩
  · have k := keep2 b1
    refine ⟨k.table,k.up,fun q => ?_⟩
    dsimp only at q ⊢
    rw [idle q,same_]
    intro k' p at_ yes
    rw [wish_linked] at yes
    exact k.fresh q k' p at_ yes

end
#print axioms end_ok
#print axioms chain_ok
#print axioms follow_ok

end PeQueueRust
