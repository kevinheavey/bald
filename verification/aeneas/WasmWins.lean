import WasmReplayMeaning

/-! Which definition of a name wins. The replay only knows which definition wasm-ld met first, and Bald's table of definitions is filled in
the order of the finished files. `wins` says what the two together know of the definition that the Lean linker chose, and
`Patched` makes it from that. -/
open CoreLink WasmLink WasmLink.Meaning
namespace WasmReplay

/-- Symbol `i` of file `e` defines `id` for the link: no COMDAT group takes it away. -/
structure Setting.Offered (g : Setting) (parsed : List Nat) (groups : Std.HashMap String Nat) (id e i : Nat) (sy : Symbol) (b : Nat) : Prop where
  file : parsed[b]? = some e
  symbol : (g.file e).symbols[i]? = some sy
  seen : isGlobal sy = true
  definition : isDefinition sy = true
  called : sy.name = g.spell id
  kept : ∀ z ∈ groupsOf (g.file e) sy, groups[z]? = some b

/-- What is known in the end of the definition of `id` that the Lean linker chose, symbol `i` of file `f`. -/
structure Setting.Wins (g : Setting) (parsed listed : List Nat) (first : List (Nat × Nat)) (groups : Std.HashMap String Nat) (id f i : Nat) : Prop where
  here : ∃ sy b, g.Offered parsed groups id f i sy b
  /-- All others are weak. If it is too, it came first, or the replay noted it. -/
  others : ∀ e i' sy b, g.Offered parsed groups id e i' sy b → (e,i') ≠ (f,i) → Symbol.weak sy = true ∧
    ((∀ sy, (g.file f).symbols[i]? = some sy → Symbol.weak sy = true) → (id,f) ∈ first ∨ Ended listed f e)
  notes : ∀ f', (id,f') ∈ first → (∀ sy, (g.file f).symbols[i]? = some sy → Symbol.weak sy = true) → f' = f

variable {g : Setting} {late : Bool} {turn : Nat} {left : List Nat} {v : View} {s : Loading} {pool : Pool Task}

/-- If any copy is strong, one that counts is. -/
theorem Sim.strong_offer (h : Sim g late turn left v s pool) (good : g.Good) {id : Nat} (strong : g.Strong v.parsed id) :
    ∃ e i sy b, g.Offered v.parsed s.groups id e i sy b ∧ Symbol.weak sy = false := by
  obtain ⟨c,m,x,mx,xi,xd,xw⟩ := strong
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨sy,ms,x_⟩ := (good.row (h.within c m)).1 x mx
  have start : sy.name = g.spell id ∧ isDefinition sy = true ∧ Symbol.weak sy = false :=
    ⟨by rw [← xi,x_.spells],by rw [← x_.definition]; exact xd,by rw [← x_.weak]; exact xw⟩
  clear x_ xi xd xw mx x m
  induction b using Nat.strongRecOn generalizing c sy with
  | _ b ih =>
    obtain ⟨called,d,w⟩ := start
    obtain ⟨at_,seen⟩ := List.mem_filter.mp ms
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp at_
    rw [Array.getElem?_toList] at hi
    by_cases kept : ∀ z ∈ groupsOf (g.file c) sy, s.groups[z]? = some b
    · exact ⟨c,i,sy,b,⟨hb,hi,seen,d,called,kept⟩,w⟩
    · obtain ⟨z,no⟩ := Classical.not_forall.mp kept
      obtain ⟨mz,no⟩ := Classical.not_imp.mp no
      obtain ⟨a,e,ab,ha,he,has,_⟩ := h.group hb (groups_there mz)
      have lt : a < b := by
        rcases Nat.lt_or_eq_of_le ab with l | rfl
        · exact l
        · exact absurd ha no
      have ne : c ≠ e := by
        rintro rfl
        have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hb).1 h.once).mp (hb.trans he.symm)
        omega
      obtain ⟨t,tm,tn,tz,tw⟩ := (good.agree c e (h.within c (List.mem_of_getElem? hb)) (h.within e (List.mem_of_getElem? he)) ne).held sy ms z mz has
      refine ih a lt e he t tm ⟨tn.trans called,?_,tw.trans w⟩
      cases q : t.definition with
      | undefined => simp [groupsOf,Definition.part?,q] at tz
      | _ => simp [isDefinition,q]

/-- A file has one definition of a name. -/
theorem Setting.Good.sole (good : g.Good) {e i j : Nat} {a b : Symbol} (lt : e < g.w.objects) (ha : (g.file e).symbols[i]? = some a)
    (hb : (g.file e).symbols[j]? = some b) (sa : isGlobal a = true) (sb : isGlobal b = true) (da : isDefinition a = true) (db : isDefinition b = true)
    (same : a.name = b.name) : i = j := by
  have once := good.once e lt
  rw [List.pairwise_filter] at once
  unfold seenOf at once
  rw [List.pairwise_filter,List.pairwise_iff_getElem] at once
  rw [← Array.getElem?_toList] at ha hb
  obtain ⟨li,ha⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lj,hb⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact absurd (by rw [ha,hb]; exact same) (once i j li lj c (by rw [ha]; exact sa) (by rw [hb]; exact sb) (by rw [ha]; exact da) (by rw [hb]; exact db))
  · exact c
  · exact absurd (by rw [ha,hb]; exact same.symm) (once j i lj li c (by rw [hb]; exact sb) (by rw [ha]; exact sa) (by rw [hb]; exact db) (by rw [ha]; exact da))

theorem forall₂_at {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ {k : Nat} {y : β}, ys[k]? = some y → ∃ x, xs[k]? = some x ∧ R x y := by
  induction h with
  | nil => intro k y e; simp at e
  | cons r _ ih =>
    intro k y e
    cases k with
    | zero => simp at e; subst e; exact ⟨_,rfl,r⟩
    | succ k => simpa using ih (by simpa using e)

theorem Sim.known_chosen (h : Sim g late turn left v s pool) {l : Link} (files : l.files = s.files) (groups : l.groups = s.groups)
    {id e i b : Nat} {sy : Symbol} (o : g.Offered v.parsed s.groups id e i sy b) : l.symbol? (b,i) = some sy ∧ l.offers (g.spell id) (b,i) = true := by
  obtain ⟨at_,defines⟩ := h.defines files groups o.file o.symbol
  refine ⟨at_,?_⟩
  have seen := o.seen
  simp only [isGlobal,Bool.not_eq_true',decide_eq_false_iff_not,not_or] at seen
  simp [Link.offers,defines.mpr ⟨o.definition,o.kept⟩,at_,o.called,seen.1,seen.2]

/-- **The definition that the Lean linker chose wins,** from what the replay and the order of the finished files say. -/
theorem wins (h : Sim g late turn left v s pool) (good : g.Good) (empty : v.stack = []) {l : Link} (files : l.files = s.files)
    (groups : l.groups = s.groups) (right : Chosen l) {id a i f : Nat} (lt : id < g.names) (row : (g.known s id).row = some (a,i))
    (chosen : l.chosen[g.spell id]? = some (a,i)) (hf : v.parsed[a]? = some f) : g.Wins v.parsed v.listed v.first s.groups id f i := by
  have offered := right.offered _ _ chosen
  simp only [Link.offers,Bool.and_eq_true] at offered
  obtain ⟨d,offered⟩ := offered
  obtain ⟨sy,at_,ok⟩ := (Option.any_eq_true _ _).mp offered
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
  have sym_ : (g.file f).symbols[i]? = some sy := by
    have : l.files[a]? = some (g.file f) := by rw [files,← Array.getElem?_toList,h.files,List.getElem?_map,hf]; rfl
    simpa [Link.symbol?,this] using at_
  obtain ⟨_,defines⟩ := h.defines files groups hf sym_
  obtain ⟨def_,kept⟩ := defines.mp d
  have here : g.Offered v.parsed s.groups id f i sy a := ⟨hf,sym_,by simp [isGlobal,ok.1.2,ok.2],def_,ok.1.1,kept⟩
  have weak_ : (∀ sy, (g.file f).symbols[i]? = some sy → Symbol.weak sy = true) → ¬g.Strong v.parsed id := by
    intro w strong
    obtain ⟨e,i',sy',b,o,s'⟩ := h.strong_offer good strong
    obtain ⟨at',offers⟩ := h.known_chosen files groups o
    rcases right.best _ _ _ offers at' with ⟨c,_,hc,_,_,one⟩ | ⟨w',_⟩
    · have := one s'
      rw [chosen] at hc; cases hc; cases this
      rw [o.symbol.symm.trans (by have := o.file.symm.trans hf; cases this; exact sym_) |> Option.some.inj] at s'
      rw [w sy sym_] at s'; cases s'
    · rw [w'] at s'; cases s'
  obtain ⟨x,at_id⟩ : ∃ x, v.state[id]? = some x := ⟨_,List.getElem?_eq_getElem (h.size.symm ▸ lt)⟩
  have same := h.names id x at_id
  have label : ¬g.Strong v.parsed id → x = .defined f true := by
    intro no
    cases x with
    | defined f' w =>
      cases w with
      | false => exact absurd ((h.holds id _ at_id).strongly f' rfl) no
      | true =>
        obtain ⟨a',i'',_,e,p,_⟩ := (h.holds id _ at_id).weakly f' rfl
        rw [row] at e; cases e
        rw [hf] at p; cases p; rfl
    | _ => simp only [Matches,row] at same; cases same.1
  refine ⟨⟨sy,a,here⟩,fun e i' sy' b o ne => ?_,fun f' m w => ?_⟩
  · obtain ⟨at',offers⟩ := h.known_chosen files groups o
    constructor
    · rcases right.best _ _ _ offers at' with ⟨c,_,hc,_,_,one⟩ | ⟨w',_⟩
      · cases w : Symbol.weak sy' with
        | true => rfl
        | false =>
          have := one w
          rw [chosen] at hc; cases hc; cases this
          have := o.file.symm.trans hf; cases this
          exact absurd rfl ne
      · exact w'
    · intro w
      have x_ := label (weak_ w)
      have different : e ≠ f := by
        rintro rfl
        exact ne (by rw [good.sole (h.within e (List.mem_of_getElem? hf)) o.symbol sym_ o.seen here.seen o.definition def_ (o.called.trans ok.1.1.symm)])
      have m : sy' ∈ seenOf (g.file e) := List.mem_filter.mpr ⟨List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact o.symbol),o.seen⟩
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp m
      have le := h.within e (List.mem_of_getElem? o.file)
      obtain ⟨x',hx,shows_⟩ := forall₂_at (good.rows e le) hk
      have id_ : x'.id = id := good.distinct _ _ (good.ids e le x' (List.mem_of_getElem? hx)) lt (by rw [shows_.spells,o.called])
      exact (h.holds id x at_id).earlier f x_ b e k different
        ⟨o.file,⟨x',hx,id_,by rw [shows_.definition]; exact o.definition⟩,by rw [empty]; simp,fun t ht => by rw [hk] at ht; cases ht; exact o.kept⟩
  · rcases (h.holds id x at_id).noted f' m with e | e
    · rw [label (weak_ w)] at e; cases e; rfl
    · exact absurd e (weak_ w)

section
variable {σ : Type} [bald_wasm_load_order.Foreign σ] [bald_wasm_load_order.Calls σ]

/-- **What the replay tells the rest of selection,** with files by their numbers. `parsed` and `listed` are the files of the link in the order
in which wasm-ld begins and ends them, and `first` are the names that the replay noted, each with a file. -/
structure Setting.Found (g : Setting) (l : Link) (parsed listed : List Nat) (first : List (Nat × Nat)) : Prop where
  files : l.files.toList = parsed.map g.file
  once : parsed.Nodup
  within : ∀ f ∈ parsed, f < g.w.objects
  eager : ∀ f < g.w.eager, f ∈ parsed
  same : listed.Perm parsed
  /-- A group is with the first file that has it. -/
  groups : ∀ z, l.groups[z]? = parsed.findIdx? fun f => (g.file f).comdats.any (·.name == z)
  notes : ∀ p ∈ first, p.2 ∈ parsed
  named : ∀ p ∈ first, ∃ f, ∃ x ∈ g.w.rows f, x.id = p.1
  /-- For each name that a file defines, `Wins` says which definition it has. -/
  wins : ∀ id a k, id < g.names → l.chosen[g.spell id]? = some (a,k) → ∃ f, parsed[a]? = some f ∧ g.Wins parsed listed first l.groups id f k
  /-- If a name has no definition, no file defines it, or only a library's is used. -/
  lacks : ∀ id e i sy b, l.chosen[g.spell id]? = none → g.Offered parsed l.groups id e i sy b → (l.supplied[g.spell id]?).isSome = true

/-- What both linkers did, once they are known to agree step by step. -/
theorem Sim.found {g : Setting} {v : View} {s : Loading} {pool : Pool Meaning.Task} {n} (sim : Sim g true n [] v s pool) (empty : v.stack = []) (good : g.Good)
    (eager : ∀ f < g.w.eager, f ∈ v.parsed) {l : Link} (files : l.files = s.files) (groups : l.groups = s.groups)
    (chosen : ∀ z, l.chosen[z]? = (s.names.getD z {}).row) (right : Chosen l) : g.Found l v.parsed v.listed v.first := by
  refine ⟨by rw [files]; exact sim.files,sim.once,sim.within,eager,by simpa [empty] using sim.sorted,
    by rw [groups]; exact sim.groups,fun p m => (sim.notes p m).1,fun p m => (sim.notes p m).2,fun id a k lt c => ?_,fun id e i sy b none_ o => ?_⟩
  rotate_left
  · obtain ⟨at_,offers⟩ := sim.known_chosen files groups (by rw [← groups]; exact o)
    rcases right.best _ _ _ offers at_ with ⟨c,d,some_,_⟩ | ⟨_,h⟩
    · rw [none_] at some_; cases some_
    · exact h
  have offered := right.offered _ _ c
  have within : a < v.parsed.length := by
    simp only [Link.offers,Bool.and_eq_true] at offered
    obtain ⟨sy,at_,_⟩ := (Option.any_eq_true _ _).mp offered.2
    obtain ⟨_,file,_⟩ := Option.bind_eq_some_iff.mp at_
    rw [files,← Array.getElem?_toList,sim.files] at file
    simpa using (List.getElem?_eq_some_iff.mp file).1
  exact ⟨_,List.getElem?_eq_getElem within,by rw [groups]; exact wins sim good empty files groups right lt ((chosen _).symm.trans c) c (List.getElem?_eq_getElem within)⟩

/-- **What Bald's replay returns determines the definition of each name.** The premises are those of `order_right`, and `l` is what the Lean
linker selects. -/
theorem definitions_right {i : bald_wasm_load_order.bald_wasm_load_order_types.Input} {o : bald_wasm_load_order.bald_wasm_load_order_types.Order} {p}
    (ran : bald_wasm_load_order.load_order.order i = Aeneas.Std.Result.ok o) (native : Native i) (provides : Provides i p)
    (fresh : NewIsEmpty σ) (selected : o.unselected.val = [])
    {g : Setting} (world_ : g.w = world i p) (names : g.names = i.names.val) (good : g.Good) {inputs es} (lists : g.Lists inputs 0 0 0 es)
    (placed : g.w.Placed es 0 0 0)
    {needs : List (Option Nat × String)} (named : ∀ i ∈ needs, g.Named i.1 i.2) (numbers : g.w.roots = needs.filterMap (·.1))
    {multiple : Bool} {pool pool' : Pool Meaning.Task} {work : List (List Meaning.Task)} {s : Loading}
    (shelved : shelveAll (#[],[]) inputs = .ok (pool,work))
    (run : Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map fun i => .need i.2) = .ok (s,pool'))
    {l : Link} (files : l.files = s.files) (groups : l.groups = s.groups) (chosen : ∀ z, l.chosen[z]? = (s.names.getD z {}).row) (right : Chosen l) :
    ∃ parsed listed others, o.list.val.map (·.val) = listed ++ others ∧ o.parse.val.map (·.val) = parsed ++ others ∧
      g.Found l parsed listed (o.first_definitions.val.map pair) ∧
      (i.complete = true → ∀ m, m ∈ o.unreached.val.map (·.val) ↔ ∃ f, g.w.member m = some f ∧ f ∉ parsed) ∧
      others = (List.range g.w.objects).filter (· ∉ parsed) := by
  obtain ⟨v,v',follows,rooted,parse,list,first,none_,left_⟩ := order_exact ran native provides fresh
  rw [← world_,← names] at follows
  rw [← world_] at rooted parse list left_
  obtain ⟨sim,empty⟩ := same_order good lists placed named numbers follows rooted (by rw [← none_,selected]; rfl) shelved run
  have eager_ : ∀ f < g.w.eager, f ∈ v'.parsed := fun f lt => Classical.byContradiction fun no =>
    (each_grows Rooted.grows rooted).begun f (follows.eager f (Nat.zero_le _) lt) ((sim.fresh f (Nat.lt_of_lt_of_le lt good.eager)).mpr no)
  refine ⟨v'.parsed,v'.listed,_,list,parse,?_,fun complete m => ?_,List.filter_congr fun f m => by simpa using sim.fresh f (by simpa using m)⟩
  rotate_left
  · have small : ∀ f, g.w.member m = some f → m < i.members.val.length := by
      intro f h
      rw [world_] at h
      cases e : i.members.val[m]? with
      | none => simp [world,e] at h
      | some => exact (List.getElem?_eq_some_iff.mp e).1
    rw [left_ complete,View.left,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨f,hf,h⟩ := (Option.any_eq_true _ _).mp h
      exact ⟨f,hf,(sim.fresh f (good.member m f hf).2.2).mp (of_decide_eq_true h)⟩
    · rintro ⟨f,hf,no⟩
      exact ⟨small f hf,(Option.any_eq_true _ _).mpr ⟨f,hf,decide_eq_true ((sim.fresh f (good.member m f hf).2.2).mpr no)⟩⟩
  rw [first]
  exact sim.found empty good eager_ files groups chosen right
end

#print axioms wins
#print axioms definitions_right
end WasmReplay
