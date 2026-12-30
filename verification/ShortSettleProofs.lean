import ShortExportAgree
import ShortReferProofs
import SystemLinkOriginFiles
import SystemLinkPrepareProofs
import ShortStorageProofs

/-! What the Lean linker knows of the names of a finished link without libraries. -/
namespace Short
open SystemLink (ObjectFile InputSymbol Location Choosing Owner Place Key Resolved Options Input Global Note)
open SystemLink.Meaning
open CoreLink (letters bind_ok)
open Std

/-- Options that leave the names alone: a static program for x86-64 in GNU ld's order, without `--defsym`, a script or a version script. -/
structure Simple (o : Options) : Prop where
  machine : o.machine = .x86
  script : o.script = none
  order : o.lazy = false
  definitions : o.definitions = []
  strict : o.tolerant = false ∧ o.ignored = []
  versions : o.versions.active = false
  kind : o.kind ≠ .shared

variable [Tag]
variable {x : Inputs} {es : List SystemLink.Entered} {c : Choosing}

omit [Tag] in
/-- More interned names change neither the numbers of the others nor those of the symbols. -/
theorem interned (ns : List String) : ∀ {r : Resolved} {log : List Note}, Resolved.Noted c r log →
    ∃ log', Resolved.Noted c (ns.foldl (fun r n => (r.intern c n id).1) r) log' ∧ (ns.foldl (fun r n => (r.intern c n id).1) r).names = r.names ∧
      ∀ k m, Resolved.Has r k m → Resolved.Has (ns.foldl (fun r n => (r.intern c n id).1) r) k m := by
  induction ns with
  | nil => intro r log h; exact ⟨log,h,rfl,fun _ _ a => a⟩
  | cons m ns ih =>
    intro r log h
    have same : (id : Global → Global) = Note.apply {name := m} := by
      funext g
      cases g
      simp [Note.apply,SystemLink.strict]
    have next := Resolved.intern_noted h {name := m}
    simp only [Resolved.note,← same] at next
    obtain ⟨log',h',names,has⟩ := ih next.1
    exact ⟨log',h',names.trans next.2.2.2,fun k n a => has k n (next.2.2.1 k n a)⟩

/-- After the search, each symbol of an object leads to the row of its name. -/
theorem collected (like : Like x es) {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} (h : c.History base needs es) (numbered : Numbered c)
    (q : SystemLink.Request) (none_ : q.assigned = []) :
    ∃ log, Resolved.Noted c (q.collect c) log ∧ (q.collect c).names.size = x.size ∧
      ∀ f < x.size, ∃ ks, (q.collect c).names[f]? = some ks ∧ Resolved.Numbered (q.collect c) c.files[f]! (max 1 c.files[f]!.symbols.size) ks := by
  obtain ⟨noted,size,all⟩ := Resolved.collect_noted c q.wanted
  unfold SystemLink.Request.collect
  rw [none_,List.foldl_nil]
  obtain ⟨_,h1,names1,has1⟩ := interned (Resolved.longest (Resolved.collect c q.wanted)) noted
  obtain ⟨log,h',names2,has2⟩ := interned (q.shadowed _) h1
  have names := names2.trans names1
  have has := fun k m a => has2 k m (has1 k m a)
  -- The order is the script, and then the objects.
  have shape : c.order.toList = .script :: (List.range x.size).map .object := by
    apply List.ext_getElem?
    intro i
    rw [Array.getElem?_toList]
    cases i with
    | zero => rw [h.start]; rfl
    | succ i =>
      rw [List.getElem?_cons_succ,List.getElem?_map]
      by_cases lt : i < x.size
      · obtain ⟨f,lost,at_,_⟩ := like.each i lt
        obtain ⟨k,order,_⟩ := h.order i _ at_
        rw [order,List.getElem?_range lt,numbered i k order]
        rfl
      · rw [Array.getElem?_eq_none (by have := h.length; have := like.size; omega),List.getElem?_eq_none (by simp; omega)]
        rfl
  have objects : ∀ n, ((List.range n).map SystemLink.Loaded.object).filter SystemLink.Loaded.isObject = (List.range n).map .object := by
    intro n
    exact List.filter_eq_self.mpr fun a m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  refine ⟨log,h',?_,fun f lt => ?_⟩
  · rw [names,size,shape]
    have : (SystemLink.Loaded.isObject .script) = false := rfl
    rw [List.filter_cons,this]
    simp [objects]
  · have split_ : c.order.toList = (.script :: (List.range f).map .object) ++ SystemLink.Loaded.object f :: ((List.range' (f+1) (x.size-(f+1))).map .object) := by
      rw [shape]
      have : List.range x.size = List.range f ++ f :: List.range' (f+1) (x.size-(f+1)) := by
        rw [List.range_eq_range',List.range_eq_range',← List.range'_succ,show x.size-(f+1)+1 = x.size-f by omega]
        have := List.range'_append (s := 0) (m := f) (n := x.size-f) (step := 1)
        rw [show f+(x.size-f) = x.size by omega] at this
        simpa using this.symm
      rw [this]
      simp
    obtain ⟨ks,at_,nums⟩ := all _ f _ split_
    have count : ((SystemLink.Loaded.script :: (List.range f).map .object).filter SystemLink.Loaded.isObject).length = f := by
      have : (SystemLink.Loaded.isObject .script) = false := rfl
      rw [List.filter_cons,this]
      simp [objects]
    rw [count] at at_
    refine ⟨ks,by rw [names]; exact at_,nums.1,nums.2.1,fun i low high => ?_⟩
    have := nums.2.2 i low high
    dsimp only at this ⊢
    split
    · rename_i z; rwa [ite_eq_left z] at this
    · rename_i z
      rw [ite_eq_right z] at this
      obtain ⟨k,a,b⟩ := this
      exact ⟨k,a,has _ _ b⟩

/-- The names that the layout gives in a program at a fixed address, or in one that can move. -/
def reserved (pie : Bool) : List (String × Nat) := (SystemLink.registerNames .x86).map (·,2) ++ SystemLink.OutputForm.names {pic := pie}

/-- What the layout does to a name, after the search. -/
def after (o : Options) (sections : HashSet String) (g : Global) : Global :=
  Resolved.overwrite o (Resolved.reserve (reserved o.kind.pic) sections g)

omit [Tag] in
/-- The loop that collects the names of the sections. -/
theorem titled_loop (files : Array ObjectFile) (s : String) : (forIn (m := Id) [:files.size] ({} : HashSet String) fun f sections => do
      let r ← forIn files[f]!.sections sections fun d sections =>
        if (d.alloc && Resolved.identifier d.name) = true then pure (ForInStep.yield (sections.insert ((Option.map (fun x : SystemLink.Scripted.Table => x.destination f d.name) none).getD d.name)))
        else pure (ForInStep.yield sections)
      pure (ForInStep.yield r)).run.contains s = true ↔
    ∃ f < files.size, ∃ d ∈ files[f]!.sections, d.alloc = true ∧ Resolved.identifier d.name = true ∧ d.name = s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  have done := numbers_loop (I := fun i (b : HashSet String) => ∀ s, b.contains s = true ↔ ∃ f < i, ∃ d ∈ files[f]!.sections, d.alloc = true ∧ Resolved.identifier d.name = true ∧ d.name = s)
    (f := fun f sections => do
      let r ← forIn files[f]!.sections sections fun d sections =>
        if (d.alloc && Resolved.identifier d.name) = true then pure (ForInStep.yield (sections.insert ((Option.map (fun x : SystemLink.Scripted.Table => x.destination f d.name) none).getD d.name)))
        else pure (ForInStep.yield sections)
      pure (ForInStep.yield r)) ?_ (k := files.size) (s := 0) (b := {}) (by simp)
  · rw [Nat.zero_add] at done
    exact done s
  · intro i b inv
    refine ⟨_,rfl,fun s => ?_⟩
    rw [← Array.forIn_toList]
    have inner := CoreLink.loop_run (P := fun before (b' : HashSet String) => ∀ s, b'.contains s = true ↔ b.contains s = true ∨
        ∃ d ∈ before, d.alloc = true ∧ Resolved.identifier d.name = true ∧ d.name = s) (xs := files[i]!.sections.toList) (b := b)
      (f := fun d sections => if (d.alloc && Resolved.identifier d.name) = true then pure (ForInStep.yield (sections.insert ((Option.map (fun x : SystemLink.Scripted.Table => x.destination i d.name) none).getD d.name)))
        else pure (ForInStep.yield sections)) (by simp) ?_
    · refine (inner s).trans ?_
      rw [inv]
      constructor
      · rintro (⟨f,lt,rest⟩ | ⟨d,md,rest⟩)
        · exact ⟨f,by omega,rest⟩
        · exact ⟨i,by omega,d,Array.mem_toList_iff.mp md,rest⟩
      · rintro ⟨f,lt,d,md,rest⟩
        by_cases e : f = i
        · subst e; exact .inr ⟨d,Array.mem_toList_iff.mpr md,rest⟩
        · exact .inl ⟨f,by omega,d,md,rest⟩
    · intro before d after b' _ inv'
      split
      · rename_i yes
        refine ⟨_,rfl,fun s => ?_⟩
        simp only [Bool.and_eq_true] at yes
        simp only [Option.map_none,Option.getD_none,HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,inv',List.mem_append,List.mem_singleton]
        constructor
        · rintro (rfl | h | ⟨e,me,rest⟩)
          · exact .inr ⟨d,.inr rfl,yes.1,yes.2,rfl⟩
          · exact .inl h
          · exact .inr ⟨e,.inl me,rest⟩
        · rintro (h | ⟨e,me | rfl,rest⟩)
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨e,me,rest⟩)
          · exact .inl rest.2.2
      · rename_i no
        refine ⟨_,rfl,fun s => ?_⟩
        simp only [inv',List.mem_append,List.mem_singleton]
        constructor
        · rintro (h | ⟨e,me,rest⟩)
          · exact .inl h
          · exact .inr ⟨e,.inl me,rest⟩
        · rintro (h | ⟨e,me | rfl,rest⟩)
          · exact .inl h
          · exact .inr ⟨e,me,rest⟩
          · exact absurd (by simp [rest.1,rest.2.1]) no

/-- If no name has two definitions, the names of the finished link are those of the search, apart from those that the layout supplies and from COMMON storage. -/
theorem settled {o : Options} (simple : Simple o) {asked : List Name} (names : ∀ n : String, letters n ∈ asked ↔ n ∈ (SystemLink.request o).wanted) {gs : List Group}
    {inputs : List Input} (same : Choosing.Pairs SameInput gs inputs) (once : SystemLink.single o inputs = true)
    {fate : SystemLink.Fate} {index : HashMap String Nat} (ok : SystemLink.settleNames o inputs = .ok (fate,index)) :
    let x := select #[] asked gs
    ∃ c es sections r, c.History (SystemLink.request o).base (SystemLink.request o).needs es ∧ Numbered c ∧ Like x es ∧ (∀ i < x.size, Labelled x[i]! c.files[i]!) ∧
      c.files.size = x.size ∧ fate.link = SystemLink.Linkage.make r ∧ fate.table = none ∧ r.files = c.files ∧ r.dropped = c.dropped ∧ r.names = ((SystemLink.request o).collect c).names ∧
      r.globals = ((SystemLink.request o).collect c).globals.map (after o sections) ∧
      (∀ s : String, sections.contains s = true ↔ ∃ f < c.files.size, ∃ d ∈ c.files[f]!.sections, d.alloc = true ∧ Resolved.identifier d.name = true ∧ d.name = s) ∧
      (∃ loader, fate.options = {o with interp := loader}) ∧ r.index = ((SystemLink.request o).collect c).index ∧ c.multiple = o.multiple ∧ r.libraries = #[] := by
  unfold SystemLink.settleNames at ok
  have given : SystemLink.supplied o inputs = inputs := by unfold SystemLink.supplied; rw [simple.machine]; rfl
  rw [given] at ok
  obtain ⟨⟨r,script⟩,chosen,ok⟩ := bind_ok.mp ok
  replace chosen : Resolved.run (SystemLink.request o) inputs = .ok (r,script) := by
    unfold SystemLink.single at once
    cases one : (SystemLink.request o).choose inputs with
    | error => rw [one] at once; cases once
    | ok c =>
      have ran : Resolved.run (SystemLink.request o) inputs = .ok ((SystemLink.request o).finish ((SystemLink.request o).collect c)) := by
        unfold Resolved.run; rw [one]; rfl
      have strict : SystemLink.attempt o (SystemLink.request o) inputs = .ok ((SystemLink.request o).finish ((SystemLink.request o).collect c)) := by
        unfold SystemLink.attempt; rw [simple.order]; exact ran
      rw [ran,← chosen,SystemLink.resolve_strict strict]
  obtain ⟨c,es,h,numbered,eq,like,size,files,many⟩ := reference_selects (SystemLink.Request.assigned_none (q := SystemLink.request o) simple.script) names same chosen
  dsimp only at ok
  obtain ⟨r1,one,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨r2,two,ok⟩ := bind_ok.mp ok
  cases ok
  have request_ : SystemLink.request o = {machine := .x86, roots := SystemLink.roots o ++ o.pulled, source := none, defined := o.definitions.map (·.name), multiple := o.multiple, lld := false, form := {shared := false, pic := o.kind.pic, static := o.static}, gc := o.gc} := by
    have : (o.kind == .shared) = false := by simpa using simple.kind
    unfold SystemLink.request
    rw [simple.machine,simple.script,simple.order,this]
    rfl
  obtain ⟨sections,finish_,titles⟩ : ∃ sections, (r,script) = ({(SystemLink.request o).collect c with
      globals := ((SystemLink.request o).collect c).globals.map (Resolved.reserve (reserved o.kind.pic) sections)},none) ∧
      ∀ s : String, sections.contains s = true ↔ ∃ f < ((SystemLink.request o).collect c).files.size, ∃ d ∈ ((SystemLink.request o).collect c).files[f]!.sections,
        d.alloc = true ∧ Resolved.identifier d.name = true ∧ d.name = s := by
    rw [eq,request_]
    have static_ : o.static = true → o.kind.pic = false := by
      unfold Options.static
      cases o.kind <;> simp [SystemLink.Output.pic]
    have : ({shared := false, pic := o.kind.pic, static := o.static} : SystemLink.OutputForm).names = SystemLink.OutputForm.names {pic := o.kind.pic} := by
      cases s : o.static
      · rfl
      · rw [static_ s]; rfl
    refine ⟨_,?_,titled_loop _⟩
    unfold reserved
    rw [← this]
    rfl
  -- No option changes a name.
  unfold Resolved.adjust at one
  dsimp only at one
  rw [simple.definitions,List.foldlM_nil] at one
  obtain ⟨_,same,one⟩ := bind_ok.mp one
  cases same
  obtain ⟨_,_,one⟩ := bind_ok.mp one
  cases one
  unfold Resolved.localize at two
  rw [Resolved.beside_gnu _ simple.order] at two
  dsimp only at two
  rw [simple.versions] at two
  simp only [Bool.not_false,ite_true] at two
  cases two
  -- Keep the collected globals out of the preceding case splits.
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj finish_
  have collect_ : ((SystemLink.request o).collect c).files = c.files ∧ ((SystemLink.request o).collect c).dropped = c.dropped := by
    obtain ⟨_,noted,_⟩ := (SystemLink.request o).collect_noted c
    exact ⟨noted.same.1,noted.same.2.1⟩
  have link : ∀ (o : Options) (l : SystemLink.Linkage), o.script = none → o.machine = .x86 → (SystemLink.Fate.make o (SystemLink.Thunk.add o l)).link = l := by
    intro o l script machine
    have quiet : SystemLink.Thunk.add o l = l := by unfold SystemLink.Thunk.add; simp [machine,SystemLink.Thunk.branches]
    rw [quiet]
    unfold SystemLink.Fate.make
    rw [script]
    rfl
  have options_ : ∀ (o : Options) (l : SystemLink.Linkage), o.script = none → (SystemLink.Fate.make o l).options = o := by
    intro o l script
    unfold SystemLink.Fate.make
    rw [script]
    rfl
  have plain_ : ∀ (o : Options), o.script = none → ∀ i, ∃ j, {o with script := none, interp := i} = {o with interp := j} := by
    intro o script i
    exact ⟨i,by rw [← script]⟩
  rw [link _ _ (by rfl) (by exact simple.machine),options_ _ _ (by rfl)]
  refine ⟨c,es,sections,?r,h,numbered,like,files,size,?a,?t,?b,?d,?c,?f,?e,?o,?i⟩
  case o => exact plain_ o simple.script _
  case a => rfl
  case t => rfl
  case i =>
    refine ⟨rfl,many.trans (by rw [request_]),?_⟩
    -- All files are objects.
    obtain ⟨_,noted,_⟩ := (SystemLink.request o).collect_noted c
    have none_ : es.filterMap SystemLink.Entered.library? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem he
      obtain ⟨_,_,at_,_⟩ := like.each i (by rw [like.size]; exact lt)
      rw [List.getElem?_eq_getElem lt] at at_
      rw [Option.some.inj at_]; rfl
    have all := h.libraries
    rw [none_] at all
    exact noted.same.2.2.1.trans (Array.toList_eq_nil_iff.mp all.eq_nil)
  case b => exact collect_.1
  case d => exact collect_.2
  case c => rfl
  case e => rw [← collect_.1]; exact titles
  case f =>
    rw [Array.map_map]
    apply Array.map_congr_left
    intro g _
    simp only [Function.comp,simple.strict.1,simple.strict.2,Bool.false_or,List.contains_nil,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
    unfold after Resolved.overwrite
    simp only [simple.script]

/-! ## Numbers of symbols -/

omit [Tag] in
theorem push_old {α : Type} [Inhabited α] {xs : Array α} {y : α} {i : Nat} (lt : i < xs.size) : (xs.push y)[i]! = xs[i]! := by
  rw [getElem!_pos _ i (by simp; omega),getElem!_pos xs i lt,Array.getElem_push_lt lt]

omit [Tag] in
theorem push_new {α : Type} [Inhabited α] {xs : Array α} {y : α} : (xs.push y)[xs.size]! = y := by
  rw [getElem!_pos _ _ (by simp)]; simp

omit [Tag] in
theorem append_old {α : Type} [Inhabited α] {xs ys : List α} {i : Nat} (lt : i < xs.length) : (xs++ys)[i]! = xs[i]! := by
  rw [getElem!_pos _ i (by simp; omega),getElem!_pos xs i lt,List.getElem_append_left lt]

omit [Tag] in
theorem append_new {α : Type} [Inhabited α] {xs : List α} {y : α} : (xs++[y])[xs.length]! = y := by
  rw [getElem!_pos _ _ (by simp)]; simp

omit [Tag] in
/-- The bases ascend, and a search finds the last one at or before a number. -/
theorem search_last (l : SystemLink.Linkage) {k : Nat} : ∀ {fuel low high : Nat}, high-low ≤ 2^fuel → low < high → high ≤ l.bases.size → l.bases[low]! ≤ k →
    (∀ j, high ≤ j → j < l.bases.size → k < l.bases[j]!) → (∀ i j, i ≤ j → j < l.bases.size → l.bases[i]! ≤ l.bases[j]!) →
    l.bases[l.search k (fuel+1) low high]! ≤ k ∧ l.search k (fuel+1) low high < l.bases.size ∧ ∀ j, l.search k (fuel+1) low high < j → j < l.bases.size → k < l.bases[j]! := by
  intro fuel
  induction fuel with
  | zero =>
    intro low high small lt le at_ behind up
    unfold SystemLink.Linkage.search
    rw [ite_eq_left (by omega)]
    exact ⟨at_,by omega,fun j a b => behind j (by omega) b⟩
  | succ fuel ih =>
    intro low high small lt le at_ behind up
    unfold SystemLink.Linkage.search
    split
    · exact ⟨at_,by omega,fun j a b => behind j (by omega) b⟩
    · have pow : 2^(fuel+1) = 2*2^fuel := by rw [Nat.pow_succ]; omega
      dsimp only
      split
      · rename_i here
        exact ih (by omega) (by omega) le here behind up
      · rename_i past
        refine ih (by omega) (by omega) (by omega) at_ (fun j a b => ?_) up
        have := up ((low+high)/2) j a b
        omega

omit [Tag] in
/-- Where the numbers of each file start. -/
theorem bases_spec (r : Resolved) : (SystemLink.Linkage.make r).bases.size = (SystemLink.Linkage.allocate r).files.size ∧
    (∀ f, f < (SystemLink.Linkage.allocate r).files.size → (SystemLink.Linkage.allocate r).globals.size ≤ (SystemLink.Linkage.make r).bases[f]!) ∧
    ∀ f g, f < g → g < (SystemLink.Linkage.allocate r).files.size →
      (SystemLink.Linkage.make r).bases[f]!+(SystemLink.Linkage.allocate r).files[f]!.symbols.size ≤ (SystemLink.Linkage.make r).bases[g]! := by
  unfold SystemLink.Linkage.make
  generalize SystemLink.Linkage.allocate r = s
  simp only [← Array.forIn_toList,Id.run_bind,Id.run_pure]
  have all := CoreLink.loop_run (xs := s.files.toList) (b := ((#[] : Array Nat),s.globals.size))
    (f := fun f (r : Array Nat × Nat) => pure (ForInStep.yield (r.1.push r.2,r.2+f.symbols.size)))
    (P := fun done (t : Array Nat × Nat) => t.1.size = done.length ∧ s.globals.size ≤ t.2 ∧ (∀ f, f < done.length → s.globals.size ≤ t.1[f]! ∧ t.1[f]!+done[f]!.symbols.size ≤ t.2) ∧
      ∀ f g, f < g → g < done.length → t.1[f]!+done[f]!.symbols.size ≤ t.1[g]!) ⟨rfl,Nat.le_refl _,by simp,by simp⟩ ?_
  · obtain ⟨a,b,c,d⟩ := all
    refine ⟨a.trans (Array.length_toList),fun f lt => (c f (by simpa using lt)).1,fun f g lt lg => ?_⟩
    have := d f g lt (by simpa using lg)
    rwa [show s.files.toList[f]! = s.files[f]! by simp [getElem!_def]] at this
  · intro before x after t _ ⟨a,b,c,d⟩
    refine ⟨_,rfl,by simp [a],by dsimp only; omega,fun f lt => ?_,fun f g lt lg => ?_⟩
    · dsimp only
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at lt
      by_cases old : f < before.length
      · have := c f old
        rw [push_old (by omega),append_old old]
        omega
      · obtain rfl : f = before.length := by omega
        rw [append_new,← a,push_new]
        omega
    · dsimp only
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at lg
      rw [push_old (by omega),append_old (by omega)]
      by_cases old : g < before.length
      · rw [push_old (by omega)]; exact d f g lt old
      · obtain rfl : g = before.length := by omega
        rw [← a,push_new]
        exact (c f (by omega)).2

omit [Tag] in
/-- The number of a local symbol leads back to it. -/
theorem origin_back (r : Resolved) {f i : Nat} (hf : f < (SystemLink.Linkage.allocate r).files.size) (hi : i < (SystemLink.Linkage.allocate r).files[f]!.symbols.size) :
    (SystemLink.Linkage.make r).origin ((SystemLink.Linkage.make r).bases[f]!+i) = (f,i) := by
  obtain ⟨size,_,up⟩ := bases_spec r
  have up' : ∀ i j, i ≤ j → j < (SystemLink.Linkage.make r).bases.size → (SystemLink.Linkage.make r).bases[i]! ≤ (SystemLink.Linkage.make r).bases[j]! := by
    intro i j le lt
    by_cases e : i = j
    · rw [e]; exact Nat.le_refl _
    · have := up i j (by omega) (by omega)
      omega
  unfold SystemLink.Linkage.origin
  dsimp only
  have enough : (SystemLink.Linkage.make r).bases.size-0 ≤ 2^((SystemLink.Linkage.make r).bases.size.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨a,b,d⟩ := search_last (SystemLink.Linkage.make r) (k := (SystemLink.Linkage.make r).bases[f]!+i) enough (by omega) (Nat.le_refl _)
    (Nat.le_trans (up' 0 f (Nat.zero_le _) (by omega)) (Nat.le_add_right _ _)) (fun j a b => by omega) up'
  rw [show (SystemLink.Linkage.make r).bases.size.log2+1+1 = (SystemLink.Linkage.make r).bases.size.log2+2 from rfl] at a b d
  generalize (SystemLink.Linkage.make r).search _ _ _ _ = s at a b d ⊢
  have : s = f := by
    rcases Nat.lt_trichotomy s f with lt | e | lt
    · have := d f lt (by omega); omega
    · exact e
    · have := up f s lt (by omega); omega
  subst this
  rw [Nat.add_sub_cancel_left]

omit [Tag] in
theorem allocate_names (r : Resolved) {f : Nat} (lt : f < r.names.size) : (SystemLink.Linkage.allocate r).names[f]! = r.names[f]! := by
  unfold SystemLink.Linkage.allocate
  simp only [Id.run_bind]
  split
  · rfl
  · exact push_old lt

/-! ## The finished link -/

omit [Tag] in
theorem stored_number {r : Resolved} {j size : Nat} {n : String}
    (symbol : (SystemLink.Linkage.allocate r).files[r.files.size]!.symbols[j]! = ⟨n,1,1,0,.inside j,0,size,0⟩) :
    j ≠ 0 ∧ j < (SystemLink.Linkage.allocate r).files[r.files.size]!.symbols.size := by
  constructor
  · rintro rfl
    rcases allocate_added r with same | ⟨last,ks,added⟩
    · rw [same,getElem!_neg r.files r.files.size (Nat.lt_irrefl _)] at symbol
      cases symbol
    · rw [show (SystemLink.Linkage.allocate r).files[r.files.size]! = last by rw [added.files]; exact push_new,getElem!_def,added.filled.first.2] at symbol
      cases symbol
  · apply Classical.byContradiction
    intro no
    rw [getElem!_neg _ j no] at symbol
    cases symbol

/-- What a name without a definition gets from the layout. This is about the inputs only: nothing refers to one of the few names that only one of
them knows, such as `__GNU_EH_FRAME_HDR`, and no object defines a name that GNU ld's default script assigns, such as `_end`. -/
structure Supplied (x : Inputs) (o : Options) (ch : Choosing) (sections : HashSet String) (name : String) : Prop where
  known : (ch.owner name).1 = .undefined → (allotted x o.kind.pic name = true ↔
    (((reserved o.kind.pic).map (·.1)).contains name ||
      ((name.dropPrefix? "__start_").any fun s => sections.contains s.toString) || (name.dropPrefix? "__stop_").any fun s => sections.contains s.toString) = true)
  own : (ch.owner name).1 = .undefined ∨ Resolved.assignedNames.contains name = false
  alone : ∀ l s, (ch.owner name).1 ≠ .shared l s

omit [Tag] in
theorem after_name (o : Options) (sections : HashSet String) (g : Global) : (after o sections g).name = g.name := by
  unfold after Resolved.overwrite Resolved.reserve
  repeat' split
  all_goals rfl

omit [Tag] in
theorem lookup_there {l : List (String × Nat)} {n : String} {v : Nat} (h : l.lookup n = some v) : (l.map (·.1)).contains n = true := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rw [List.lookup_cons] at h
    rw [List.map_cons,List.contains_cons]
    split at h
    · rename_i same; rw [same]; rfl
    · rw [ih h,Bool.or_true]

omit [Tag] in
theorem lookup_absent {l : List (String × Nat)} {n : String} (h : l.lookup n = none) : ¬ (l.map (·.1)).contains n = true := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.lookup_cons] at h
    rw [List.map_cons,List.contains_cons]
    split at h
    · cases h
    · rename_i other; rw [other,Bool.false_or]; exact ih h

omit [Tag] in
/-- What the layout leaves of the choice of the search. -/
theorem after_owner {o : Options} {ch : Choosing} {sections : HashSet String} {g : Global} (own : (g.owner,g.weak) = ch.owner g.name)
    (sup : Supplied x o ch sections g.name) : (after o sections g).owner =
      if (ch.owner g.name).1 = .undefined ∧ allotted x o.kind.pic g.name = true then .layout true else (ch.owner g.name).1 := by
  have owner : g.owner = (ch.owner g.name).1 := by rw [← own]
  have known := sup.known
  have edges : Resolved.bound sections g.name = (((g.name.dropPrefix? "__start_").any fun s => sections.contains s.toString) ||
      (g.name.dropPrefix? "__stop_").any fun s => sections.contains s.toString) := by simp [Resolved.bound]
  have result : (Resolved.reserve (reserved o.kind.pic) sections g).owner =
      if (ch.owner g.name).1 = .undefined ∧ allotted x o.kind.pic g.name = true then .layout true else (ch.owner g.name).1 := by
    unfold Resolved.reserve
    by_cases none_ : (ch.owner g.name).1 = .undefined
    · have known := known none_
      rw [Bool.or_assoc,← edges] at known
      rw [owner,none_]
      by_cases edge : Resolved.bound sections g.name = true
      · rw [ite_eq_left (by rw [edge]; rfl),ite_eq_left ⟨rfl,known.mpr (by rw [edge,Bool.or_true])⟩]
      · rw [Bool.not_eq_true] at edge
        rw [edge,Bool.or_false] at known
        rw [edge,ite_eq_right (by simp),ite_eq_left (by rfl)]
        cases found : (reserved o.kind.pic).lookup g.name with
        | some v =>
          rw [ite_eq_left ⟨rfl,known.mpr (lookup_there found)⟩]
        | none =>
          rw [ite_eq_right fun h => lookup_absent found (known.mp h.2)]
          exact owner.trans none_
    · have e : ((ch.owner g.name).1 == Owner.undefined) = false := by simpa using none_
      rw [owner,ite_eq_right (by
        cases own : (ch.owner g.name).1 with
        | undefined => exact absurd own none_
        | shared l s => exact absurd own (sup.alone l s)
        | _ => simp),ite_eq_right (by rw [e]; simp),ite_eq_right fun h => none_ h.1]
      exact owner
  have name : (Resolved.reserve (reserved o.kind.pic) sections g).name = g.name := by
    unfold Resolved.reserve
    repeat' split
    all_goals rfl
  unfold after
  generalize Resolved.reserve (reserved o.kind.pic) sections g = h at result name ⊢
  unfold Resolved.overwrite
  split
  · rename_i set
    simp only [Bool.and_eq_true] at set
    rcases sup.own with e | e
    · rw [e] at result ⊢
      by_cases some_ : allotted x o.kind.pic g.name = true
      · simp [some_]
      · have : h.own = false := by unfold SystemLink.Global.own; rw [result]; simp [some_]
        rw [this] at set; cases set.2
    · rw [name,e] at set; cases set.1.2
  · exact result

omit [Tag] in
theorem after_kinds (o : Options) (sections : HashSet String) (g : Global) : (after o sections g).owner = .layout true ∨ (after o sections g).owner = g.owner := by
  unfold after Resolved.overwrite Resolved.reserve
  repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl

/-- **What a finished link knows of its names.** -/
theorem joined {o : Options} {ch : Choosing} {sections : HashSet String} {r : Resolved} {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand}
    (h : ch.History base needs es) (script : base.offers = #[]) (numbered : Numbered ch) (like : Like x es) (simple : Simple o)
    (files : r.files = ch.files) (size : ch.files.size = x.size) (same : ∀ i < x.size, SameObject x[i]! ch.files[i]!)
    (names : r.names = ((SystemLink.request o).collect ch).names) (globals : r.globals = ((SystemLink.request o).collect ch).globals.map (after o sections))
    (sup : ∀ f < x.size, ∀ i < x[f]!.symbols.size, x[f]!.symbols[i]!.bind ≠ 0 → ∀ n : String, letters n = x[f]!.symbols[i]!.name → Supplied x o ch sections n)
    {c : Case} (link : c.link = SystemLink.Linkage.make r) (moves : c.plan.options.kind.pic = o.kind.pic) : Joined x c ch (storageOf c.link x.size) := by
  have stored := SystemLink.Linkage.allocate_stored r
  have source : c.link.source = SystemLink.Linkage.allocate r := by rw [link]; rfl
  have file_ : ∀ f < x.size, c.link.source.files[f]! = ch.files[f]! := by
    intro f lt
    rw [source,getElem!_def,getElem!_def,stored.files f (by rw [files]; omega),files]
  obtain ⟨log,noted,count,all⟩ := collected like h numbered (SystemLink.request o) (SystemLink.Request.assigned_none (q := SystemLink.request o) simple.script)
  have rows : c.link.source.globals.size = ((SystemLink.request o).collect ch).globals.size := by rw [source,stored.size,globals,Array.size_map]
  have symbols_ : ∀ f < x.size, ∀ i < x[f]!.symbols.size, i ≠ 0 → SameSymbol x[f]!.symbols[i]! ch.files[f]!.symbols[i]! := by
    intro f hf i hi ne
    obtain ⟨_,bind,kind,same_,place⟩ := (same f hf).symbols i x[f]!.symbols[i]! (by rw [getElem!_pos x[f]!.symbols i hi]; exact Array.getElem?_eq_getElem hi) ne
    exact ⟨bind,kind,((same f hf).values i x[f]!.symbols[i]! (by rw [getElem!_pos x[f]!.symbols i hi]; exact Array.getElem?_eq_getElem hi) ne).1,same_,place⟩
  -- The number of a symbol, and what that number stands for.
  have number : ∀ f < x.size, ∀ i < x[f]!.symbols.size, i ≠ 0 → if x[f]!.symbols[i]!.bind = 0 then c.link.source.names[f]![i]! = none else
      ∃ k g, c.link.source.names[f]![i]! = some k ∧ ((SystemLink.request o).collect ch).globals[k]? = some g ∧ letters g.name = x[f]!.symbols[i]!.name := by
    intro f hf i hi ne
    obtain ⟨ks,at_,len,_,each⟩ := all f hf
    have wide : i < ch.files[f]!.symbols.size := by rw [(same f hf).count]; exact hi
    have names_ : c.link.source.names[f]! = ks := by
      rw [source,allocate_names r (by rw [names,count]; exact hf),names,getElem!_def,at_]
    have bind := (symbols_ f hf i hi ne).bind
    have := each i (by omega) (by omega)
    dsimp only at this
    rw [names_]
    split
    · rename_i z
      rw [ite_eq_left (bind.trans z)] at this
      rw [getElem!_def,this]
    · rename_i z
      rw [ite_eq_right (fun e => z (bind.symm.trans e))] at this
      obtain ⟨k,a,g,hg,name⟩ := this
      refine ⟨k,g,by rw [getElem!_def,a],hg,?_⟩
      have plain := (same f hf).plain i wide
      obtain ⟨spelt,_⟩ := (same f hf).symbols i x[f]!.symbols[i]! (by rw [getElem!_pos x[f]!.symbols i hi]; exact Array.getElem?_eq_getElem hi) ne
      rw [name,← spelt]
      refine congrArg letters ?_
      split
      · rw [SystemLink.referenceName,SystemLink.splitVersion,plain]; rfl
      · rw [SystemLink.definedNames,plain]; rfl
  refine ⟨fun f hf i hi ne => by rw [file_ f hf]; exact symbols_ f hf i hi ne,fun f hf n => ?_,fun f hf i hi ne z => ?_,fun f hf i hi ne z => ?_,fun k => ?_⟩
  · unfold storageOf
    rw [ite_eq_right (by dsimp only; omega)]
  · have := number f hf i hi ne
    rw [ite_eq_left z] at this
    have key : c.link.key f i = c.link.bases[f]!+i := by unfold SystemLink.Linkage.key; rw [this]; rfl
    obtain ⟨_,low,_⟩ := bases_spec r
    have wide : f < (SystemLink.Linkage.allocate r).files.size := by
      have := stored.files f (by rw [files]; omega)
      rw [Array.getElem?_eq_getElem (show f < r.files.size by rw [files]; omega)] at this
      exact (Array.getElem?_eq_some_iff.mp this).1
    have local_ : c.link.isGlobal (c.link.key f i) = false := by
      have := low f wide
      unfold SystemLink.Linkage.isGlobal
      rw [key,link]
      refine decide_eq_false (p := (SystemLink.Linkage.make r).bases[f]!+i < (SystemLink.Linkage.allocate r).globals.size) ?_
      omega
    refine ⟨local_,?_⟩
    unfold SystemLink.Linkage.definition
    rw [local_,key]
    have back := origin_back r (f := f) (i := i) wide (by rw [← source,file_ f hf,(same f hf).count]; exact hi)
    rw [link] at key ⊢
    rw [back]
    rfl
  · have := number f hf i hi ne
    rw [ite_eq_right z] at this
    obtain ⟨k,g,name_,row,spelt⟩ := this
    have key : c.link.key f i = k := by unfold SystemLink.Linkage.key; rw [name_]; rfl
    have small := (Array.getElem?_eq_some_iff.mp row).1
    refine ⟨by unfold SystemLink.Linkage.isGlobal; rw [key,rows]; simpa using small,?_⟩
    rw [key]
    obtain ⟨own,_⟩ := noted.marks row
    have sup := sup f hf i hi z g.name spelt
    have chosen := after_owner own sup
    have row' : r.globals[k]? = some (after o sections g) := by rw [globals,Array.getElem?_map,row]; rfl
    dsimp only
    cases won : ch.owner g.name with
    | mk w weak =>
      rw [won] at chosen
      dsimp only at chosen
      have stays : (∀ n a, w ≠ .common n a) → c.link.source.globals[k]! = after o sections g := by
        intro other
        rw [source,getElem!_def,stored.same k _ row' (by
          intro n a e
          rw [chosen] at e
          split at e
          · cases e
          · exact other n a e)]
      cases w with
      | undefined =>
        rw [stays (by simp),after_name,won]
        refine ⟨spelt,?_⟩
        dsimp only
        rw [chosen,moves]
        by_cases some_ : allotted x o.kind.pic g.name = true
        · simp [some_]
        · simp [some_]
      | regular p j =>
        rw [stays (by simp),after_name,won]
        refine ⟨spelt,?_⟩
        dsimp only
        rw [chosen]
        simp
      | common n a =>
        rw [ite_eq_right (by simp)] at chosen
        obtain ⟨j,at_,symbol,_⟩ := stored.own k _ n a row' chosen
        have at_ : c.link.source.globals[k]! = {after o sections g with owner := .regular r.files.size j} := by rw [source,getElem!_def,at_]
        rw [at_]
        dsimp only
        rw [after_name,won]
        refine ⟨spelt,_,j,rfl,by rw [source,symbol,after_name],?_⟩
        unfold storageOf
        dsimp only
        rw [source]
        rw [ite_eq_left ⟨by rw [files,size],stored_number symbol⟩,symbol,after_name]
      | shared l j =>
        have := owner_same like h script numbered g.name
        rw [won] at this
        exact this.elim
      | layout m =>
        have := owner_same like h script numbered g.name
        rw [won] at this
        exact this.elim
  · have never : ∀ l j, c.link.isGlobal k = true → c.link.source.globals[k]!.owner ≠ .shared l j := by
      intro l j is e
      have small : k < c.link.source.globals.size := by simpa [SystemLink.Linkage.isGlobal] using is
      rw [rows] at small
      have row : ((SystemLink.request o).collect ch).globals[k]? = some ((SystemLink.request o).collect ch).globals[k] := Array.getElem?_eq_getElem small
      generalize ((SystemLink.request o).collect ch).globals[k] = g at row
      have row' : r.globals[k]? = some (after o sections g) := by rw [globals,Array.getElem?_map,row]; rfl
      obtain ⟨own,_⟩ := noted.marks row
      by_cases com : ∃ n a, (after o sections g).owner = .common n a
      · obtain ⟨n,a,com⟩ := com
        obtain ⟨i,at_,_⟩ := stored.own k _ n a row' com
        rw [source,getElem!_def,at_] at e
        cases e
      · have at_ := stored.same k _ row' (fun n a e => com ⟨n,a,e⟩)
        rw [source,getElem!_def,at_] at e
        rcases after_kinds o sections g with e' | e'
        · rw [e'] at e; cases e
        · have := owner_same like h script numbered g.name
          rw [← own,← e',e] at this
          exact this.elim
    unfold SystemLink.Plan.libraryRow SystemLink.Plan.place
    rw [show c.plan.link = c.link from rfl]
    unfold SystemLink.Linkage.place
    dsimp only
    cases is : c.link.isGlobal k with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases c.link.definition k with
      | none => rfl
      | some y =>
        simp only [Option.map_some,Option.getD_some]
        cases y.2.location <;> rfl
    | true =>
      simp only [ite_true]
      have never := never
      cases e : c.link.source.globals[k]!.owner with
      | shared l j => exact absurd e (never l j is)
      | layout => rfl
      | _ =>
        dsimp only
        cases c.link.definition k with
        | none => rfl
        | some y =>
          simp only [Option.map_some,Option.getD_some]
          cases y.2.location <;> rfl

/-- Both read the same sections of an object, with their relocations and groups. This says nothing about its symbols, whose names can have versions. -/
structure SameParts (o : Object) (f : ObjectFile) : Prop where
  groups : o.groups = f.comdats.map fun g => (letters g.signature,g.members)
  sections : f.sections.size = o.sections.size ∧ ∀ (n : Nat) (s : Section), o.sections[n]? = some s → SameSection o.bytes n s f.sections[n]!
  relocs : ∀ (n : Nat) (s : Section), o.sections[n]? = some s → s.loaded = true →
    o.relocs[n]! = f.sections[n]!.relocs.toList.map fun r => ⟨s.source r.offset,r.code,r.symbol,r.addend⟩

omit [Tag] in
theorem SameObject.parts {o : Object} {f : ObjectFile} (same : SameObject o f) : SameParts o f := ⟨same.groups,same.sections,same.relocs⟩

omit [Tag] in
/-- A loaded section of a file has the contents that the short description reads, unless it is an old list of constructors, which gets turned around. -/
theorem contents_same {o : Object} {f : ObjectFile} (same : SameParts o f) {n : Nat} {s : Section} (at_ : o.sections[n]? = some s) (live : s.loaded = true)
    (real : s.kind ≠ 0) (forward : s.backwards = false) : Contents o n f.sections[n]! := by
  have own := same.sections.2 n s at_
  have here : o.sections[n]! = s := by rw [getElem!_def,at_]
  have source : ∀ i, s.source i = i := fun i => by unfold Section.source; rw [forward]; rfl
  refine ⟨by rw [here]; exact own.name.symm,by rw [here]; exact own.kind,by rw [here]; exact own.flags live,by rw [here]; exact own.size,by rw [here]; exact own.align,?_,?_,
    by rw [here]; exact own.entry,?_⟩
  · intro stored i
    rw [here] at stored
    have kind : s.kind ≠ 8 := by simpa [Section.zeros] using stored
    obtain ⟨data,fits⟩ := own.data live kind
    unfold Object.byteAt
    dsimp only
    rw [here,source,data,byte_eq]
    have fits := fits real
    unfold byte
    by_cases lt : i < s.size
    · rw [dite_eq_left (by rw [ByteArray.size_extract]; omega),ite_eq_left lt,dite_eq_left (by omega)]
      simp [ByteArray.getElem_eq_getElem_data,ByteArray.data_extract]
    · rw [dite_eq_right (by rw [ByteArray.size_extract]; omega),ite_eq_right lt]
  · rw [same.relocs n s at_ live]
    exact List.map_congr_left fun r _ => by rw [source]
  · intro stored
    rw [here] at stored
    have kind : s.kind ≠ 8 := by simpa [Section.zeros] using stored
    obtain ⟨data,fits⟩ := own.data live kind
    rw [data,own.size,ByteArray.size_extract]
    have := fits real
    omega

omit [Tag] in
theorem reversed_byte (d : SystemLink.Contribution) {i : Nat} (lt : i < d.size) :
    byte (SystemLink.reversed d 8).data i = (d.data.data[d.size-8-i/8*8+i%8]!).toNat := by
  have size : (SystemLink.reversed d 8).data.size = d.size := Array.size_ofFn
  unfold byte
  rw [dite_eq_left (by rw [size]; exact lt)]
  unfold SystemLink.reversed
  exact congrArg UInt8.toNat (Array.getElem_ofFn _)

omit [Tag] in
/-- An old list of constructors has the words of the input from the last to the first. -/
theorem contents_reversed {o : Object} {f : ObjectFile} (same : SameObject o f) {n : Nat} {s : Section} (at_ : o.sections[n]? = some s) (live : s.loaded = true)
    (real : s.kind ≠ 0) (stored : s.kind ≠ 8) (whole : s.size % 8 = 0) (turned : s.backwards = true) : Contents o n (SystemLink.reversed f.sections[n]! 8) := by
  have own := same.sections.2 n s at_
  have here : o.sections[n]! = s := by rw [getElem!_def,at_]
  have source : ∀ i, s.source i = s.size-8-i/8*8+i%8 := fun i => by unfold Section.source; rw [turned]; rfl
  obtain ⟨data,fits⟩ := own.data live stored
  have fits := fits real
  refine ⟨by rw [here]; exact own.name.symm,by rw [here]; exact own.kind,by rw [here]; exact own.flags live,by rw [here]; exact own.size,by rw [here]; exact own.align,?_,?_,
    by rw [here]; exact own.entry,?_⟩
  · intro _ i
    unfold Object.byteAt
    dsimp only
    rw [here,source,byte_eq]
    have size : (SystemLink.reversed f.sections[n]! 8).data.size = s.size := by
      show (Array.ofFn _).size = _
      rw [Array.size_ofFn,own.size]
    by_cases lt : i < s.size
    · have in_ : s.size-8-i/8*8+i%8 < s.size := by omega
      rw [ite_eq_left lt,reversed_byte _ (by rw [own.size]; exact lt),own.size,data,
        getElem!_pos _ _ (by rw [ByteArray.size_data,ByteArray.size_extract]; omega)]
      unfold byte
      rw [dite_eq_left (by omega)]
      simp [ByteArray.getElem_eq_getElem_data,ByteArray.data_extract]
    · rw [ite_eq_right lt]
      unfold byte
      rw [dite_eq_right (by omega)]
  · rw [same.relocs n s at_ live]
    show _ = (f.sections[n]!.relocs.map _).toList.map _
    rw [Array.toList_map,List.map_map]
    exact List.map_congr_left fun r _ => by simp [source,own.size]
  · intro _
    show (Array.ofFn _).size = f.sections[n]!.size
    rw [Array.size_ofFn]

end Short
