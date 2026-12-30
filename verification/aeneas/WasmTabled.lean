import WasmResolved
import WasmLinkBald

/-! Bald adds a reference to `__indirect_function_table` to some files from LTO (`WasmLink.Plain.Unsymboled`). The Lean linker selects the same without it. -/
open WasmLink WasmLink.Meaning CoreLink
namespace WasmReplay.Tabled

abbrev N : String := "__indirect_function_table"

/-- The reference, to table import `k` of the module. -/
def reference (k : Nat) : Symbol := ⟨N,.table,.undefined,some k,0x90⟩

/-- `g` adds this reference to some files and changes nothing else. -/
def Adds (g : ObjectFile → ObjectFile) : Prop := ∀ o, g o = o ∨ ∃ k, g o = {o with symbols := o.symbols.push (reference k)}

/-- No file defines the table for others. -/
def Clear (o : ObjectFile) : Prop := ∀ s ∈ o.symbols, isGlobal s = true → s.definition ≠ .undefined → s.name ≠ N

variable {g : ObjectFile → ObjectFile}

theorem Adds.comdats (h : Adds g) (o : ObjectFile) : (g o).comdats = o.comdats := by rcases h o with e | ⟨k,e⟩ <;> rw [e]

theorem Adds.symbol (h : Adds g) {o : ObjectFile} {i : Nat} (lt : i < o.symbols.size) : (g o).symbols[i]? = o.symbols[i]? := by
  rcases h o with e | ⟨k,e⟩ <;> rw [e]
  exact Array.getElem?_push_lt lt ▸ (Array.getElem?_eq_getElem lt).symm

/-- The two linkers' states. -/
structure Same (g : ObjectFile → ObjectFile) (s s' : Loading) : Prop where
  files : s'.files = s.files.map g
  listed : s'.listed = s.listed
  groups : s'.groups = s.groups
  reading : s'.reading = s.reading
  multiple : s'.multiple = s.multiple
  names : ∀ z, z ≠ N → s'.names.getD z {} = s.names.getD z {}
  mine : (s.names.getD N {}).row = none ∧ (s.names.getD N {}).supplied = none ∧ (s.names.getD N {}).member = none
  other : (s'.names.getD N {}).row = none ∧ (s'.names.getD N {}).supplied = none ∧ (s'.names.getD N {}).member = none

theorem known {names : Std.HashMap String Known} {z w : String} {k : Known} : (names.insert w k).getD z {} = if w = z then k else names.getD z {} := by
  rw [Std.HashMap.getD_insert]; simp only [beq_iff_eq]

/-- What is learned about a name in both. -/
theorem Same.learn {s s' : Loading} (h : Same g s s') {z : String} {k : Known} (ne : z ≠ N) (w w' : Std.HashMap String Row) :
    Same g {s with names := s.names.insert z k, wanted := w} {s' with names := s'.names.insert z k, wanted := w'} where
  files := h.files
  listed := h.listed
  groups := h.groups
  reading := h.reading
  multiple := h.multiple
  names y n := by
    show (s'.names.insert z k).getD y {} = (s.names.insert z k).getD y {}
    rw [known,known,h.names y n]
  mine := by show ((s.names.insert z k).getD N {}).row = _ ∧ _; simp only [known,ne,ite_false]; exact h.mine
  other := by show ((s'.names.insert z k).getD N {}).row = _ ∧ _; simp only [known,ne,ite_false]; exact h.other

/-- One of them, or both, need the table. -/
theorem Same.table {s s' : Loading} (h : Same g s s') {names names' : Std.HashMap String Known} (w w' : Std.HashMap String Row)
    (one : names = s.names ∨ names = s.names.insert N {s.names.getD N {} with needed := true}) (two : names' = s'.names ∨ names' = s'.names.insert N {s'.names.getD N {} with needed := true}) :
    Same g {s with names := names, wanted := w} {s' with names := names', wanted := w'} := by
  have away : ∀ (t : Std.HashMap String Known) z, z ≠ N → (t.insert N {t.getD N {} with needed := true}).getD z {} = t.getD z {} := fun t z ne => by
    rw [known,ite_eq_right (Ne.symm ne)]
  have here : ∀ t : Std.HashMap String Known, (t.insert N {t.getD N {} with needed := true}).getD N {} = {t.getD N {} with needed := true} := fun t => by rw [known,ite_eq_left rfl]
  refine ⟨h.files,h.listed,h.groups,h.reading,h.multiple,fun z ne => ?_,?_,?_⟩
  · show names'.getD z {} = names.getD z {}
    rcases one with rfl | rfl <;> rcases two with rfl | rfl <;> simp only [away _ z ne,h.names z ne]
  · show (names.getD N {}).row = _ ∧ _
    rcases one with rfl | rfl
    · exact h.mine
    · rw [here]; exact h.mine
  · show (names'.getD N {}).row = _ ∧ _
    rcases two with rfl | rfl
    · exact h.other
    · rw [here]; exact h.other

theorem Same.need {s s' : Loading} (h : Same g s s') (z : String) (w w' : Std.HashMap String Row) :
    ∃ t', ({s' with wanted := w'} : Loading).need z = (t',(({s with wanted := w} : Loading).need z).2) ∧ Same g (({s with wanted := w} : Loading).need z).1 t' := by
  by_cases e : z = N
  · subst e
    refine ⟨_,Prod.ext rfl ?_,h.table w w' (.inr rfl) (.inr rfl)⟩
    simp only [Loading.need,Known.found,h.mine.1,h.mine.2.1,h.mine.2.2,h.other.1,h.other.2.1,h.other.2.2]
  · refine ⟨_,Prod.ext rfl ?_,?_⟩
    · simp only [Loading.need,h.names z e]
    · have := h.learn (k := {s.names.getD z {} with needed := true}) e w w'
      simpa only [Loading.need,h.names z e] using this

abbrev view (s : Loading) : Link := {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}}

theorem Same.symbols (adds : Adds g) {s s' : Loading} (h : Same g s s') {r : Row} {x : Symbol} (at_ : (view s).symbol? r = some x) : (view s').symbol? r = some x := by
  obtain ⟨o,ho,hx⟩ := Option.bind_eq_some_iff.mp at_
  refine Option.bind_eq_some_iff.mpr ⟨g o,?_,?_⟩
  · show s'.files[r.1]? = _
    rw [h.files,Array.getElem?_map]; rw [show s.files[r.1]? = some o from ho]; rfl
  · rw [adds.symbol (Array.getElem?_eq_some_iff.mp hx).1]; exact hx

theorem Same.defines (adds : Adds g) {s s' : Loading} (h : Same g s s') {r : Row} {x : Symbol} (at_ : (view s).symbol? r = some x) : (view s').defines r = (view s).defines r := by
  have keeps : (view s').keeps r.1 = (view s).keeps r.1 := by
    funext p
    unfold Link.keeps
    rw [show (view s').files = s.files.map g from h.files,Array.getElem?_map]
    show _ = match s.files[r.1]? with | some o => _ | none => _
    cases s.files[r.1]? with
    | none => rfl
    | some o => simp only [Option.map_some,adds.comdats,h.groups]
  unfold Link.defines
  rw [h.symbols adds at_,at_,keeps]

/-- A symbol of a file does the same in both. -/
theorem Same.step_symbol (adds : Adds g) {s s' : Loading} (h : Same g s s') {f : Nat} {outer : List Nat} {o : ObjectFile} (top : s.reading = f::outer) (file : s.files[f]? = some o) (clear : Clear o)
    {i : Nat} {t : Loading} {asked : List Nat} (run : s.symbol i = .ok (t,asked)) :
    ∃ t', s'.symbol i = .ok (t',asked) ∧ Same g t t' ∧ t.reading = s.reading ∧ t.files = s.files := by
  obtain ⟨files,listed,direct,groups,names,wanted,reading,multiple⟩ := s
  obtain ⟨files',listed',direct',groups',names',wanted',reading',multiple'⟩ := s'
  cases top
  obtain rfl : reading' = f::outer := h.reading
  obtain rfl : multiple = multiple' := h.multiple.symm
  let s : Loading := ⟨files,listed,direct,groups,names,wanted,f::outer,multiple⟩
  let s' : Loading := ⟨files',listed',direct',groups',names',wanted',f::outer,multiple⟩
  have h : Same g s s' := h
  show ∃ t', s'.symbol i = .ok (t',asked) ∧ Same g t t' ∧ t.reading = s.reading ∧ t.files = s.files
  have run : s.symbol i = .ok (t,asked) := run
  cases at_ : (view s).symbol? (f,i) with
  | none => unfold Loading.symbol at run; simp only [s] at run at_; simp only [at_] at run; cases run
  | some x =>
  have at' := h.symbols adds at_
  have defs := h.defines adds at_
  have mem : x ∈ o.symbols := by
    obtain ⟨o',ho,hx⟩ := Option.bind_eq_some_iff.mp at_
    rw [show s.files[f]? = some o' from ho] at file; cases file
    exact Array.mem_of_getElem? hx
  unfold Loading.symbol at run ⊢
  simp only [s] at run
  simp only [s']
  rw [show (view s).symbol? (f,i) = some x from at_] at run
  rw [show (view s').symbol? (f,i) = some x from at']
  simp only at run ⊢
  by_cases out : Symbol.isLocal x = true ∨ x.kind = .section_
  · rw [ite_eq_left out] at run ⊢
    cases run
    exact ⟨s',rfl,h,rfl,rfl⟩
  rw [ite_eq_right out] at run ⊢
  have seen : isGlobal x = true := by simpa only [isGlobal,Bool.not_eq_true',decide_eq_false_iff_not] using out
  rw [show (view s').defines (f,i) = (view s).defines (f,i) from defs]
  by_cases d : (view s).defines (f,i) = true
  · have ne : x.name ≠ N := clear x mem seen (by
      intro u
      unfold Link.defines at d
      rw [at_] at d
      simp [u] at d)
    rw [ite_eq_left (show (view s).defines (f,i) = true from d)] at run ⊢
    have same_ : names'.getD x.name {} = names.getD x.name {} := h.names x.name ne
    simp only [same_] at run ⊢
    -- The definition takes the name or doesn't, for the same reason.
    have done : ∀ {b : Bool}, (t,asked) = (if b then {s with names := s.names.insert x.name {names.getD x.name {} with row := some (f,i), supplied := none}} else s,([] : List Nat)) →
        ∃ t', (if b then {s' with names := s'.names.insert x.name {names.getD x.name {} with row := some (f,i), supplied := none}} else s',([] : List Nat)) = (t',asked) ∧ Same g t t' ∧
          t.reading = s.reading ∧ t.files = s.files := by
      intro b e
      cases b with
      | true => cases e; exact ⟨_,rfl,h.learn ne s.wanted s'.wanted,rfl,rfl⟩
      | false => cases e; exact ⟨_,rfl,h,rfl,rfl⟩
    cases row : (names.getD x.name {}).row with
    | none =>
      simp only [row] at run done ⊢
      cases sup : (names.getD x.name {}).supplied with
      | none =>
        simp only [sup] at run done ⊢
        obtain ⟨t',a,b⟩ := done (b := true) (Except.ok.inj run).symm
        exact ⟨t',congrArg Except.ok a,b⟩
      | some old =>
        simp only [sup,CoreLink.require] at run done ⊢
        split at run
        · rename_i same_
          rw [ite_eq_left same_]
          obtain ⟨t',a,b⟩ := done (b := !Symbol.weak x) (Except.ok.inj run).symm
          exact ⟨t',congrArg Except.ok a,b⟩
        · cases run
    | some r =>
      simp only [row] at run done ⊢
      cases old_ : (view s).symbol? r with
      | none => rw [show Link.symbol? _ r = none from old_] at run; cases run
      | some old =>
        rw [show Link.symbol? _ r = some old from old_] at run
        rw [show Link.symbol? _ r = some old from h.symbols adds old_]
        simp only at run ⊢
        by_cases k : old.kind = x.kind
        · simp only [k,ne_eq,not_true_eq_false,ite_false] at run ⊢
          by_cases w1 : Symbol.weak x = true
          · rw [ite_eq_left w1] at run ⊢
            obtain ⟨t',a,b⟩ := done (b := false) (Except.ok.inj run).symm
            exact ⟨t',congrArg Except.ok a,b⟩
          rw [ite_eq_right w1] at run ⊢
          by_cases w2 : Symbol.weak old = true
          · rw [ite_eq_left w2] at run ⊢
            obtain ⟨t',a,b⟩ := done (b := true) (Except.ok.inj run).symm
            exact ⟨t',congrArg Except.ok a,b⟩
          rw [ite_eq_right w2] at run ⊢
          by_cases m : multiple = true
          · rw [ite_eq_left m] at run ⊢
            obtain ⟨t',a,b⟩ := done (b := false) (Except.ok.inj run).symm
            exact ⟨t',congrArg Except.ok a,b⟩
          · rw [ite_eq_right m] at run
            cases run
        · simp only [k,ne_eq,not_false_eq_true,ite_true] at run
          cases run
  · rw [ite_eq_right (show ¬(view s).defines (f,i) = true from d)] at run ⊢
    by_cases w : Symbol.weak x = true
    · rw [ite_eq_left w] at run ⊢
      cases run
      exact ⟨s',rfl,h,rfl,rfl⟩
    · rw [ite_eq_right w] at run ⊢
      obtain ⟨t',a,b⟩ := h.need x.name (s.wanted.insertIfNew x.name (f,i)) (s'.wanted.insertIfNew x.name (f,i))
      have run := Except.ok.inj run
      have run : ({s with wanted := s.wanted.insertIfNew x.name (f,i)} : Loading).need x.name = (t,asked) := run
      rw [run] at a b
      exact ⟨t',congrArg Except.ok a,b,by rw [← show _ = t from congrArg Prod.fst run]; rfl,by rw [← show _ = t from congrArg Prod.fst run]; rfl⟩

/-! ## The whole walk -/

/-- The work that is left, without the references and with them. `rs` has the files that are being read, each with its next symbol. -/
inductive Pending (g : ObjectFile → ObjectFile) : List ObjectFile → List Task → List Task → Prop
  | nil : Pending g [] [] []
  | need {z : String} {rs w w'} (more : Pending g rs w w') : Pending g rs (.need z::w) (.need z::w')
  | offer {z : String} {m : Nat} {rs w w'} (ne : z ≠ N) (more : Pending g rs w w') : Pending g rs (.offer z m::w) (.offer z m::w')
  | file {o : ObjectFile} {d : Bool} {rs w w'} (clear : Clear o) (more : Pending g rs w w') : Pending g rs (Meaning.read o d ++ w) (Meaning.read (g o) d ++ w')
  | within {o : ObjectFile} {i : Nat} {rs w w'} (clear : Clear o) (le : i ≤ o.symbols.size) (more : Pending g rs w w') : Pending g (o::rs) (reads o i ++ w) (reads (g o) i ++ w')

/-- These can be put before other work. -/
def Fine (g : ObjectFile → ObjectFile) (a a' : List Task) : Prop := ∀ rs w w', Pending g rs w w' → Pending g rs (a++w) (a'++w')

theorem Fine.append {a a' b b' : List Task} (h : Fine g a a') (k : Fine g b b') : Fine g (a++b) (a'++b') := fun rs w w' p => by
  rw [List.append_assoc,List.append_assoc]; exact h _ _ _ (k _ _ _ p)

theorem Fine.nil : Fine g [] [] := fun _ _ _ p => p

theorem Fine.read {o : ObjectFile} (clear : Clear o) (d : Bool) : Fine g (Meaning.read o d) (Meaning.read (g o) d) := fun _ _ _ p => .file clear p

/-- The same members are left, and each is read as its file. -/
def Pools (g : ObjectFile → ObjectFile) (p p' : Pool Task) : Prop :=
  ∀ i, (p.work? i = none ∧ p'.work? i = none) ∨ ∃ o, Clear o ∧ p.work? i = some (Meaning.read o false) ∧ p'.work? i = some (Meaning.read (g o) false)

theorem Pools.take : ∀ {asked : List Nat} {p p' : Pool Task}, Pools g p p' → Pools g (p.take asked).1 (p'.take asked).1 ∧ Fine g (p.take asked).2 (p'.take asked).2 := by
  intro asked
  induction asked with
  | nil => exact fun h => ⟨h,.nil⟩
  | cons i asked ih =>
    intro p p' h
    unfold Pool.take
    rcases h i with ⟨a,b⟩ | ⟨o,clear,a,b⟩
    · rw [a,b]; exact ih h
    · rw [a,b]
      have := ih (p := p.setIfInBounds i none) (p' := p'.setIfInBounds i none) fun j => by
        rw [Pool.work?_taken,Pool.work?_taken]
        split
        · exact .inl ⟨rfl,rfl⟩
        · exact h j
      exact ⟨this.1,(Fine.read clear false).append this.2⟩

/-- `rs` are the files that `s` reads. -/
def Reading (s : Loading) (rs : List ObjectFile) : Prop := List.Forall₂ (fun j o => s.files[j]? = some o) s.reading rs

theorem Adds.size (adds : Adds g) (o : ObjectFile) : o.symbols.size ≤ (g o).symbols.size := by
  rcases adds o with e | ⟨k,e⟩ <;> rw [e]
  simp

/-- The reference that was added does nothing. -/
theorem Same.step_reference {s s' : Loading} (h : Same g s s') {f : Nat} {outer : List Nat} {o : ObjectFile} {k : Nat} (top : s.reading = f::outer) (file : s.files[f]? = some o)
    (added : g o = {o with symbols := o.symbols.push (reference k)}) : ∃ t', s'.symbol o.symbols.size = .ok (t',[]) ∧ Same g s t' := by
  have top' := h.reading.trans top
  have at_ : (view s').symbol? (f,o.symbols.size) = some (reference k) := by
    refine Option.bind_eq_some_iff.mpr ⟨g o,?_,?_⟩
    · show s'.files[f]? = _
      rw [h.files,Array.getElem?_map,file]; rfl
    · rw [added]; simp
  have none_ : (view s').defines (f,o.symbols.size) = false := by unfold Link.defines; rw [at_]; rfl
  obtain ⟨files,listed,direct,groups,names,wanted,reading,multiple⟩ := s'
  cases top'
  unfold Loading.symbol
  simp only
  rw [show Link.symbol? _ (f,o.symbols.size) = some (reference k) from at_]
  simp only
  rw [ite_eq_right (show ¬(Symbol.isLocal (reference k) = true ∨ (reference k).kind = .section_) by simp [reference,Symbol.isLocal])]
  rw [show Link.defines _ (f,o.symbols.size) = false from none_]
  rw [ite_eq_right (by simp),ite_eq_right (show ¬Symbol.weak (reference k) = true by simp [reference,Symbol.weak])]
  refine ⟨_,congrArg Except.ok (Prod.ext rfl ?_),h.table s.wanted _ (.inl rfl) (.inr rfl)⟩
  simp only [Loading.need,reference]
  rw [show (names.getD N {}).member = none from h.other.2.2]
  exact ite_self _

theorem Same.offer {s s' : Loading} (h : Same g s s') {z : String} (ne : z ≠ N) (m : Nat) :
    ∃ t', s'.offer z m = (t',(s.offer z m).2) ∧ Same g (s.offer z m).1 t' ∧ (s.offer z m).1.reading = s.reading ∧ (s.offer z m).1.files = s.files := by
  unfold Loading.offer
  simp only [h.names z ne]
  split
  · exact ⟨_,rfl,h,rfl,rfl⟩
  · exact ⟨_,rfl,h.learn ne s.wanted s'.wanted,rfl,rfl⟩

/-- A file is read next. -/
theorem Same.start (adds : Adds g) {s s' : Loading} (h : Same g s s') (o : ObjectFile) (d : Bool) : Same g (s.start o d) (s'.start (g o) d) where
  files := by simp only [Loading.start,h.files,Array.map_push]
  listed := h.listed
  groups := by simp only [Loading.start,h.files,h.groups,adds.comdats,Array.size_map]
  reading := by simp only [Loading.start,h.files,h.reading,Array.size_map]
  multiple := h.multiple
  names := h.names
  mine := h.mine
  other := h.other

theorem Reading.start {s : Loading} {rs : List ObjectFile} (h : Reading s rs) (o : ObjectFile) (d : Bool) : Reading (s.start o d) (o::rs) := by
  refine .cons (by simp [Loading.start]) (List.Forall₂.imp (fun j x e => ?_) h)
  show (s.files.push o)[j]? = some x
  rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp e).1]
  exact (Array.getElem?_eq_getElem _).symm.trans e

theorem more {s t : Loading} {pool : Pool Task} {e : Task} {asked : List Nat} {work : List Task} {r} (one : Loading.step s e = .ok (t,asked))
    (rest : Runs t (pool.take asked).1 ((pool.take asked).2 ++ work) r) : Runs s pool (e::work) r := by
  unfold Runs Walk.run at rest ⊢
  rw [Walk.go,show Loading.walk.step s e = .ok (t,asked) from one]
  exact rest

theorem walked (adds : Adds g) {s : Loading} {pool : Pool Task} {work back : List Task} {r : Loading × Pool Task} (run : Loading.walk.go s pool work back = .ok r) (none_ : back = []) :
    ∀ {rs work' s' pool'}, Pending g rs work work' → Same g s s' → Pools g pool pool' → Reading s rs → ∃ r', Runs s' pool' work' r' ∧ Same g r.1 r'.1 := by
  fun_induction Walk.go Loading.walk s pool work back with
  | case1 s pool =>
    intro rs work' s' pool' pending same_ pools reading
    generalize e : ([] : List Task) = w at pending
    cases run
    cases pending with
    | nil => exact ⟨(s',pool'),by unfold Runs Walk.run; rw [Walk.go.eq_def],same_⟩
    | need => cases e
    | offer => cases e
    | file => simp [Meaning.read] at e
    | within => simp [reads] at e
  | case2 => cases none_
  | case3 => cases run
  | case5 s pool back e front t asked step q deep ih => exact absurd rfl deep
  | case4 s pool back e front t asked step q deep ih =>
    intro rs work' s' pool' pending same_ pools reading
    have ih := fun {rs work' s' pool'} => ih run none_ (rs := rs) (work' := work') (s' := s') (pool' := pool')
    obtain ⟨pools',fine⟩ := pools.take (asked := asked)
    -- One step in the other state, and the rest.
    have go : ∀ {u t' e' rest rest' rs'}, Loading.step u e' = .ok (t',asked) → front = rest → Pending g rs' rest rest' → Same g t t' → Reading t rs' → ∃ r', Runs u pool' (e'::rest') r' ∧ Same g r.1 r'.1 := by
      intro u t' e' rest rest' rs' one e_ pend same_ reading
      subst e_
      obtain ⟨r',a,b⟩ := ih (fine _ _ _ pend) same_ pools' reading
      exact ⟨r',more one a,b⟩
    have step : Loading.step s e = .ok (t,asked) := step
    generalize e_ : e::front = w at pending
    cases pending with
    | nil => cases e_
    | @need z rs w w' more =>
      cases e_
      have := Except.ok.inj step
      obtain ⟨t',a,b⟩ := same_.need z s.wanted s'.wanted
      have one : s.need z = (t,asked) := this
      rw [show ({s with wanted := s.wanted} : Loading).need z = (t,asked) from one] at a b
      refine go (t' := t') (congrArg Except.ok a) rfl more b ?_
      rw [← show _ = t from congrArg Prod.fst one]; exact reading
    | @offer z m rs w w' ne more =>
      cases e_
      have one : s.offer z m = (t,asked) := Except.ok.inj step
      obtain ⟨t',a,b,c,d⟩ := same_.offer ne m
      rw [one] at a b c d
      exact go (t' := t') (congrArg Except.ok a) rfl more b (by unfold Reading; rw [c,d]; exact reading)
    | @file o d rs w w' clear more =>
      rw [read_eq] at e_ ⊢
      cases e_
      cases step
      exact go rfl rfl (.within clear (Nat.zero_le _) more) (same_.start adds o d) (reading.start o d)
    | @within o i rs w w' clear le more =>
      obtain ⟨f,outer,top⟩ : ∃ f outer, s.reading = f::outer := by
        unfold Reading at reading; cases h : s.reading with
        | nil => rw [h] at reading; cases reading
        | cons f outer => exact ⟨f,outer,rfl⟩
      have file : s.files[f]? = some o := by unfold Reading at reading; rw [top] at reading; cases reading with | cons a _ => exact a
      have rest_ : List.Forall₂ (fun j o => s.files[j]? = some o) outer rs := by unfold Reading at reading; rw [top] at reading; cases reading with | cons _ b => exact b
      by_cases lt : i < o.symbols.size
      · rw [reads_symbol lt] at e_
        rw [reads_symbol (Nat.lt_of_lt_of_le lt (adds.size o))]
        cases e_
        obtain ⟨t',a,b,c,d⟩ := same_.step_symbol adds top file clear step
        exact go a rfl (.within clear lt more) b (by unfold Reading; rw [c,d]; exact reading)
      · have here : i = o.symbols.size := by omega
        subst here
        rw [reads_end (Nat.le_refl _)] at e_
        cases e_
        have ends : ∀ {u : Loading}, Same g s u → ∃ r', Runs u pool' (.finish::w') r' ∧ Same g r.1 r'.1 := by
          intro u same_
          have top' := same_.reading.trans top
          simp only [Loading.step,top] at step
          cases step
          refine go (t' := {u with listed := u.listed.push f, reading := outer}) (by simp only [Loading.step,top']) rfl more ?_ rest_
          exact ⟨same_.files,by show u.listed.push f = _; rw [same_.listed],same_.groups,rfl,same_.multiple,same_.names,same_.mine,same_.other⟩
        rcases adds o with e | ⟨k,e⟩
        · rw [e,reads_end (Nat.le_refl _)]
          exact ends same_
        · obtain ⟨u,a,b⟩ := same_.step_reference top file e
          obtain ⟨r',c,d⟩ := ends b
          have size : (g o).symbols.size = o.symbols.size+1 := by rw [e]; simp
          refine ⟨r',?_,d⟩
          rw [reads_symbol (by omega),reads_end (by omega)]
          exact Tabled.more (asked := []) a c

/-! ## The whole link -/

/-- The command with those files. -/
def given (g : ObjectFile → ObjectFile) : Input → Input
  | .object o => .object (g o)
  | .archive path files whole => .archive path (files.map g) whole
  | x => x

/-- No file of the command defines the table. -/
def Free (inputs : List Input) : Prop := ∀ x ∈ inputs, match x with
  | .object o => Clear o
  | .archive _ files _ => ∀ o ∈ files, Clear o
  | _ => True

/-- What an archive member offers. -/
abbrev offers (n : Nat) (k : Nat) (o : ObjectFile) : List Task :=
  (o.symbols.toList.filter fun sym => !Symbol.isLocal sym && sym.definition != .undefined && sym.kind != .section_).map fun sym => .offer sym.name (n + k)

theorem Adds.offers (adds : Adds g) (n k : Nat) (o : ObjectFile) : Tabled.offers n k (g o) = Tabled.offers n k o := by
  rcases adds o with e | ⟨j,e⟩ <;> rw [e]
  simp [Tabled.offers,List.filter_append,reference]

theorem Fine.offers {o : ObjectFile} (clear : Clear o) (n k : Nat) : Fine g (Tabled.offers n k o) (Tabled.offers n k o) := by
  have all : ∀ l : List Symbol, (∀ s ∈ l, s.name ≠ N) → Fine g (l.map fun sym => .offer sym.name (n+k)) (l.map fun sym => .offer sym.name (n+k)) := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons s l ih => exact fun h rs w w' p => .offer (h s (List.mem_cons_self ..)) (ih (fun x m => h x (List.mem_cons_of_mem _ m)) rs w w' p)
  refine all _ fun s m => ?_
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at b
  exact clear s (Array.mem_toList_iff.mp a) (by simp [isGlobal,b.1.1,b.2]) b.1.2

theorem Fine.flat {α : Type} {f f' : α → List Task} {l : List α} (h : ∀ x ∈ l, Fine g (f x) (f' x)) : Fine g (l.flatMap f) (l.flatMap f') := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact (h x (List.mem_cons_self ..)).append (ih fun y m => h y (List.mem_cons_of_mem _ m))

theorem Fine.indexed (adds : Adds g) (n : Nat) : ∀ (l : List ObjectFile) (i : Nat), (∀ o ∈ l, Clear o) →
    Fine g (l.mapIdx fun k o => Tabled.offers n (i+k) o).flatten ((l.map g).mapIdx fun k o => Tabled.offers n (i+k) o).flatten := by
  intro l
  induction l with
  | nil => exact fun _ _ => .nil
  | cons o l ih =>
    intro i clear
    simp only [List.map_cons,List.mapIdx_cons,List.flatten_cons,adds.offers]
    refine (Fine.offers (clear o (List.mem_cons_self ..)) _ _).append ?_
    have := ih (i+1) fun x m => clear x (List.mem_cons_of_mem _ m)
    simpa only [Nat.add_assoc,Nat.add_comm 1] using this

theorem shelved (adds : Adds g) : ∀ {inputs : List Input} {start start' r : Pool Task × List (List Task)}, Unshared inputs → Free inputs → shelveAll start inputs = .ok r →
    Pools g start.1 start'.1 → start'.1.size = start.1.size → Fine g start.2.reverse.flatten start'.2.reverse.flatten →
    ∃ r', shelveAll start' (inputs.map (given g)) = .ok r' ∧ Pools g r.1 r'.1 ∧ Fine g r.2.reverse.flatten r'.2.reverse.flatten := by
  intro inputs
  induction inputs with
  | nil => intro start start' r _ _ run a _ c; cases run; exact ⟨start',rfl,a,c⟩
  | cons x inputs ih =>
    intro start start' r plain free run a b c
    obtain ⟨pool,work⟩ := start
    obtain ⟨pool',work'⟩ := start'
    unfold shelveAll at run ⊢
    rw [List.foldlM_cons] at run
    rw [List.map_cons,List.foldlM_cons]
    have ih := fun {start start'} => ih (start := start) (start' := start') (r := r) (fun x m => plain x (List.mem_cons_of_mem _ m)) (fun x m => free x (List.mem_cons_of_mem _ m))
    have clear := free x (List.mem_cons_self ..)
    have onto : ∀ {n n'}, Fine g n n' → Fine g (n::work).reverse.flatten (n'::work').reverse.flatten := fun h => by
      simp only [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact c.append h
    cases x with
    | object o => exact ih run a b (onto (.read clear true))
    | shared p m l => exact absurd rfl (plain _ (List.mem_cons_self ..) p m l)
    | archive path members whole =>
      cases whole with
      | true =>
        refine ih run a b (onto ?_)
        rw [Array.toList_map,List.flatMap_map]
        exact Fine.flat fun o m => Fine.read (clear o (Array.mem_toList_iff.mp m)) true
      | false =>
        refine ih run ?_ ?_ (onto ?_)
        · intro i
          have := a i
          unfold Pool.work? at this ⊢
          simp only [Array.getElem?_append]
          rw [show pool'.size = pool.size from b]
          split
          · exact this
          · rw [Array.getElem?_map,Array.getElem?_map,Array.getElem?_map]
            cases k : members[i - pool.size]? with
            | none => exact .inl ⟨rfl,rfl⟩
            | some o => exact .inr ⟨o,clear o (Array.mem_of_getElem? k),rfl,rfl⟩
        · simp only [Array.size_append,Array.size_map]; rw [show pool'.size = pool.size from b]
        · have := Fine.indexed adds pool.size members.toList 0 fun o m => clear o (Array.mem_toList_iff.mp m)
          simp only [Nat.zero_add] at this
          rw [Array.toList_map,show pool'.size = pool.size from b]
          exact this

theorem symbol_so (adds : Adds g) {l : Link} {r : Row} {x : Symbol} (h : l.symbol? r = some x) : Link.symbol? {l with files := l.files.map g} r = some x := by
  obtain ⟨o,ho,hx⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨g o,?_,by rw [adds.symbol (Array.getElem?_eq_some_iff.mp hx).1]; exact hx⟩
  show (l.files.map g)[r.1]? = _
  rw [Array.getElem?_map,ho]; rfl

theorem keeps_so (adds : Adds g) (l : Link) (f : Nat) : Link.keeps {l with files := l.files.map g} f = l.keeps f := by
  funext p
  unfold Link.keeps
  simp only [Array.getElem?_map]
  cases l.files[f]? with
  | none => rfl
  | some o => simp only [Option.map_some,adds.comdats]

theorem defines_so (adds : Adds g) (l : Link) (r : Row) : Link.defines {l with files := l.files.map g} r = l.defines r := by
  unfold Link.defines
  rw [keeps_so adds]
  cases h : l.symbol? r with
  | some x => rw [symbol_so adds h]
  | none =>
    cases k : Link.symbol? {l with files := l.files.map g} r with
    | none => rfl
    | some x =>
      obtain ⟨o',ho,hx⟩ := Option.bind_eq_some_iff.mp k
      simp only [Array.getElem?_map] at ho
      obtain ⟨o,here,rfl⟩ := Option.map_eq_some_iff.mp ho
      have none_ : o.symbols[r.2]? = none := by unfold Link.symbol? at h; rw [here] at h; exact h
      rcases adds o with e | ⟨j,e⟩
      · rw [e,none_] at hx; cases hx
      · rw [e] at hx
        have : x = reference j := by
          simp only [Array.getElem?_push] at hx
          split at hx
          · exact (Option.some.inj hx).symm
          · rw [none_] at hx; cases hx
        rw [this]; rfl

theorem offers_so (adds : Adds g) (l : Link) (z : String) (r : Row) : Link.offers {l with files := l.files.map g} z r = l.offers z r := by
  unfold Link.offers
  rw [defines_so adds]
  cases h : l.symbol? r with
  | some x => rw [symbol_so adds h]
  | none => rw [show l.defines r = false by unfold Link.defines; rw [h]]; rfl

/-- **The Lean linker selects the same files and definitions with these references as without them.** -/
theorem links_so (adds : Adds g) {inputs : List Input} {needs : List String} {l : Link} (links : CommandLine.Links inputs needs l) (plain : Unshared inputs) (free : Free inputs) :
    CommandLine.Links (inputs.map (given g)) needs {l with files := l.files.map g} := by
  obtain ⟨multiple,pool,rest,work,s,all,walk,files_,groups_,chosen_,right⟩ := links
  obtain ⟨⟨pool',work'⟩,all',pools,fine⟩ := shelved adds (start' := (#[],[])) plain free all (fun i => by simp [Pool.work?]) rfl .nil
  have names_ : ∀ l : List String, Pending g [] (l.map .need) (l.map .need) := fun l => by
    induction l with
    | nil => exact .nil
    | cons z l ih => exact .need ih
  have start : Same g {multiple := multiple} {multiple := multiple} := ⟨by simp,rfl,rfl,rfl,rfl,fun _ _ => rfl,by simp,by simp⟩
  obtain ⟨⟨s',rest'⟩,walk',same_⟩ := walked adds walk rfl (fine _ _ _ (names_ needs)) start pools .nil
  have rows : ∀ z, (s'.names.getD z {}).row = (s.names.getD z {}).row := fun z => by
    by_cases e : z = N
    · subst e; rw [same_.other.1,same_.mine.1]
    · rw [same_.names z e]
  refine ⟨multiple,pool',rest',work',s',all',walk',?_,?_,fun z => ?_,?_⟩
  · show l.files.map g = _; rw [files_]; exact same_.files.symm
  · exact groups_.trans same_.groups.symm
  · rw [rows]; exact chosen_ z
  · -- The chosen definitions are as good as before.
    constructor
    · intro z r e; rw [offers_so adds]; exact right.offered z r e
    · intro z r x e hx
      rw [offers_so adds] at e
      have hx : l.symbol? r = some x := by
        obtain ⟨y,hy⟩ : ∃ y, l.symbol? r = some y := by
          cases h : l.symbol? r with
          | some y => exact ⟨y,rfl⟩
          | none => unfold Link.offers Link.defines at e; rw [h] at e; cases e
        rw [symbol_so adds hy] at hx; cases hx; exact hy
      rcases right.best z r x e hx with ⟨c,d,a,b,k⟩ | other
      · exact .inl ⟨c,d,a,symbol_so adds b,k⟩
      · exact .inr other

theorem makes_so (adds : Adds g) (l : Link) (k : SymbolKind) (z : String) : Link.makes {l with files := l.files.map g} k z = l.makes k z := by
  have sections : ∀ y, Link.section_ {l with files := l.files.map g} y = l.section_ y := fun y => by
    unfold Link.section_
    refine congrArg (l.listed.flatMap ·) (funext fun f => ?_)
    simp only [Array.getElem?_map,keeps_so adds]
    cases l.files[f]? with
    | none => rfl
    | some o => rcases adds o with e | ⟨j,e⟩ <;> simp only [Option.map_some,e]
  unfold Link.makes
  simp only [sections]

/-- **So what Bald selects with these references stands for the link without them.** -/
theorem fits_so (adds : Adds g) {l : Link} {x : Selected} (fits : x.Fits {l with files := l.files.map g}) (agreed : l.beyond = none) : x.Fits l where
  apart f k lf lk e := fits.apart f k (by simpa using lf) (by simpa using lk) e
  defined f i o s ho hs kind def_ := by
    have := fits.defined f i (g o) s (by simp [ho]) (by rw [adds.symbol (Array.getElem?_eq_some_iff.mp hs).1]; exact hs) kind (by rw [defines_so adds]; exact def_)
    rw [this]
    rcases adds o with e | ⟨j,e⟩ <;> rw [e]
    rfl
  undefined f i s h u := fits.undefined f i s (symbol_so adds h) u
  own f i s h k loc := fits.own f i s (symbol_so adds h) k loc
  chosen f i s c h k loc ch := fits.chosen f i s c (symbol_so adds h) k loc ch
  rest f i s h k loc ch := by
    have := fits.rest f i s (symbol_so adds h) k loc ch
    rwa [makes_so adds] at this
  agreed := agreed
  made f i lt := fits.made f i (by simpa using lt)

#print axioms links_so
#print axioms fits_so
end WasmReplay.Tabled
