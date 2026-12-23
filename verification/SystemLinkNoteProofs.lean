import SystemLinkResolve
import CoreLinkLoop

/-! The names that the chosen files mention, each with what they say about it.
The index finds each name once, and every mark comes from some file. -/
namespace SystemLink
open Std

def Loaded.notes (c : Choosing) : Loaded → List Note
  | .script => []
  | .shared l => c.libraries[l]!.notes
  | .object f => (List.range' 1 (c.files[f]!.symbols.size-1)).flatMap fun i => c.files[f]!.symbols[i]!.notes c.machine c.files[f]! c.dropped[f]!

def Loaded.isObject : Loaded → Bool
  | .object _ => true
  | _ => false

namespace Resolved
variable {c : Choosing} {r : Resolved} {log : List Note}

def fresh (c : Choosing) (name : String) : Global := {name, owner := (c.owner name).1, weak := (c.owner name).2}

/-- The names are those in the notes, and each row is what they make of it. -/
structure Noted (c : Choosing) (r : Resolved) (log : List Note) : Prop where
  index : ∀ (n : String) (k : Nat), r.index[n]? = some k ↔ ∃ g, r.globals[k]? = some g ∧ g.name = n
  row : ∀ (k : Nat) (g : Global), r.globals[k]? = some g → g = (log.filter (·.name == g.name)).foldl (fun g n => n.apply g) (fresh c g.name)
  seen : ∀ n : String, (r.index[n]?).isSome = true ↔ ∃ t ∈ log, t.name = n
  same : r.files = c.files ∧ r.dropped = c.dropped ∧ r.libraries = c.libraries ∧ r.machine = c.machine ∧ r.flags = c.flags

/-- The number `k` stands for this name. -/
def Has (r : Resolved) (k : Nat) (n : String) : Prop := ∃ g, r.globals[k]? = some g ∧ g.name = n

@[simp] theorem apply_name (n : Note) (g : Global) : (n.apply g).name = g.name := rfl

theorem intern_noted (h : Noted c r log) (n : Note) :
    Noted c (r.note c n).1 (log++[n]) ∧ Has (r.note c n).1 (r.note c n).2 n.name ∧
      (∀ k m, Has r k m → Has (r.note c n).1 k m) ∧ (r.note c n).1.names = r.names := by
  unfold note intern
  cases hi : r.index[n.name]? with
  | some i =>
    obtain ⟨g,hg,eq⟩ := (h.index _ _).mp hi
    have lt := (Array.getElem?_eq_some_iff.mp hg).1
    have at_ : ∀ k, (r.globals.modify i n.apply)[k]? = if i = k then (r.globals[k]?).map n.apply else r.globals[k]? :=
      fun k => Array.getElem?_modify
    have names : ∀ k m, Has r k m ↔ ∃ g, (r.globals.modify i n.apply)[k]? = some g ∧ g.name = m := fun k m => by
      rw [at_]
      unfold Has
      split
      · cases r.globals[k]? <;> simp
      · rfl
    refine ⟨⟨fun m k => (h.index m k).trans (names k m),fun k g' hk => ?_,fun m => ?_,h.same⟩,(names i _).mp ⟨g,hg,eq⟩,
      fun k m a => (names k m).mp a,rfl⟩
    · rw [at_] at hk
      by_cases e : i = k
      · subst e
        simp only [ite_true,hg,Option.map_some,Option.some.injEq] at hk
        subst hk
        have := h.row i g hg
        rw [apply_name,List.filter_append,List.foldl_append,← this]
        simp [eq]
      · rw [ite_eq_right e] at hk
        have other : (n.name == g'.name) = false := by
          simp only [beq_eq_false_iff_ne]
          intro e'
          have := (h.index _ _).mpr ⟨g',hk,rfl⟩
          rw [← e',hi] at this
          exact e (Option.some.inj this)
        rw [List.filter_append]
        simpa [other] using h.row k g' hk
    · rw [h.seen]
      have : ∃ t ∈ log, t.name = n.name := (h.seen _).mp (by simp [hi])
      simp only [List.mem_append,List.mem_singleton]
      grind
  | none =>
    have old : ∀ m k, Has r k m → k < r.globals.size := fun m k ⟨g,hg,_⟩ => (Array.getElem?_eq_some_iff.mp hg).1
    have none_ : ∀ k, ¬Has r k n.name := fun k a => by
      have := (h.index _ _).mpr a
      rw [hi] at this; cases this
    have fold : (log.filter (·.name == n.name)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht e
      have := (h.seen n.name).mpr ⟨t,ht,by simpa using e⟩
      simp [hi] at this
    have names : ∀ k m, (∃ g, (r.globals.push (n.apply (fresh c n.name)))[k]? = some g ∧ g.name = m) ↔
        Has r k m ∨ (k = r.globals.size ∧ n.name = m) := fun k m => by
      rw [Array.getElem?_push]
      by_cases e : k = r.globals.size
      · subst e
        have : ¬Has r r.globals.size m := fun a => by have := old _ _ a; omega
        simp [this,fresh]
      · simp [e,Has]
    refine ⟨⟨fun m k => ?_,fun k g' hk => ?_,fun m => ?_,h.same⟩,(names _ _).mpr (.inr ⟨rfl,rfl⟩),
      fun k m a => (names k m).mpr (.inl a),rfl⟩
    · refine Iff.trans ?_ (names k m).symm
      rw [HashMap.getElem?_insert]
      by_cases e : n.name = m
      · subst e
        simp only [beq_self_eq_true,ite_true,Option.some.injEq]
        exact ⟨fun a => .inr ⟨a.symm,trivial⟩,fun a => a.elim (fun b => absurd b (none_ k)) fun b => b.1.symm⟩
      · simp only [beq_iff_eq,e,ite_false,and_false,or_false]
        exact h.index m k
    · simp only at hk
      rw [Array.getElem?_push] at hk
      split at hk
      · cases hk
        change n.apply (fresh c n.name) = ((log++[n]).filter (·.name == n.name)).foldl (fun g n => n.apply g) (fresh c n.name)
        rw [List.filter_append,fold]
        simp
      · have : (n.name == g'.name) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => none_ k ⟨g',hk,e.symm⟩
        rw [List.filter_append]
        simpa [this] using h.row k g' hk
    · simp only [HashMap.getElem?_insert]
      have := h.seen m
      by_cases e : n.name = m
      · subst e; simp
      · simp only [beq_iff_eq,e,ite_false,this,List.mem_append,List.mem_singleton]
        grind

/-- The names of the symbols of a file before `n`, by index. A local one has none. -/
def Numbered (r : Resolved) (file : ObjectFile) (n : Nat) (ks : Array (Option Nat)) : Prop :=
  ks.size = n ∧ ks[0]? = some none ∧ ∀ i, 1 ≤ i → i < n →
    let s := file.symbols[i]!
    if s.binding = 0 then ks[i]? = some none else
      ∃ k, ks[i]? = some (some k) ∧
        Has r k ((if s.location = .undefined then [referenceName s.name] else definedNames s.name).headD s.name)

private theorem more_notes (ns : List Note) (h : Noted c r log) :
    let t := (forIn (m := Id) ns r fun n r => pure (ForInStep.yield (r.note c n).1)).run
    Noted c t (log ++ ns) ∧ (∀ k m, Has r k m → Has t k m) ∧ t.names = r.names := by
  apply CoreLink.loop_run (P := fun done (t : Resolved) => Noted c t (log ++ done) ∧
    (∀ k m, Has r k m → Has t k m) ∧ t.names = r.names)
  · exact ⟨by simpa using h,fun _ _ a => a,rfl⟩
  · intro before n after t _ ⟨a,b,d⟩
    obtain ⟨a',_,b',d'⟩ := intern_noted a n
    exact ⟨_,rfl,by simpa using a',fun k m x => b' k m (b k m x),d'.trans d⟩

private theorem _root_.SystemLink.Note.strong_apply (n : Note) (g : Global) : (n.apply g).strong = (g.strong || n.strong) := rfl
private theorem _root_.SystemLink.Note.regular_apply (n : Note) (g : Global) : (n.apply g).regular = (g.regular || n.regular) := rfl
private theorem _root_.SystemLink.Note.wanted_apply (n : Note) (g : Global) : (n.apply g).wanted = (g.wanted || n.wanted) := rfl

private theorem fold_marks (ns : List Note) (g : Global) :
    let r := ns.foldl (fun g n => n.apply g) g
    r.name = g.name ∧ r.owner = g.owner ∧ r.weak = g.weak ∧
      (r.strong = true ↔ g.strong = true ∨ ∃ n ∈ ns, n.strong = true) ∧ (r.regular = true ↔ g.regular = true ∨ ∃ n ∈ ns, n.regular = true) ∧
      (r.wanted = true ↔ g.wanted = true ∨ ∃ n ∈ ns, n.wanted = true) ∧
      r.visibility = ns.foldl (fun v n => strict v n.visibility) g.visibility := by
  induction ns generalizing g with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨a,b,d,e,f,h,i⟩ := ih (n.apply g)
    simp only [Note.strong_apply,Note.regular_apply,Note.wanted_apply] at e f h
    refine ⟨a,b,d,?_,?_,?_,i⟩
    · rw [List.foldl_cons,e]; simp only [Bool.or_eq_true,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]
    · rw [List.foldl_cons,f]; simp only [Bool.or_eq_true,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]
    · rw [List.foldl_cons,h]; simp only [Bool.or_eq_true,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

/-- The chosen owner of each name, and the marks that files or roots gave it. -/
theorem Noted.marks (h : Noted c r log) {k : Nat} {g : Global} (at_ : r.globals[k]? = some g) :
    (g.owner,g.weak) = c.owner g.name ∧
      (g.strong = true ↔ ∃ n ∈ log, n.name = g.name ∧ n.strong = true) ∧
      (g.regular = true ↔ ∃ n ∈ log, n.name = g.name ∧ n.regular = true) ∧
      (g.wanted = true ↔ ∃ n ∈ log, n.name = g.name ∧ n.wanted = true) := by
  have eq := h.row k g at_
  obtain ⟨_,b,d,e,f,i,_⟩ := fold_marks (log.filter (·.name == g.name)) (fresh c g.name)
  rw [← eq] at b d e f i
  refine ⟨by rw [b,d]; rfl,?_,?_,?_⟩
  · rw [e]; simp [fresh,and_assoc]
  · rw [f]; simp [fresh,and_assoc]
  · rw [i]; simp [fresh,and_assoc]

/-- What the search has chosen mentions these names, after the roots. -/
def notes (c : Choosing) (roots : List String) : List Note :=
  (roots.map fun name => {name, strong := true}) ++ c.order.toList.flatMap (Loaded.notes c)

private theorem numbered_step {t : Resolved} {file : ObjectFile} {i : Nat} {ks : Array (Option Nat)} (h : Numbered r file i ks) (pos : 1 ≤ i)
    (keep : ∀ k m, Has r k m → Has t k m) (k : Option Nat)
    (new : if (file.symbols[i]!).binding = 0 then k = none else ∃ j, k = some j ∧
      Has t j ((if (file.symbols[i]!).location = .undefined then [referenceName (file.symbols[i]!).name]
        else definedNames (file.symbols[i]!).name).headD (file.symbols[i]!).name)) :
    Numbered t file (i+1) (ks.push k) := by
  obtain ⟨size,zero,all⟩ := h
  have before : ∀ j, j < i → (ks.push k)[j]? = ks[j]? := fun j lt => by rw [Array.getElem?_push,ite_eq_right (by omega)]
  refine ⟨by simp [size],by rw [before 0 (by omega)]; exact zero,fun j low high => ?_⟩
  by_cases last : j = i
  · subst last
    have at_ : (ks.push k)[j]? = some k := by rw [← size]; simp
    simp only [at_]
    split
    · rename_i z; rw [ite_eq_left z] at new; rw [new]
    · rename_i z; rw [ite_eq_right z] at new
      obtain ⟨j,rfl,has⟩ := new
      exact ⟨j,rfl,has⟩
  · have := all j low (by omega)
    simp only [before j (by omega)]
    split
    · rename_i z; rwa [ite_eq_left z] at this
    · rename_i z; rw [ite_eq_right z] at this
      obtain ⟨j,a,b⟩ := this
      exact ⟨j,a,keep _ _ b⟩

private theorem file_step (h : Noted c r log) (f : Nat) :
    let p := (forIn (m := Id) (List.range' 1 ((c.files[f]!).symbols.size-1)) (r,#[none]) fun i (p : Resolved × Array (Option Nat)) =>
      match (c.files[f]!).symbols[i]!.notes c.machine c.files[f]! c.dropped[f]! with
      | [] => pure (ForInStep.yield (p.1,p.2.push none))
      | n::ns => do
        let t ← forIn ns (p.1.note c n).1 fun n r => pure (ForInStep.yield (r.note c n).1)
        pure (ForInStep.yield (t,p.2.push (some (p.1.note c n).2)))).run
    Noted c p.1 (log ++ (Loaded.object f).notes c) ∧ (∀ k m, Has r k m → Has p.1 k m) ∧ p.1.names = r.names ∧
      Numbered p.1 c.files[f]! (max 1 (c.files[f]!).symbols.size) p.2 := by
  have done := CoreLink.loop_run (P := fun is (p : Resolved × Array (Option Nat)) =>
      Noted c p.1 (log ++ is.flatMap fun i => (c.files[f]!).symbols[i]!.notes c.machine c.files[f]! c.dropped[f]!) ∧
        (∀ k m, Has r k m → Has p.1 k m) ∧ p.1.names = r.names ∧ Numbered p.1 c.files[f]! (is.length+1) p.2)
    (xs := List.range' 1 ((c.files[f]!).symbols.size-1)) (b := (r,#[none]))
    (f := fun i (p : Resolved × Array (Option Nat)) =>
      match (c.files[f]!).symbols[i]!.notes c.machine c.files[f]! c.dropped[f]! with
      | [] => pure (ForInStep.yield (p.1,p.2.push none))
      | n::ns => do
        let t ← forIn ns (p.1.note c n).1 fun n r => pure (ForInStep.yield (r.note c n).1)
        pure (ForInStep.yield (t,p.2.push (some (p.1.note c n).2))))
    ⟨by simpa using h,fun _ _ a => a,rfl,rfl,rfl,fun i a b => by simp at b; omega⟩ (by
      intro before i after p split ⟨a,keep,names,num⟩
      have here : i = before.length+1 := by
        have lt : before.length < (c.files[f]!).symbols.size-1 := by
          have := congrArg List.length split
          simp only [List.length_range',List.length_append,List.length_cons] at this
          omega
        have at_ : (List.range' 1 ((c.files[f]!).symbols.size-1))[before.length]? = some i := by simp [split]
        rw [List.getElem?_range' lt] at at_
        simp only [Option.some.injEq] at at_
        omega
      by_cases z : ((c.files[f]!).symbols[i]!).binding = 0
      · have none_ : (c.files[f]!).symbols[i]!.notes c.machine c.files[f]! c.dropped[f]! = [] := by simp [InputSymbol.notes,z]
        refine ⟨(p.1,p.2.push none),by rw [none_]; rfl,by simpa [none_] using a,keep,names,?_⟩
        have := numbered_step (t := p.1) num (by omega) (fun _ _ a => a) none (by rw [← here,ite_eq_left z])
        simpa using this
      · obtain ⟨n,ns,some_,name⟩ : ∃ n ns, (c.files[f]!).symbols[i]!.notes c.machine c.files[f]! c.dropped[f]! = n::ns ∧
            n.name = (if ((c.files[f]!).symbols[i]!).location = .undefined then [referenceName ((c.files[f]!).symbols[i]!).name]
              else definedNames ((c.files[f]!).symbols[i]!).name).headD ((c.files[f]!).symbols[i]!).name := by
          simp only [InputSymbol.notes,beq_iff_eq,z,ite_false]
          exact ⟨_,_,rfl,rfl⟩
        obtain ⟨a1,b1,k1,m1⟩ := intern_noted a n
        obtain ⟨a2,k2,m2⟩ := more_notes ns a1
        refine ⟨((forIn (m := Id) ns (p.1.note c n).1 fun n r => pure (ForInStep.yield (r.note c n).1)).run,p.2.push (some (p.1.note c n).2)),
          by rw [some_]; rfl,by simpa [some_] using a2,fun k m x => k2 k m (k1 k m (keep k m x)),m2.trans (m1.trans names),?_⟩
        have := numbered_step num (by omega) (fun k m x => k2 k m (k1 k m x)) (some (p.1.note c n).2) (by
          rw [← here,ite_eq_right z]; exact ⟨_,rfl,name ▸ k2 _ _ b1⟩)
        simpa using this)
  refine ⟨done.1,done.2.1,done.2.2.1,?_⟩
  have := done.2.2.2
  rwa [List.length_range',show (c.files[f]!).symbols.size-1+1 = max 1 (c.files[f]!).symbols.size by omega] at this

private theorem Numbered.mono {t : Resolved} {file : ObjectFile} {n : Nat} {ks : Array (Option Nat)} (h : Numbered r file n ks)
    (keep : ∀ k m, Has r k m → Has t k m) : Numbered t file n ks := by
  refine ⟨h.1,h.2.1,fun i a b => ?_⟩
  have := h.2.2 i a b
  dsimp only at this ⊢
  split
  · rename_i z; rwa [ite_eq_left z] at this
  · rename_i z; rw [ite_eq_right z] at this
    obtain ⟨j,a,b⟩ := this
    exact ⟨j,a,keep _ _ b⟩

/-- Every name that a chosen file or a root mentions has one row, which the
index finds, and each symbol of an object leads to the row of its name. -/
theorem collect_noted (c : Choosing) (roots : List String) :
    Noted c (collect c roots) (notes c roots) ∧
      (collect c roots).names.size = (c.order.toList.filter Loaded.isObject).length ∧
      ∀ before f after, c.order.toList = before ++ Loaded.object f::after →
        ∃ ks, (collect c roots).names[(before.filter Loaded.isObject).length]? = some ks ∧
          Numbered (collect c roots) c.files[f]! (max 1 (c.files[f]!).symbols.size) ks := by
  have start : Noted c {machine := c.machine, flags := c.flags, files := c.files, dropped := c.dropped, libraries := c.libraries} [] :=
    ⟨fun _ _ => by simp,fun _ _ => by simp,fun _ => by simp,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨first,_,empty⟩ := more_notes (roots.map fun name => {name, strong := true}) start
  unfold collect notes
  simp only [← Array.forIn_toList,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one]
  apply CoreLink.loop_run (P := fun done (t : Resolved) =>
    Noted c t ((roots.map fun name => ({name, strong := true} : Note)) ++ done.flatMap (Loaded.notes c)) ∧
      t.names.size = (done.filter Loaded.isObject).length ∧
      ∀ before f after, done = before ++ Loaded.object f::after →
        ∃ ks, t.names[(before.filter Loaded.isObject).length]? = some ks ∧ Numbered t c.files[f]! (max 1 (c.files[f]!).symbols.size) ks)
  · exact ⟨by simpa using first,by rw [empty]; rfl,by simp⟩
  intro before x after t _ ⟨noted,size,all⟩
  have keep : ∀ (u : Resolved), u.names = t.names → (∀ k m, Has t k m → Has u k m) → x.isObject = false →
      u.names.size = ((before++[x]).filter Loaded.isObject).length ∧
      ∀ pre f post, before++[x] = pre ++ Loaded.object f::post →
        ∃ ks, u.names[(pre.filter Loaded.isObject).length]? = some ks ∧ Numbered u c.files[f]! (max 1 (c.files[f]!).symbols.size) ks := by
    intro u names mono other
    refine ⟨by rw [names,size,List.filter_append]; simp [other],fun pre f post eq => ?_⟩
    rcases CoreLink.snoc_split eq with ⟨_,_,e⟩ | ⟨rest,eq⟩
    · rw [← e] at other; cases other
    · obtain ⟨ks,a,b⟩ := all pre f rest eq
      exact ⟨ks,by rw [names]; exact a,b.mono mono⟩
  cases x with
  | script => exact ⟨t,rfl,by simpa [Loaded.notes] using noted,keep t rfl (fun _ _ a => a) rfl⟩
  | shared l =>
    obtain ⟨a,b,d⟩ := more_notes c.libraries[l]!.notes noted
    exact ⟨(forIn (m := Id) c.libraries[l]!.notes t fun n r => pure (ForInStep.yield (r.note c n).1)).run,rfl,
      by simpa [Loaded.notes] using a,keep _ d b rfl⟩
  | object f =>
    obtain ⟨a,b,d,num⟩ := file_step noted f
    generalize hp : (forIn (m := Id) (List.range' 1 ((c.files[f]!).symbols.size-1)) (t,#[none]) fun i (p : Resolved × Array (Option Nat)) =>
      match (c.files[f]!).symbols[i]!.notes c.machine c.files[f]! c.dropped[f]! with
      | [] => pure (ForInStep.yield (p.1,p.2.push none))
      | n::ns => do
        let t ← forIn ns (p.1.note c n).1 fun n r => pure (ForInStep.yield (r.note c n).1)
        pure (ForInStep.yield (t,p.2.push (some (p.1.note c n).2)))).run = p at a b d num
    refine ⟨{p.1 with names := p.1.names.push p.2},by rw [← hp]; rfl,?_,?_,fun pre g post eq => ?_⟩
    · have a : Noted c p.1 ((roots.map fun name => ({name, strong := true} : Note)) ++ (before++[Loaded.object f]).flatMap (Loaded.notes c)) := by
        simpa using a
      exact ⟨a.index,a.row,a.seen,a.same⟩
    · simp only [d,Array.size_push,size,List.filter_append,List.length_append]
      rfl
    · rcases CoreLink.snoc_split eq with ⟨_,rfl,e⟩ | ⟨rest,eq⟩
      · cases e
        exact ⟨p.2,by simp [d,← size],num⟩
      · obtain ⟨ks,at_,h⟩ := all pre g rest eq
        have lt := (Array.getElem?_eq_some_iff.mp at_).1
        exact ⟨ks,by simp only [d]; rw [Array.getElem?_push,ite_eq_right (by omega)]; exact at_,h.mono b⟩

end Resolved
end SystemLink
