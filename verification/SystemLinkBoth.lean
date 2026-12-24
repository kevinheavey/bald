import SystemLinkScope
import SystemLinkCopy
import SystemLinkDirectory
import SystemLinkUnwindCheck

/-! Two files of one command, each loaded with the same libraries. These can have copied variables and
indirect functions, and libc can stay outside of the model. Both programs find the same definitions,
copy the same variables and run the same functions at startup and exit. -/
namespace SystemLink
open Std Relr.Dynamic

/-! ## Search -/

namespace Scope
open Relr.Dynamic.Runtime (choose)

/-- None of these rows defines the name. A program can have a row that only refers to it. -/
def Silent (rows : List Relr.Dynamic.Symbol) (n : NameBytes) : Prop := ∀ u ∈ rows, u.name = n → u.defined = false

instance (rows n) : Decidable (Silent rows n) := by unfold Silent; infer_instance

variable {rows ss : List Relr.Dynamic.Symbol} {ref : Relr.Dynamic.Symbol}

private theorem immediate_silent (h : Silent rows ref.name) (o : NameBytes) : ∀ u ∈ rows, immediate o ref u = false := by
  intro u hu
  by_cases n : u.name = ref.name
  · simp [immediate,h u hu n]
  · simp [immediate,n]

private theorem deferred_silent (h : Silent rows ref.name) (o : NameBytes) : ∀ u ∈ rows, deferred o ref u = false := by
  intro u hu
  by_cases n : u.name = ref.name
  · simp [deferred,h u hu n]
  · simp [deferred,n]

private theorem pick_silent (h : Silent rows ref.name) (o : NameBytes) : pick (rows ++ ss) ref o = pick ss ref o := by
  unfold pick
  rw [List.find?_append,List.find?_eq_none.mpr (by simpa using immediate_silent h o),List.filter_append,
    List.filter_eq_nil_iff.mpr (by simpa using deferred_silent h o)]
  simp

private theorem pick_owner {o : NameBytes} {s : Relr.Dynamic.Symbol} (h : pick ss ref o = some s) :
    s ∈ ss ∧ s.owner = o ∧ s.name = ref.name ∧ s.defined = true := by
  unfold pick at h
  split at h
  · rename_i t hit
    cases h
    have := List.find?_some hit
    simp only [immediate,Bool.and_eq_true,beq_iff_eq] at this
    exact ⟨List.mem_of_find?_eq_some hit,this.1.1.1,this.1.1.2,this.1.2⟩
  · split at h
    · rename_i t hit
      cases h
      have mem := List.mem_filter.mp (hit ▸ List.mem_singleton_self s)
      have d := mem.2
      simp only [deferred,Bool.and_eq_true,beq_iff_eq] at d
      exact ⟨mem.1,d.1.1.1.1.1,d.1.1.1.1.2,d.1.1.1.2⟩
    · contradiction

/-- A definition that a search finds has the name. -/
theorem search_named {s : Relr.Dynamic.Symbol} (h : search false ss ref = some s) : s ∈ ss ∧ s.name = ref.name ∧ s.defined = true := by
  simp only [search,Bool.false_eq_true,ite_false] at h
  obtain ⟨o,_,hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  obtain ⟨a,_,b,c⟩ := pick_owner (Option.filter_eq_some_iff.mp hit).1
  exact ⟨a,b,c⟩

/-- Leaving out a module that does not define the name changes nothing. -/
theorem search_silent (h : Silent rows ref.name) (apart : ∀ u ∈ rows, ∀ w ∈ ss, w.owner ≠ u.owner) (plain : ref.symbolic = false) :
    search false (rows ++ ss) ref = search false ss ref := by
  have provider_ : provider (rows ++ ss) ref = provider ss ref := by
    funext o; unfold provider; rw [pick_silent h]
  unfold search candidates owners
  rw [provider_]
  simp only [plain,Bool.false_eq_true,ite_false,List.filter_append,List.map_append,List.eraseDups_append]
  rw [List.filterMap_append]
  have none_ : ((rows.filter fun s => s.name == ref.name).map Relr.Dynamic.Symbol.owner).eraseDups.filterMap (provider ss ref) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ho)
    cases p : provider ss ref u.owner with
    | none => rfl
    | some s =>
      obtain ⟨hs,own,_⟩ := pick_owner (Option.filter_eq_some_iff.mp p).1
      exact absurd own (apart u (List.mem_filter.mp hu).1 s hs)
  have same : ((ss.filter fun s => s.name == ref.name).map Relr.Dynamic.Symbol.owner).removeAll
      ((rows.filter fun s => s.name == ref.name).map Relr.Dynamic.Symbol.owner) =
      (ss.filter fun s => s.name == ref.name).map Relr.Dynamic.Symbol.owner := by
    unfold List.removeAll
    rw [List.filter_eq_self]
    intro o ho
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ho
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro mem
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
    exact apart u (List.mem_filter.mp hu).1 w (List.mem_filter.mp hw).1 eq.symm
  rw [none_,same,List.nil_append]

theorem choose_silent {es fs : List Relr.Dynamic.Runtime.Entry} (h : Silent (es.map Relr.Dynamic.Runtime.Entry.sym) ref.name)
    (apart : ∀ u ∈ es, ∀ w ∈ fs, w.sym.owner ≠ u.sym.owner) (plain : ref.symbolic = false) :
    choose false (es ++ fs) ref = choose false fs ref := by
  unfold choose
  rw [List.map_append,search_silent h (by
    intro u hu w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    exact apart a ha b hb) plain]
  cases hit : search false (fs.map Relr.Dynamic.Runtime.Entry.sym) ref with
  | none => rfl
  | some w =>
    obtain ⟨_,name,defined⟩ := search_named hit
    have none_ : es.filter (fun e => e.sym == w) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he eq
      have := h e.sym (List.mem_map_of_mem he)
      rw [eq_of_beq eq] at this
      simp [this name] at defined
    simp only [List.filter_append,none_,List.nil_append]

theorem Alike.choose {s t : Relr.Dynamic.Symbol} (a : Alike s t) (es : List Relr.Dynamic.Runtime.Entry) : choose false es s = choose false es t := by
  unfold Relr.Dynamic.Runtime.choose
  rw [a.search]

end Scope
/-! ## Two files -/

namespace Compare
open LinkReference.Dynamic (Resolver.Records Extended.Group Extended.Object)
open LinkReference.Dynamic.Resolver.Execution (initial)
open Relr.Dynamic.Runtime (atIndex entries choose Cell)

/-- What a loader needs to know of a file, as the file itself says it. -/
def objectOf (root : Mixed.Image) (libraries : List Relr.Dynamic.Source) : Extended.Object where
  soname := root.dir.soname
  libraries := libraries
  import_ k := (root.raw[k]?).map fun r =>
    let v := root.ver.entries[k]?.join
    ⟨r.name,r.info%16,(v.bind (·.provider)).getD [],v.map (·.name)⟩
  required _ := false

/-- A compared file, read again as `root`, with its libraries. `main` says that libc is outside of the model. -/
structure Side {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) (libraries : List Relr.Dynamic.Source) (main : Option Nat) where
  root : Mixed.Image
  decoded : Mixed.image ⟨b,0,some (LinkReference.Dynamic.ascii "<main>")⟩ = .ok root
  group : Extended.Group (objectOf root libraries) main root initial
  fresh : ∀ o ∈ group.libs, o.dir.soname ≠ root.dir.soname
  /-- The program does not search itself before others. -/
  plain : root.dir.symbolic = false

def side {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) (libraries : List Relr.Dynamic.Source) (main : Option Nat) :
    Result (Side a libraries main) := do
  match read : Mixed.image ⟨b,0,some (LinkReference.Dynamic.ascii "<main>")⟩ with
  | .error e => throw e
  | .ok root =>
    let g ← LinkReference.Dynamic.Extended.group (objectOf root libraries) main root initial
    let fresh ← CoreLink.need _ "a library has the name of the program"
    let plain ← CoreLink.need _ "unsupported symbolic program"
    return ⟨root,read,g,fresh.down,plain.down⟩

/-- Each symbol that a reference to its address names, with the row of the file. -/
def Agreement.rows {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) : HashSet (Key × Nat) :=
  a.report.references.foldl (fun s r => if r.use = .address then match rowAt a.view b .address r.addend r.site with
    | some row => s.insert (r.key,row)
    | none => s else s) {}

theorem Agreement.rows_mem {x : Image} {b : ByteArray} {f : Option Folding} {a : Agreement x b f} {r : Reference x a.view b} {row : Nat}
    (mem : r ∈ a.report.references) (use : r.use = .address) (at_ : rowAt a.view b .address r.addend r.site = some row) :
    (r.key,row) ∈ a.rows.toList := by
  let step := fun (s : HashSet (Key × Nat)) (r : Reference x a.view b) => if r.use = .address then match rowAt a.view b .address r.addend r.site with
    | some row => s.insert (r.key,row)
    | none => s else s
  have grows : ∀ (rs : List (Reference x a.view b)) (s : HashSet (Key × Nat)) p, p ∈ s → p ∈ rs.foldl step s := by
    intro rs
    induction rs with
    | nil => exact fun _ _ h => h
    | cons r rs ih =>
      intro s p h
      apply ih
      unfold step
      split
      · split
        · exact HashSet.mem_insert.mpr (.inr h)
        · exact h
      · exact h
  have all : ∀ (rs : List (Reference x a.view b)) (s : HashSet (Key × Nat)), r ∈ rs → (r.key,row) ∈ rs.foldl step s := by
    intro rs
    induction rs with
    | nil => intro _ h; cases h
    | cons q rs ih =>
      intro s h
      rcases List.mem_cons.mp h with rfl | h
      · refine grows rs (step s r) _ ?_
        have : step s r = s.insert (r.key,row) := by simp only [step]; rw [ite_eq_left use]; split <;> simp_all
        rw [this]
        exact HashSet.mem_insert_self
      · exact ih _ h
  rw [HashSet.mem_toList]
  unfold rows
  rw [← Array.foldl_toList]
  exact all _ _ (Array.mem_toList_iff.mpr mem)

variable {x : Image} {one two : ByteArray} {f g : Option Folding} {libraries : List Relr.Dynamic.Source} {main : Option Nat}

/-- Two rows ask for the same definition of a library, or a program has the name itself. -/
def SameAsk (l r : Mixed.Image) (m n : Nat) : Prop :=
  ∃ s ∈ (atIndex l m).toList, ∃ t ∈ (atIndex r n).toList, s.sym.defined = true ∨ t.sym.defined = true ∨
    Scope.Alike s.sym t.sym ∧ Scope.Silent ((entries [l]).map Runtime.Entry.sym) s.sym.name ∧
      Scope.Silent ((entries [r]).map Runtime.Entry.sym) t.sym.name

instance (l r m n) : Decidable (SameAsk l r m n) := by unfold SameAsk; infer_instance

/-- The loader copies the variable at this address and of this size. -/
def isCopy (c : Cell) : Bool := c.action matches .copy ..

structure Both (x : Image) (one two : ByteArray) (folding : Option Folding) (libraries : List Relr.Dynamic.Source) (main : Option Nat) where
  first : Agreement x one none
  second : Agreement x two folding
  left : Side first libraries main
  right : Side second libraries main
  needed : LinkReference.Dynamic.Extended.rootNode main left.root = LinkReference.Dynamic.Extended.rootNode main right.root
  asks : ∀ i ∈ first.rows.toList, ∀ j ∈ second.rows.toList, i.1 = j.1 → SameAsk left.root right.root i.2 j.2
  copies : ∀ c ∈ left.group.batches.flatten.filter isCopy, ∃ d ∈ right.group.batches.flatten.filter isCopy, c.action = d.action
  others : ∀ d ∈ right.group.batches.flatten.filter isCopy, ∃ c ∈ left.group.batches.flatten.filter isCopy, c.action = d.action

def both (x : Image) (one two : ByteArray) (freedom : Freedom) (libraries : List Relr.Dynamic.Source) (libc : Bool) :
    Result (Both x one two freedom.folds libraries (if libc then some 0 else none)) := do
  let first ← run x one
  let second ← run x two freedom
  let left ← side first libraries _
  let right ← side second libraries _
  let needed ← CoreLink.need _ "the files need different libraries"
  let asks ← CoreLink.need _ "the files ask for different definitions"
  let copies ← CoreLink.need _ "the first file copies more variables"
  let others ← CoreLink.need _ "the second file copies more variables"
  return ⟨first,second,left,right,needed.down,asks.down,copies.down,others.down⟩

namespace Both
variable (p : Both x one two f libraries main)

/-- Both programs search the same libraries, in the same order. -/
theorem libs : p.left.group.libs = p.right.group.libs := by
  have files := Except.ok.inj (p.left.group.read.symm.trans p.right.group.read)
  have h := p.left.group.discovery
  rw [files,p.needed] at h
  have order := Except.ok.inj (h.symm.trans p.right.group.discovery)
  rw [p.left.group.ordered,p.right.group.ordered,files,order]

private theorem entry_owner {os : List Mixed.Image} {u : Runtime.Entry} (h : u ∈ entries os) : ∃ o ∈ os, u.sym.owner = o.dir.soname := by
  obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,h⟩ := List.mem_filterMap.mp h
  obtain ⟨s,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨o,ho,rfl⟩

private theorem past {b : ByteArray} {a : Agreement x b g} (s : Side a libraries main) {ref : Relr.Dynamic.Symbol}
    (silent : Scope.Silent ((entries [s.root]).map Runtime.Entry.sym) ref.name) (plain : ref.symbolic = false) :
    choose false (entries (s.root::s.group.libs)) ref = choose false (entries s.group.libs) ref := by
  rw [show entries (s.root::s.group.libs) = entries [s.root] ++ entries s.group.libs by simp [entries]]
  refine Scope.choose_silent silent (fun u hu w hw eq => ?_) plain
  obtain ⟨o,ho,ou⟩ := entry_owner hu
  obtain ⟨q,hq,ow⟩ := entry_owner hw
  cases List.mem_singleton.mp ho
  exact s.fresh q hq (ow.symm.trans (eq.trans ou))

/-- The loader finds the same library definition for a reference in both files. Only a name that
a program defines itself is left out, for example a function whose address the program has fixed. -/
theorem same_lookup {i : Reference x p.first.view one} {j : Reference x p.second.view two} (hi : i ∈ p.first.report.references)
    (hj : j ∈ p.second.report.references) (key : i.key = j.key) (ui : i.use = .address) (uj : j.use = .address) :
    ∃ m n s t, rowAt p.first.view one .address i.addend i.site = some m ∧ rowAt p.second.view two .address j.addend j.site = some n ∧
      atIndex p.left.root m = some s ∧ atIndex p.right.root n = some t ∧ (s.sym.defined = true ∨ t.sym.defined = true ∨
        choose false (entries (p.left.root::p.left.group.libs)) s.sym = choose false (entries (p.right.root::p.right.group.libs)) t.sym) := by
  obtain ⟨m,hm,_⟩ := i.bound
  obtain ⟨n,hn,_⟩ := j.bound
  rw [ui] at hm
  rw [uj] at hn
  obtain ⟨s,hs,t,ht,same⟩ := p.asks _ (Agreement.rows_mem hi ui hm) _ (Agreement.rows_mem hj uj hn) key
  refine ⟨m,n,s,t,hm,hn,by simpa using hs,by simpa using ht,?_⟩
  rcases same with d | d | ⟨alike,left,right⟩
  · exact .inl d
  · exact .inr (.inl d)
  · refine .inr (.inr ?_)
    rw [past p.left left alike.symbolic.1,past p.right right alike.symbolic.2,p.libs,alike.choose]

/-- Each variable that one program holds a copy of has a copy in the other, from the same address of the
same library and of the same size. Both start with the library's bytes after its relocation. -/
theorem same_copy {c : Cell} (mem : c ∈ p.left.group.batches.flatten) (copy : isCopy c = true) :
    ∃ d ∈ p.right.group.batches.flatten, ∃ src cap size, c.action = .copy src cap size ∧ d.action = .copy src cap size ∧
      (∀ calls, Relr.Store.read (Runtime.loaded (Runtime.mapped (p.left.root::p.left.group.libs)) p.left.group.batches.flatten calls) c.site (min cap size) =
        Relr.Store.read (Runtime.relocated (Runtime.mapped (p.left.root::p.left.group.libs)) p.left.group.batches.flatten) src (min cap size)) ∧
      ∀ calls, Relr.Store.read (Runtime.loaded (Runtime.mapped (p.right.root::p.right.group.libs)) p.right.group.batches.flatten calls) d.site (min cap size) =
        Relr.Store.read (Runtime.relocated (Runtime.mapped (p.right.root::p.right.group.libs)) p.right.group.batches.flatten) src (min cap size) := by
  obtain ⟨d,hd,eq⟩ := p.copies c (List.mem_filter.mpr ⟨mem,copy⟩)
  have hd := (List.mem_filter.mp hd).1
  obtain ⟨site,action⟩ := c
  obtain ⟨at_,action'⟩ := d
  simp only at eq
  subst eq
  cases action with
  | copy src cap size =>
    refine ⟨_,hd,src,cap,size,rfl,rfl,fun calls => ?_,fun calls => ?_⟩
    · have := Runtime.effect p.left.group.safe (Runtime.mapped (p.left.root::p.left.group.libs)) calls _ mem
      simpa only [Cell.size,Runtime.content] using this
    · have := Runtime.effect p.right.group.safe (Runtime.mapped (p.right.root::p.right.group.libs)) calls _ hd
      simpa only [Cell.size,Runtime.content] using this
  | _ => simp [isCopy] at copy

end Both
/-! ## Startup and exit -/

/-- The functions of an array in the order of the plan, as the symbols and addends of its words. -/
def _root_.SystemLink.Image.functions (x : Image) (name : String) : Result (List (Key × Int)) := do
  if !x.layout.has name then return []
  let s := x.layout.sections[x.layout.at_[name]!]!
  s.pieces.toList.flatMapM fun (a,_) => (List.range (x.plan.atoms[a]!.data.size/8)).mapM fun q =>
    match x.refers (a,8*q) with
    | some w => return w
    | none => throw s!"unexpected word in {name}"

/-- The array between these tags has exactly these functions. -/
def Lists {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b) (tags : Nat × Nat) (ws : List (Key × Int)) : Prop :=
  (s.view.tags.lookup tags.2).getD 0 = 8*ws.length ∧ (ws = [] ∨ ∃ a ∈ s.view.tags.lookup tags.1, ∀ w ∈ ws.zipIdx, s.Points (a+8*w.2) w.1.1 w.1.2)

instance {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b) (tags ws) : Decidable (Lists s tags ws) := by unfold Lists; infer_instance

/-- DT_INIT or DT_FINI names this function, if there is one. -/
def Calls {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b) (tag : Nat) (name : String) : Prop :=
  match (x.routine name).bind fun _ => x.plan.link.source.index[name]? with
  | some k => ∃ t ∈ s.view.tags.lookup tag, s.home k = some t
  | none => s.view.tags.lookup tag = none

instance {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b) (tag name) : Decidable (Calls s tag name) := by
  unfold Calls; split <;> infer_instance

/-- Two files with the same functions to run at startup and exit. -/
structure SameStart (x : Image) (one two : ByteArray) where
  atoms : Atoms x
  left : Sight atoms one
  right : Sight atoms two
  lists : ∀ a ∈ arrays, ∃ ws ∈ (x.functions a.1).toOption, Lists left a.2 ws ∧ Lists right a.2 ws
  calls : ∀ c ∈ [(12,x.plan.options.init),(13,x.plan.options.fini)], Calls left c.1 c.2 ∧ Calls right c.1 c.2

def sameStart {x : Image} {one two : ByteArray} {f g : Option Folding} (a : Agreement x one f) (b : Agreement x two g) : Result (SameStart x one two) := do
  let m := Atoms.of x
  let ⟨l,_⟩ ← Unwinding.sight m a
  let ⟨r,_⟩ ← Unwinding.sight m b
  for (name,_) in arrays do let _ ← x.functions name
  let lists ← CoreLink.need _ "different startup or exit functions"
  let calls ← CoreLink.need _ "different DT_INIT or DT_FINI"
  return ⟨m,l,r,lists.down,calls.down⟩

theorem Lists.loaded {x : Image} {m : Atoms x} {b : ByteArray} {s : Sight m b} {tags : Nat × Nat} {ws : List (Key × Int)} (h : Lists s tags ws)
    {l : View.Loader} {address : Key → Nat} (ok : s.Meets l address) {i : Nat} {w : Key × Int} (at_ : ws[i]? = some w) :
    ∃ a, s.view.tags.lookup tags.1 = some a ∧ s.view.tags.lookup tags.2 = some (8*ws.length) ∧
      ∀ calls, (Relr.Elf.peek 8 (s.mem l calls) (a+8*i) : Int) = (address w.1+w.2) % 2^64 := by
  obtain ⟨size,empty | ⟨a,ha,points⟩⟩ := h
  · simp [empty] at at_
  · refine ⟨a,ha,?_,fun calls => Sight.Points.loaded (points (w,i) (by simpa [List.mem_zipIdx_iff_getElem?] using at_)) ok⟩
    have pos : 0 < ws.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      omega
    cases t : s.view.tags.lookup tags.2 with
    | none => simp [t] at size; omega
    | some n => simp [t] at size; rw [size]

/-- Both programs run the functions of the inputs in the same order. Word `i` of an array holds the
address of the same symbol in both, wherever each file has it and is loaded, and both arrays have the same length. -/
theorem SameStart.same_functions {x : Image} {one two : ByteArray} (p : SameStart x one two) {name : String} {tags : Nat × Nat}
    (mem : (name,tags) ∈ arrays) : ∃ ws, x.functions name = .ok ws ∧ ∀ (i : Nat) (w : Key × Int), ws[i]? = some w →
      ∀ {k l : View.Loader} {here there : Key → Nat}, p.left.Meets k here → p.right.Meets l there →
        ∃ a b, p.left.view.tags.lookup tags.1 = some a ∧ p.right.view.tags.lookup tags.1 = some b ∧
          p.left.view.tags.lookup tags.2 = p.right.view.tags.lookup tags.2 ∧ ∀ before after,
            (Relr.Elf.peek 8 (p.left.mem k before) (a+8*i) : Int) = (here w.1+w.2) % 2^64 ∧
            (Relr.Elf.peek 8 (p.right.mem l after) (b+8*i) : Int) = (there w.1+w.2) % 2^64 := by
  obtain ⟨ws,h,left,right⟩ := p.lists _ mem
  refine ⟨ws,?_,fun i w at_ k l here there ok ok' => ?_⟩
  · cases e : x.functions name <;> simp [e,Except.toOption] at h
    rw [h]
  · obtain ⟨a,ha,na,va⟩ := left.loaded ok at_
    obtain ⟨b,hb,nb,vb⟩ := right.loaded ok' at_
    exact ⟨a,b,ha,hb,na.trans nb.symm,fun before after => ⟨va before,vb after⟩⟩

/-- The same function is DT_INIT, and the same is DT_FINI, in both. -/
theorem SameStart.same_routines {x : Image} {one two : ByteArray} (p : SameStart x one two) {tag : Nat} {name : String}
    (mem : (tag,name) ∈ [(12,x.plan.options.init),(13,x.plan.options.fini)]) :
    (p.left.view.tags.lookup tag = none ∧ p.right.view.tags.lookup tag = none) ∨
      ∃ k a b, x.plan.link.source.index[name]? = some k ∧ p.left.view.tags.lookup tag = some a ∧ p.right.view.tags.lookup tag = some b ∧
        p.left.home k = some a ∧ p.right.home k = some b := by
  obtain ⟨left,right⟩ := p.calls _ mem
  simp only [Calls] at left right
  cases h : (x.routine name).bind fun _ => x.plan.link.source.index[name]? with
  | none =>
    rw [h] at left right
    exact .inl ⟨left,right⟩
  | some k =>
    rw [h] at left right
    obtain ⟨a,ha,la⟩ := left
    obtain ⟨b,hb,lb⟩ := right
    obtain ⟨_,_,index⟩ := Option.bind_eq_some_iff.mp h
    exact .inr ⟨k,a,b,index,ha,hb,la,lb⟩

/-! ## Resolvers -/

/-- Two addresses are the same place of a library, or of an input section that each file has somewhere. -/
def SamePlace {x : Image} {m : Atoms x} {one two : ByteArray} (s : Sight m one) (t : Sight m two) (p q : Nat) : Prop :=
  p = q ∨ ∃ i ∈ List.range x.plan.atoms.size, ∃ a ∈ s.base i, ∃ b ∈ t.base i, a ≤ p ∧ p < a+x.plan.atoms[i]!.data.size ∧ q = b+(p-a)

instance {x : Image} {m : Atoms x} {one two : ByteArray} (s : Sight m one) (t : Sight m two) (p q) : Decidable (SamePlace s t p q) := by unfold SamePlace; infer_instance

/-- The resolvers that ran, with their results: first at startup and then at first calls. -/
def ran {j : Extended.Object} {main : Option Nat} {root : Mixed.Image} {g : Extended.Group j main root initial} {fuel : Nat} {sites : List Nat} {cache : Bool}
    (r : LinkReference.Dynamic.Resolver.Execution.Report g fuel sites cache) : List (Nat × Nat) :=
  r.startup.answers.map (fun a => (a.job.pc,a.result)) ++ r.demands.log.map fun d => (d.pc,d.target)

/-- Both programs run the same resolvers, from the bytes of the files, and get the same functions. The
order can differ, since each linker sorts relocations in its own way. -/
structure SameResolvers {x : Image} {one two : ByteArray} {f : Option Folding} {libraries : List Relr.Dynamic.Source} {main : Option Nat}
    (p : Both x one two f libraries main) (fuel : Nat) where
  start : SameStart x one two
  left : LinkReference.Dynamic.Resolver.Execution.Report p.left.group fuel [] true
  right : LinkReference.Dynamic.Resolver.Execution.Report p.right.group fuel [] true
  here : ∀ a ∈ ran left, ∃ b ∈ ran right, SamePlace start.left start.right a.1 b.1 ∧ SamePlace start.left start.right a.2 b.2
  there : ∀ b ∈ ran right, ∃ a ∈ ran left, SamePlace start.left start.right a.1 b.1 ∧ SamePlace start.left start.right a.2 b.2

def sameResolvers {x : Image} {one two : ByteArray} {f : Option Folding} {libraries : List Relr.Dynamic.Source} {main : Option Nat}
    (p : Both x one two f libraries main) (fuel : Nat) : Result (SameResolvers p fuel) := do
  let start ← sameStart p.first p.second
  let left ← LinkReference.Dynamic.Resolver.Execution.check p.left.group fuel [] true
  let right ← LinkReference.Dynamic.Resolver.Execution.check p.right.group fuel [] true
  let here ← CoreLink.need _ "the first file runs another resolver"
  let there ← CoreLink.need _ "the second file runs another resolver"
  return ⟨start,left,right,here.down,there.down⟩

end Compare
end SystemLink
