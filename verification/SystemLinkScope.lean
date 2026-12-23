import SystemLinkRun
import SystemLinkMemoryProofs

/-! What a loader finds for a symbol row, by its own search through the program and its
libraries. The other results take the choices of a loader as given. Here they come from the
breadth-first search, and two files that name a library's definition find the same one. -/
namespace SystemLink
open Std Relr.Dynamic

/-! ## Search -/

namespace Scope

private theorem find_named {p : Relr.Dynamic.Symbol → Bool} {n : NameBytes} (only : ∀ s, p s = true → (s.name == n) = true) (ss : List Relr.Dynamic.Symbol) :
    (ss.filter (·.name == n)).find? p = ss.find? p := by
  rw [List.find?_filter]
  congr 1
  funext s
  cases h : p s with
  | false => simp
  | true => simp [only s h]

private theorem filter_named {p : Relr.Dynamic.Symbol → Bool} {n : NameBytes} (only : ∀ s, p s = true → (s.name == n) = true) (ss : List Relr.Dynamic.Symbol) :
    (ss.filter (·.name == n)).filter p = ss.filter p := by
  rw [List.filter_filter]
  congr 1
  funext s
  cases h : p s with
  | false => simp
  | true => simp [only s h]

/-- Only definitions of the name matter to a search for it. -/
theorem named (ss : List Relr.Dynamic.Symbol) (ref : Relr.Dynamic.Symbol) :
    search false (ss.filter (·.name == ref.name)) ref = search false ss ref := by
  have one : ∀ o s, immediate o ref s = true → (s.name == ref.name) = true := by
    intro o s h; simp only [immediate,Bool.and_eq_true] at h; exact h.1.1.2
  have two : ∀ o s, deferred o ref s = true → (s.name == ref.name) = true := by
    intro o s h; simp only [deferred,Bool.and_eq_true] at h; exact h.1.1.1.1.2
  have pick_ : ∀ o, pick (ss.filter (·.name == ref.name)) ref o = pick ss ref o := by
    intro o
    unfold pick
    rw [find_named (one o),filter_named (two o)]
  have owners_ : owners (ss.filter (·.name == ref.name)) ref = owners ss ref := by
    unfold owners
    rw [List.filter_filter]
    simp
  have provider_ : provider (ss.filter (·.name == ref.name)) ref = provider ss ref := by
    funext o; unfold provider; rw [pick_]
  unfold search candidates
  rw [owners_,provider_]

/-- What a search depends on, besides definitions. -/
structure Alike (s t : Relr.Dynamic.Symbol) : Prop where
  name : s.name = t.name
  version : s.versionName = t.versionName
  hidden : s.hiddenVersion = t.hiddenVersion
  defined : s.defined = false ∧ t.defined = false
  global : s.bindLocal = false ∧ t.bindLocal = false ∧ s.visibility = 0 ∧ t.visibility = 0
  weak : s.weak = t.weak
  symbolic : s.symbolic = false ∧ t.symbolic = false

instance (s t) : Decidable (Alike s t) :=
  decidable_of_iff (s.name = t.name ∧ s.versionName = t.versionName ∧ s.hiddenVersion = t.hiddenVersion ∧
    (s.defined = false ∧ t.defined = false) ∧ (s.bindLocal = false ∧ t.bindLocal = false ∧ s.visibility = 0 ∧ t.visibility = 0) ∧
    s.weak = t.weak ∧ s.symbolic = false ∧ t.symbolic = false)
    ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

theorem Alike.search {s t : Relr.Dynamic.Symbol} (a : Alike s t) (ss : List Relr.Dynamic.Symbol) : Relr.Dynamic.search false ss s = Relr.Dynamic.search false ss t := by
  have one : ∀ o, immediate o s = immediate o t := by
    intro o; funext u; simp only [immediate,requestedVersion,a.name,a.version]
  have two : ∀ o, deferred o s = deferred o t := by
    intro o; funext u; simp only [deferred,requestedVersion,a.name,a.version,a.hidden,a.defined.1,a.defined.2]
  have pick_ : ∀ o, pick ss s o = pick ss t o := by intro o; unfold pick; rw [one,two]
  have provider_ : provider ss s = provider ss t := by funext o; unfold provider; rw [pick_]
  unfold Relr.Dynamic.search candidates owners
  rw [provider_]
  simp [a.symbolic.1,a.symbolic.2,a.name]

theorem Alike.resolve {s t : Relr.Dynamic.Symbol} (a : Alike s t) (ss : List Relr.Dynamic.Symbol) : Relr.Dynamic.resolve ss s = Relr.Dynamic.resolve ss t := by
  unfold Relr.Dynamic.resolve resolveWith
  simp [a.global.1,a.global.2.1,a.global.2.2.1,a.global.2.2.2,a.search ss,a.weak]

/-- The files that a program was loaded with, and what their order depends on. -/
theorem names_apart {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} (g : LinkReference.Dynamic.Compare.Loaded src files) (n : NameBytes)
    (out : ∀ s ∈ g.main.search, s.name ≠ n) :
    (scopeOf g.objects).filter (·.name == n) =
      (scopeOf (g.order.flatMap fun o => g.files.filter (·.node.soname == o))).filter (·.name == n) := by
  have gone : g.main.search.filter (·.name == n) = [] :=
    List.filter_eq_nil_iff.mpr fun s hs => by simpa using out s hs
  unfold Relr.Dynamic.Lazy.Group.objects orderedObjects scopeOf
  simp only [List.flatMap_assoc,List.filter_flatMap]
  congr 1
  funext o
  rw [List.filter_cons]
  split
  · rw [List.flatMap_cons,gone,List.nil_append]
  · rfl

end Scope

/-- Two programs that use the same libraries and need them in the same order search them in
the same order. -/
structure SameLibraries {src dst : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} (left : LinkReference.Dynamic.Compare.Loaded src files) (right : LinkReference.Dynamic.Compare.Loaded dst files) : Prop where
  needed : left.main.node = right.main.node
  files : left.files = right.files

/-- Reading the same files twice gives the same libraries. -/
theorem verified_files {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} {g : LinkReference.Dynamic.Compare.Loaded src files}
    (ok : Relr.Dynamic.Lazy.verify src files LinkReference.Dynamic.policy = .ok g) :
    ∃ r, readAllWith readLazyObject files = .ok r ∧ r.val = g.files := by
  unfold Relr.Dynamic.Lazy.verify at ok
  obtain ⟨⟨main,_⟩,_,ok⟩ := Dir.bound ok
  obtain ⟨⟨fs,hf⟩,read,ok⟩ := Dir.bound ok
  dsimp only at ok
  refine ⟨_,read,?_⟩
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

theorem SameLibraries.of_verify {src dst : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} {left : LinkReference.Dynamic.Compare.Loaded src files} {right : LinkReference.Dynamic.Compare.Loaded dst files}
    (one : Relr.Dynamic.Lazy.verify src files LinkReference.Dynamic.policy = .ok left)
    (two : Relr.Dynamic.Lazy.verify dst files LinkReference.Dynamic.policy = .ok right)
    (needed : left.main.node = right.main.node) : SameLibraries left right := by
  obtain ⟨r,hr,eq⟩ := verified_files one
  obtain ⟨t,ht,eq'⟩ := verified_files two
  rw [hr] at ht
  cases ht
  exact ⟨needed,eq.symm.trans eq'⟩

theorem SameLibraries.objects {src dst : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} {left : LinkReference.Dynamic.Compare.Loaded src files} {right : LinkReference.Dynamic.Compare.Loaded dst files}
    (s : SameLibraries left right) : left.order = right.order := by
  have one := left.discovery
  have two := right.discovery
  have node : selectedNode [] left.main = selectedNode [] right.main := by
    unfold selectedNode canonical
    simp [s.needed]
  rw [s.files,node,two] at one
  exact (Except.ok.inj one).symm

/-- A name that neither program defines leads to the same address in both, if they were
loaded with the same libraries at the same places. -/
theorem SameLibraries.resolve {src dst : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} {left : LinkReference.Dynamic.Compare.Loaded src files} {right : LinkReference.Dynamic.Compare.Loaded dst files}
    (l : SameLibraries left right) {s t : Relr.Dynamic.Symbol} (a : Scope.Alike s t)
    (one : ∀ u ∈ left.main.search, u.name ≠ s.name) (two : ∀ u ∈ right.main.search, u.name ≠ s.name) :
    Relr.Dynamic.resolve (scopeOf left.objects) s = Relr.Dynamic.resolve (scopeOf right.objects) t := by
  rw [a.resolve]
  have scopes : search false (scopeOf left.objects) t = search false (scopeOf right.objects) t := by
    rw [← Scope.named (scopeOf left.objects),← Scope.named (scopeOf right.objects),← a.name,
      Scope.names_apart left _ one,Scope.names_apart right _ two,l.objects,l.files]
  unfold Relr.Dynamic.resolve resolveWith
  rw [scopes]

/-! ## Loaded programs -/

/-- The loader puts the program where the group has it, and gives each symbol row the address
that the search finds, or zero for a weak reference without a definition. -/
structure View.Loader.Follows (l : View.Loader) {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} (g : LinkReference.Dynamic.Compare.Loaded src files) : Prop where
  bias : l.bias = src.bias
  find : ∀ row s, g.main.symbols[row]? = some s → l.find row = (Relr.Dynamic.resolve (scopeOf g.objects) s).getD 0

namespace Compare

/-- Comparisons are only made for x86-64. -/
theorem Agreement.usual {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) (x86 : x.machine = .x86) :
    a.view.Usual := by
  unfold View.Usual
  rw [(View.read_sound a.read).2,x86]
  rfl

/-- Two rows of the dynamic symbol tables ask for the same definition, unless a program has
it itself. -/
def Asking {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} (left : LinkReference.Dynamic.Compare.Loaded src files) (right : LinkReference.Dynamic.Compare.Loaded dst others) (m n : Nat) : Prop :=
  ∃ s ∈ left.main.symbols[m]?, ∃ t ∈ right.main.symbols[n]?, s.defined = true ∨ t.defined = true ∨
    Scope.Alike s t ∧ (∀ u ∈ left.main.search, u.name ≠ s.name) ∧ ∀ u ∈ right.main.search, u.name ≠ s.name

instance {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} (left : LinkReference.Dynamic.Compare.Loaded src files) (right : LinkReference.Dynamic.Compare.Loaded dst others) (m n) :
    Decidable (Asking left right m n) := by unfold Asking; infer_instance

/-- For each symbol, the references to its address in the two files ask for the same. -/
def Asks {x : Image} {a b : ByteArray} {w v : View} (one : Array (Reference x w a)) (two : Array (Reference x v b))
    {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} (left : LinkReference.Dynamic.Compare.Loaded src files) (right : LinkReference.Dynamic.Compare.Loaded dst others) : Prop :=
  ∀ i ∈ one.toList, i.use = .address → ∀ j ∈ two.toList, j.use = .address → i.key = j.key →
    ∃ m ∈ rowAt w a .address i.addend i.site, ∃ n ∈ rowAt v b .address j.addend j.site, Asking left right m n

instance {x : Image} {a b : ByteArray} {w v : View} (one : Array (Reference x w a)) (two : Array (Reference x v b))
    {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} (left : LinkReference.Dynamic.Compare.Loaded src files) (right : LinkReference.Dynamic.Compare.Loaded dst others) :
    Decidable (Asks one two left right) := by unfold Asks; infer_instance

/-- Two files that compare equal to one plan have the same address in memory for each
reference to a library, when they are loaded with the same libraries. Nothing is assumed about
the loader but its search. A symbol that a program defines itself has an address of that program. -/
theorem same_address {x : Image} {a b : ByteArray} {f g : Option Folding} {one : Agreement x a f} {two : Agreement x b g}
    (x86 : x.machine = .x86) {files : List Relr.Dynamic.Source} {left : LinkReference.Dynamic.Compare.Loaded one.source files} {right : LinkReference.Dynamic.Compare.Loaded two.source files} (libs : SameLibraries left right)
    (asks : Asks one.report.references two.report.references left right)
    {i : Reference x one.view a} {j : Reference x two.view b} (hi : i ∈ one.report.references) (hj : j ∈ two.report.references)
    (key : i.key = j.key) (ui : i.use = .address) (uj : j.use = .address) (addend : i.addend = j.addend)
    {k l : View.Loader} (first : k.Follows left) (second : l.Follows right)
    (before after : List Relr.Dynamic.Runtime.Call)
    (early : View.Ready one.view k before i.site) (late : View.Ready two.view l after j.site)
    (foreign : ∀ m s, rowAt one.view a .address i.addend i.site = some m → left.main.symbols[m]? = some s → s.defined = false)
    (foreign' : ∀ m s, rowAt two.view b .address j.addend j.site = some m → right.main.symbols[m]? = some s → s.defined = false) :
    Relr.Elf.peek 8 (one.view.memory a k before) (k.bias+i.site) = Relr.Elf.peek 8 (two.view.memory b l after) (l.bias+j.site) := by
  obtain ⟨m,hm,n,hn,s,hs,t,ht,same⟩ := asks i (Array.mem_toList_iff.mpr hi) ui j (Array.mem_toList_iff.mpr hj) uj key
  obtain ⟨m',_,rm,_,_,_,p⟩ := i.loaded (one.usual x86) one.reads (by simp [ui]) before early
  obtain ⟨n',_,rn,_,_,_,q⟩ := j.loaded (two.usual x86) two.reads (by simp [uj]) after late
  rw [ui] at rm
  rw [uj] at rn
  cases Option.some.inj (hm.symm.trans rm)
  cases Option.some.inj (hn.symm.trans rn)
  rcases same with d | d | ⟨alike,own,other⟩
  · simp [foreign m s hm hs] at d
  · simp [foreign' n t hn ht] at d
  · rw [p,q]
    simp only [Reference.target,ui,uj,first.find m s hs,second.find n t ht,libs.resolve alike own other,addend]

/-- Two files of one command that use the same libraries, need them in the same order and ask
them for the same definitions. -/
structure SameLoads (x : Image) (one two : ByteArray) (folding : Option Folding) where
  x86 : x.machine = .x86
  first : Agreement x one none
  second : Agreement x two folding
  files : List Relr.Dynamic.Source
  left : LinkReference.Dynamic.Compare.Loaded first.source files
  right : LinkReference.Dynamic.Compare.Loaded second.source files
  libraries : SameLibraries left right
  asks : Asks first.report.references second.report.references left right
  symbolic : left.main.dir.symbolic = right.main.dir.symbolic

def sameLoads (x : Image) (one two : ByteArray) (files : List Relr.Dynamic.Source) (freedom : Freedom) :
    Result (SameLoads x one two freedom.folds) := do
  let x86 ← CoreLink.need _ "expected x86-64"
  let first ← run x one
  let second ← run x two freedom
  match l : Relr.Dynamic.Lazy.verify first.source files LinkReference.Dynamic.policy,
      r : Relr.Dynamic.Lazy.verify second.source files LinkReference.Dynamic.policy with
  | .error e,_ | _,.error e => throw e
  | .ok left,.ok right =>
    let needed ← CoreLink.need _ "the files need different libraries"
    let asks ← CoreLink.need _ "the files ask for different definitions"
    let symbolic ← CoreLink.need _ "the files bind their own symbols differently"
    return ⟨x86.down,first,second,files,left,right,.of_verify l r needed.down,asks.down,symbolic.down⟩

theorem symbolic_of {o : Dso} {s : Relr.Dynamic.Symbol} (mem : s ∈ o.symbols) : s.symbolic = o.dir.symbolic := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp mem
  rfl

/-- Either both files search their own definitions before all others, or neither does. -/
theorem SameLoads.same_priority {x : Image} {one two : ByteArray} {f : Option Folding} (r : SameLoads x one two f)
    {s t : Relr.Dynamic.Symbol} (left : s ∈ r.left.main.symbols) (right : t ∈ r.right.main.symbols) :
    s.symbolic = t.symbolic := by
  rw [symbolic_of left,symbolic_of right,r.symbolic]

/-- A file that searches itself first finds its own definition, whatever comes earlier. -/
theorem self_first {o : Dso} (all : o.dir.symbolic = true) {s t : Relr.Dynamic.Symbol} (mem : s ∈ o.symbols)
    (scope : List Relr.Dynamic.Symbol) (own : Offers scope s s.owner t) :
    search false scope s = some t ∧
      (s.visibility = 0 → s.bindLocal = false → Relr.Dynamic.resolve scope s = some t.addr) := by
  have first := symbolic_priority scope s t ((symbolic_of mem).trans all) own
  exact ⟨(selected_iff ..).mpr first,fun vis ext => preempted vis ext first⟩

/-- Each reference to a library holds the same address in both, after any first calls. -/
theorem SameLoads.same_address {x : Image} {one two : ByteArray} {f : Option Folding} (r : SameLoads x one two f)
    {i : Reference x r.first.view one} {j : Reference x r.second.view two} (hi : i ∈ r.first.report.references) (hj : j ∈ r.second.report.references)
    (key : i.key = j.key) (ui : i.use = .address) (uj : j.use = .address) (addend : i.addend = j.addend)
    {k l : View.Loader} (first : k.Follows r.left) (second : l.Follows r.right)
    (before after : List Relr.Dynamic.Runtime.Call)
    (early : View.Ready r.first.view k before i.site) (late : View.Ready r.second.view l after j.site)
    (foreign : ∀ m s, rowAt r.first.view one .address i.addend i.site = some m → r.left.main.symbols[m]? = some s → s.defined = false)
    (foreign' : ∀ m s, rowAt r.second.view two .address j.addend j.site = some m → r.right.main.symbols[m]? = some s → s.defined = false) :
    Relr.Elf.peek 8 (r.first.view.memory one k before) (k.bias+i.site) =
      Relr.Elf.peek 8 (r.second.view.memory two l after) (l.bias+j.site) :=
  Compare.same_address r.x86 r.libraries r.asks hi hj key ui uj addend first second before after early late foreign foreign'

end Compare
end SystemLink
