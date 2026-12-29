import MachoLinkLoads
import MachoLinkImageRead
import MachoLinkMeaning

/-! The load commands that an ordinary link of Bald writes, in its order, and what the image checker finds in them.

`Commands` has their numbers. `read_says` gives the parts of the view that come from the load commands, for any file that starts with these bytes. -/
namespace MachoLink.Loads
open CoreLink Tables Image

/-- A library to load. -/
structure Wanted where
  loading : Loading
  name : List UInt8
  current : Nat
  compatibility : Nat

/-- The numbers of all commands. -/
structure Commands where
  cpu : Nat
  subtype : Nat
  kind : Nat
  flags : Nat
  segments : List (Segment × List Row)
  /-- The places and sizes of chained fixups and exports, or for older systems of five tables. -/
  fixups : Sum ((Nat × Nat) × (Nat × Nat)) (List (Nat × Nat))
  symbols : Nat × Nat × Nat × Nat
  kinds : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
  /-- A dylib's own name, current version and compatibility version. -/
  install : Option (List UInt8 × Nat × Nat)
  libraries : List Wanted
  runpaths : List (List UInt8)
  starts : Nat × Nat
  data : Nat × Nat
  uuid : List UInt8
  platform : Load
  source : Nat
  /-- Where a program starts, from the header, and the size of its stack. -/
  main : Option (Nat × Nat)
  signature : Option (Nat × Nat)

namespace Commands
variable (c : Commands)

def fixupLoads : List Load :=
  match c.fixups with
  | .inl (a,b) => [.table 0x80000034 a.1 a.2,.table 0x80000033 b.1 b.2]
  | .inr [a,b,w,l,e] => [.info a b w l e]
  | .inr _ => []

def libraryLoads : List Load :=
  c.libraries.map (fun y => .library y.loading y.name y.current y.compatibility) ++ c.runpaths.map .runpath

/-- All of them, in Bald's order. -/
def loads : List Load :=
  c.segments.map (fun s => .segment s.1 s.2) ++ c.fixupLoads ++
  [.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2,.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2] ++
  c.install.toList.map (fun x => .install x.1 x.2.1 x.2.2) ++
  (if c.main.isNone then c.libraryLoads else []) ++
  [.table 0x26 c.starts.1 c.starts.2,.table 0x29 c.data.1 c.data.2,.uuid c.uuid,c.platform,.source c.source] ++
  c.main.toList.flatMap (fun m => [.loader "/usr/lib/dyld".toUTF8.data.toList,.main m.1 m.2] ++ c.libraryLoads) ++
  c.signature.toList.map (fun s => .table 0x1d s.1 s.2)

/-- The file's first bytes. -/
def bytes : List UInt8 := file ⟨c.cpu,c.subtype,c.kind,c.flags⟩ c.loads

/-- What the tables are, unless they are empty. -/
def tables : List Table :=
  (match c.fixups with
    | .inl (a,b) => [⟨"chained fixups",a.1,a.2⟩,⟨"exports",b.1,b.2⟩]
    | .inr [a,b,w,l,e] => [⟨"rebase",a.1,a.2⟩,⟨"bind",b.1,b.2⟩,⟨"weak bind",w.1,w.2⟩,⟨"lazy bind",l.1,l.2⟩,⟨"exports",e.1,e.2⟩]
    | .inr _ => []) ++
  [⟨"symbols",c.symbols.1,16*c.symbols.2.1⟩,⟨"names",c.symbols.2.2.1,c.symbols.2.2.2⟩,⟨"indirect symbols",c.kinds.2.2.2.1,4*c.kinds.2.2.2.2⟩,
    ⟨"function starts",c.starts.1,c.starts.2⟩,⟨"data in code",c.data.1,c.data.2⟩] ++ c.signature.toList.map fun s => ⟨"code signature",s.1,s.2⟩

/-- The platform that the image is for. -/
def target : Platform :=
  match c.platform with
  | .platform id minimum sdk | .old id minimum sdk => ⟨id,minimum,sdk⟩
  | _ => default

/-- The numbers fit and the names can be stored. -/
structure Good : Prop where
  machine : Small [(4,c.cpu),(4,c.subtype),(4,c.flags)] ∧ c.kind ∈ [2,6,8]
  long : c.loads.length < 256^4 ∧ (Loads.bytes c.loads).length < 256^4
  segments : ∀ s ∈ c.segments, (Load.segment s.1 s.2).Ready default
  fixups : match c.fixups with
    | .inl (a,b) => Small [(4,a.1),(4,a.2),(4,b.1),(4,b.2)]
    | .inr l => l.length = 5 ∧ ∀ x ∈ l, x.1 < 256^4 ∧ x.2 < 256^4
  symbols : (Load.symbols c.symbols.1 c.symbols.2.1 c.symbols.2.2.1 c.symbols.2.2.2).Ready default
  kinds : (Load.kinds c.kinds.1 c.kinds.2.1 c.kinds.2.2.1 c.kinds.2.2.2).Ready default
  install : ∀ x ∈ c.install, Clean x.1 ∧ Small [(4,x.2.1),(4,x.2.2)]
  libraries : ∀ y ∈ c.libraries, Clean y.name ∧ Small [(4,y.current),(4,y.compatibility)]
  runpaths : ∀ x ∈ c.runpaths, Clean x
  starts : Small [(4,c.starts.1),(4,c.starts.2)]
  data : Small [(4,c.data.1),(4,c.data.2)]
  uuid : c.uuid.length = 16
  platform : c.platform.Ready default ∧ (c.platform matches .platform .. | .old ..) = true
  main : ∀ m ∈ c.main, Small [(8,m.1),(8,m.2)]
  signature : ∀ s ∈ c.signature, Small [(4,s.1),(4,s.2)]

end Commands

theorem Takes.append : ∀ {a b : List Load} {d : Draft}, Takes d a → Takes (a.foldl Load.add d) b → Takes d (a ++ b)
  | [], _, _, _, h => h
  | _ :: _, _, _, .cons ready rest, h => .cons ready (rest.append h)

theorem Takes.one {l : Load} {d : Draft} (h : l.Ready d) : Takes d [l] := .cons h .nil

/-- Commands that the reader takes at any time, such as segments and libraries. -/
theorem Takes.free : ∀ {ls : List Load} {d : Draft}, (∀ l ∈ ls, ∀ e, l.Ready e) → Takes d ls
  | [], _, _ => .nil
  | l :: ls, d, h => .cons (h l (by simp) d) (.free fun x hx => h x (by simp [hx]))

theorem takes_append {a b : List Load} {d : Draft} : Takes d (a ++ b) ↔ Takes d a ∧ Takes (a.foldl Load.add d) b := by
  refine ⟨?_,fun h => h.1.append h.2⟩
  induction a generalizing d with
  | nil => exact fun h => ⟨.nil,h⟩
  | cons l a ih => exact fun | .cons ready rest => ⟨.cons ready (ih rest).1,(ih rest).2⟩

theorem takes_cons {l : Load} {ls : List Load} {d : Draft} : Takes d (l :: ls) ↔ l.Ready d ∧ Takes (l.add d) ls :=
  ⟨fun | .cons ready rest => ⟨ready,rest⟩,fun h => .cons h.1 h.2⟩

theorem takes_nil {d : Draft} : Takes d [] ↔ True := ⟨fun _ => trivial,fun _ => .nil⟩

theorem put_is (d : Draft) (t : Table) : put d t = { d with view.tables := d.view.tables ++ (kept t).toList.toArray } := by
  unfold put kept Draft.table
  split <;> simp

theorem segments_fold : ∀ (l : List (Segment × List Row)) (d : Draft), (l.map fun s => Load.segment s.1 s.2).foldl Load.add d =
    { d with view.segments := d.view.segments ++ (l.map (·.1.view)).toArray, view.sections := d.view.sections ++ (l.flatMap fun s => s.2.map Row.view).toArray }
  | [], d => by simp
  | s :: l, d => by
    rw [List.map_cons,List.foldl_cons,segments_fold l]
    simp [Load.add]

theorem libraries_fold : ∀ (l : List Wanted) (d : Draft), (l.map fun y => Load.library y.loading y.name y.current y.compatibility).foldl Load.add d =
    { d with view.dependencies := d.view.dependencies ++ (l.map fun y => (⟨Image.letters y.name,y.loading,y.current,y.compatibility⟩ : Dependency)).toArray }
  | [], d => by simp
  | y :: l, d => by
    rw [List.map_cons,List.foldl_cons,libraries_fold l]
    simp [Load.add]

theorem runpaths_fold : ∀ (l : List (List UInt8)) (d : Draft), (l.map Load.runpath).foldl Load.add d =
    { d with view.runpaths := d.view.runpaths ++ l.map Image.letters }
  | [], d => by simp
  | y :: l, d => by
    rw [List.map_cons,List.foldl_cons,runpaths_fold l]
    simp [Load.add]

namespace Commands
variable (c : Commands)

/-- Where the reader is to look for symbols, fixups and exports. -/
def sources : Sources :=
  let s : Sources := {
    symtab := some c.symbols
    dysymtab := some #[c.kinds.1.1,c.kinds.1.2,c.kinds.2.1.1,c.kinds.2.1.2,c.kinds.2.2.1.1,c.kinds.2.2.1.2,0,0,0,0,0,0,
      c.kinds.2.2.2.1,c.kinds.2.2.2.2,0,0,0,0] }
  match c.fixups with
  | .inl (a,b) => { s with chains := kept ⟨"chained fixups",a.1,a.2⟩, exports := kept ⟨"exports",b.1,b.2⟩ }
  | .inr [a,b,w,l,e] => { s with rebase := kept ⟨"rebase",a.1,a.2⟩, bind := kept ⟨"bind",b.1,b.2⟩, weak := kept ⟨"weak bind",w.1,w.2⟩,
                                 lazy := kept ⟨"lazy bind",l.1,l.2⟩, exports := kept ⟨"exports",e.1,e.2⟩ }
  | .inr _ => s

def view (arch : Arch) : View := { (default : View) with
  arch, kind := c.kind, flags := c.flags, headers := 32+(Loads.bytes c.loads).length
  platforms := [c.target]
  install := c.install.map fun x => ⟨Image.letters x.1,.regular,x.2.1,x.2.2⟩
  loader := c.main.map fun _ => "/usr/lib/dyld"
  uuid := some (Tables.file c.uuid)
  entry := c.main.map fun m => .main m.1 m.2
  segments := (c.segments.map (·.1.view)).toArray
  sections := (c.segments.flatMap fun s => s.2.map Row.view).toArray
  dependencies := (c.libraries.map fun y => (⟨Image.letters y.name,y.loading,y.current,y.compatibility⟩ : Dependency)).toArray
  runpaths := c.runpaths.map Image.letters
  tables := (c.tables.flatMap fun t => (kept t).toList).toArray }

theorem shape (g : c.Good) : (∃ a b, c.fixups = .inl (a,b)) ∨ ∃ a b w l e, c.fixups = .inr [a,b,w,l,e] := by
  have fix := g.fixups
  revert fix
  cases c.fixups with
  | inl x => intro _; exact .inl ⟨x.1,x.2,rfl⟩
  | inr l => match l with
    | [a,b,w,l,e] => intro _; exact .inr ⟨a,b,w,l,e,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _ :: _ :: _ :: _ :: _ :: _ :: _ => intro h; simp at h

theorem dyld_name : Image.letters "/usr/lib/dyld".toByteArray.data.toList = "/usr/lib/dyld" := by decide

private theorem blank : (default : View).platforms = [] ∧ (default : View).install = none ∧ (default : View).loader = none ∧ (default : View).uuid = none ∧
    (default : View).entry = none ∧ (default : View).segments = #[] ∧ (default : View).sections = #[] ∧ (default : View).dependencies = #[] ∧
    (default : View).runpaths = [] ∧ (default : View).tables = #[] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fold (g : c.Good) (arch : Arch) : c.loads.foldl Load.add (start ⟨c.cpu,c.subtype,c.kind,c.flags⟩ arch c.loads) = ⟨c.view arch,c.sources⟩ := by
  have plat := g.platform.2
  have shape := c.shape g
  unfold view sources start tables target
  generalize 32+(Loads.bytes c.loads).length = n
  unfold loads fixupLoads libraryLoads
  revert plat
  cases c.platform <;> intro plat <;> first | (simp at plat; done) | skip
  all_goals
    rcases shape with ⟨a,b,e⟩ | ⟨a,b,w,l,x,e⟩ <;> rw [e] <;> cases c.main <;> cases c.install <;> cases c.signature <;>
      simp [segments_fold,libraries_fold,runpaths_fold,Load.add,put_is,dyld_name,tableName,blank]

theorem takes (g : c.Good) (arch : Arch) : Takes (start ⟨c.cpu,c.subtype,c.kind,c.flags⟩ arch c.loads) c.loads := by
  have segments : ∀ d, Takes d (c.segments.map fun s => .segment s.1 s.2) := fun d => .free fun l hl e => by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    exact g.segments s hs
  have libraries : ∀ d, Takes d (c.libraries.map fun y => .library y.loading y.name y.current y.compatibility) := fun d => .free fun l hl e => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
    exact g.libraries y hy
  have runpaths : ∀ d, Takes d (c.runpaths.map .runpath) := fun d => .free fun l hl e => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact g.runpaths x hx
  have fix := g.fixups
  have symbols := g.symbols
  have kinds := g.kinds
  have install := g.install
  have starts := g.starts
  have data := g.data
  have uuid := g.uuid
  have plat := g.platform
  have main := g.main
  have signature := g.signature
  have dyld : Clean "/usr/lib/dyld".toByteArray.data.toList := ⟨by decide,by decide⟩
  unfold start
  generalize 32+(Loads.bytes c.loads).length = n
  unfold loads fixupLoads libraryLoads
  revert plat
  cases c.platform <;> intro plat <;> first | (simp at plat; done) | skip
  all_goals
    rcases c.shape g with ⟨a,b,e⟩ | ⟨a,b,w,l,x,e⟩ <;> rw [e] at fix ⊢ <;> revert main install signature <;> cases c.main <;> cases c.install <;>
      cases c.signature <;> intro main install signature <;>
      simp_all [takes_append,takes_cons,takes_nil,segments_fold,libraries_fold,runpaths_fold,Load.add,put_is,blank,Load.Ready,Free,Small.cons,Small.nil,kept]

/-- **What the reader finds in the header and the load commands.** -/
theorem read_view (g : c.Good) {arch : Arch} (arch_ : imageArch c.cpu c.subtype = some arch) {b : ByteArray} (h : Holds b 0 c.bytes) :
    header b = .ok (Entered ⟨c.view arch,c.sources⟩) := by
  rw [← c.fold g arch]
  exact header_read h g.machine.1 g.long arch_ g.machine.2 (c.takes g arch)

end Commands
end MachoLink.Loads
