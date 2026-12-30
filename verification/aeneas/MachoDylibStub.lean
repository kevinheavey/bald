import MachoDylibRead
import TbdReach
import RustText
import MachoLinkBaldStubFile

/-! **From a stub to the driver's record of a dylib.** `record` copies what the reader of text stubs found, and marks the libraries of the file that the first one passes on. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ControlFlow bald_macho_dylib
open MachoLink.Bald
namespace MachoDylibStub
open ParseRun TbdReach
open LinkBytes (bytes)
variable {σ : Type} [Foreign σ] [Calls σ]

def texts (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : List String := v.val.map fun x => CoreLink.spell (bytes x.val)

/-- What the reader found, as in TbdRead. -/
def file (stub : bald_macho_tbd_lines.Stub) : Stub.File where
  exports := texts stub.lists.exports
  weak := texts stub.lists.weak_exports
  threads := texts stub.lists.thread_local_exports
  reexports := stub.lists.reexported.val.map CoreLink.named
  libraries := stub.libraries.val.map fun l => ⟨CoreLink.named l.install_name,l.current_version.val,l.compatibility_version.val,l.exports.val,l.weak_exports.val,l.thread_local_exports.val,l.reexported.val,l.clients⟩
  clients := stub.clients.val.map CoreLink.named
  umbrella := stub.umbrella.map CoreLink.named

def slot (names : List String) (r : core.ops.range.Range Std.Usize) : List String := Stub.part names r.start.val r.«end».val

/-- The driver's record. The names of the first library come before those of the others. -/
def taken (d : MachoDylib) : Stub.Record where
  installName := CoreLink.named d.install_name
  current := d.current_version.val
  compatibility := d.compatibility_version.val
  exports := Stub.part (texts d.exports) 0 ((d.inlined.val[0]?.map (·.exports.start.val)).getD (texts d.exports).length)
  weak := Stub.part (texts d.weak_exports) 0 ((d.inlined.val[0]?.map (·.weak_exports.start.val)).getD (texts d.weak_exports).length)
  threads := Stub.part (texts d.thread_local_exports) 0 ((d.inlined.val[0]?.map (·.thread_local_exports.start.val)).getD (texts d.thread_local_exports).length)
  clients := d.allowable_clients.val.map CoreLink.named
  umbrella := d.parent_umbrella.map CoreLink.named
  inner := d.inlined.val.map fun i => ⟨CoreLink.named i.install_name,i.current_version.val,i.compatibility_version.val,
    slot (texts d.exports) i.exports,slot (texts d.weak_exports) i.weak_exports,slot (texts d.thread_local_exports) i.thread_local_exports,i.allowable_clients,i.reexported⟩
  outside := d.reexported.val.map CoreLink.named

/-- Where the names of library `i` start, or the end of the list. -/
def edge (libs : List bald_macho_tbd_lines.Library) (g : bald_macho_tbd_lines.Library → Std.Usize) (len i : Nat) : Nat := (libs[i]?.map fun l => (g l).val).getD len

/-- What is made of the library `l`, whose successor would be number `i`. -/
structure Child (stub : bald_macho_tbd_lines.Stub) (i : Nat) (l : bald_macho_tbd_lines.Library) (c : Inlined) : Prop where
  name_ : c.install_name = l.install_name
  current : c.current_version = l.current_version
  compatibility : c.compatibility_version = l.compatibility_version
  limited : c.allowable_clients = l.clients
  passed : c.reexported = false
  exports : c.exports.start = l.exports ∧ c.exports.«end».val = edge stub.libraries.val (·.exports) stub.lists.exports.val.length i
  weak : c.weak_exports.start = l.weak_exports ∧ c.weak_exports.«end».val = edge stub.libraries.val (·.weak_exports) stub.lists.weak_exports.val.length i
  threads : c.thread_local_exports.start = l.thread_local_exports ∧ c.thread_local_exports.«end».val = edge stub.libraries.val (·.thread_local_exports) stub.lists.thread_local_exports.val.length i

theorem got {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {o} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref v) i = ok o) : o = v.val[i.val]? := by
  rw [← same h]
  show (alloc.vec.Vec.deref v).val[i.val]? = _
  simp [alloc.vec.Vec.deref]

theorem ends_ok {e w t : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {r : alloc.vec.Vec String} {libs : List bald_macho_tbd_lines.Library} {i : Nat} {a b c d}
    (h : yaml.record.closure.Insts.CoreOpsFunctionFnTupleOptionShared4LibraryTupleUsizeUsizeUsizeUsize.call (e,w,t,r) libs[i]? = ok (a,b,c,d)) :
    a.val = edge libs (·.exports) e.val.length i ∧ b.val = edge libs (·.weak_exports) w.val.length i ∧ c.val = edge libs (·.thread_local_exports) t.val.length i ∧ d.val = edge libs (·.reexported) r.val.length i := by
  unfold yaml.record.closure.Insts.CoreOpsFunctionFnTupleOptionShared4LibraryTupleUsizeUsizeUsizeUsize.call at h
  unfold edge
  cases x : libs[i]? with
  | none => rw [x] at h; cases same h; simp [alloc.vec.Vec.len]
  | some l => rw [x] at h; cases same h; simp

/-- What the loop has after the libraries before `index`. -/
structure Copied (stub : bald_macho_tbd_lines.Stub) (own : Nat) (children : List Inlined) (edges : List (core.ops.range.Range Std.Usize)) (n : Nat) : Prop where
  count : children.length = n ∧ edges.length = n
  child : ∀ (i : Nat) c, children[i]? = some c → ∃ l, stub.libraries.val[i+1]? = some l ∧ Child stub (i+2) l c
  range : ∀ (i : Nat) r, edges[i]? = some r → ∃ l, stub.libraries.val[i+1]? = some l ∧
    r.start.val+own = l.reexported.val ∧ r.«end».val+own = edge stub.libraries.val (·.reexported) stub.lists.reexported.val.length (i+2)

theorem loop_ok {stub : bald_macho_tbd_lines.Stub} {own : Std.Usize} (starts : ∀ (i : Nat) l, 1 ≤ i → stub.libraries.val[i]? = some l → own.val ≤ l.reexported.val) (inside : own.val ≤ stub.lists.reexported.val.length)
    {children edges children' edges'} (none_ : children.val = [] ∧ edges.val = []) (some_ : 0 < stub.libraries.val.length)
    (h : yaml.record_loop stub.libraries stub.lists.exports stub.lists.weak_exports stub.lists.thread_local_exports stub.lists.reexported own children edges 1#usize = ok (children',edges')) :
    Copied stub own.val children'.val edges'.val (stub.libraries.val.length-1) := by
  unfold yaml.record_loop at h
  refine PartialLoop.returns_any (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ stub.libraries.val.length ∧ Copied stub own.val x.1.val x.2.1.val (x.2.2.val-1))
    (fun (x : alloc.vec.Vec Inlined × alloc.vec.Vec (core.ops.range.Range Std.Usize)) => Copied stub own.val x.1.val x.2.val (stub.libraries.val.length-1)) ?_ ?_ h
  rotate_left
  · exact ⟨by simp,by simp; omega,⟨by simp [none_],by simp [none_],by simp [none_]⟩⟩
  rintro ⟨cs,es,index⟩ out ⟨low,high,inv⟩ b
  simp only at low high inv
  unfold yaml.record_loop.body at b
  peel b with o ho
  obtain rfl := got ho
  cases x : stub.libraries.val[index.val]? with
  | none =>
    simp only [x] at b
    cases same b
    have := List.getElem?_eq_none_iff.mp x
    rw [show stub.libraries.val.length = index.val by omega]
    exact inv
  | some l =>
    simp only [x] at b
    have lt := (List.getElem?_eq_some_iff.mp x).1
    peel b with next hn
    have next_ : next.val = index.val+1 := by
      have := stub.libraries.property
      obtain ⟨z,z1,z2,z3⟩ := RustText.adds index 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; scalar_tac)
      obtain rfl : z = next := by simpa [z1,show Std.Usize.wrapping_add index 1#usize = z from z2,lift] using hn
      exact z3
    peel b with o1 h1
    obtain rfl := got h1
    peel b with y hy
    obtain ⟨a1,a2,a3,a4⟩ := y
    obtain ⟨v1,v2,v3,v4⟩ := ends_ok hy
    peel b with i1 h2
    peel b with i2 h3
    peel b with es1 h4
    peel b with nm h5
    peel b with cs1 h6
    cases same b
    rw [next_] at v1 v2 v3 v4
    have low4 : own.val ≤ a4.val := by
      rw [v4]; unfold edge
      cases y : stub.libraries.val[index.val+1]? with
      | none => exact inside
      | some l' => exact starts _ l' (by omega) y
    have i1_ : i1.val = l.reexported.val-own.val := by
      obtain ⟨z,z1,z2,z3⟩ := RustText.subs l.reexported own (starts _ l low x)
      obtain rfl : z = i1 := by simpa [z1,show Std.Usize.wrapping_sub l.reexported own = z from z2,lift] using h2
      exact z3
    have i2_ : i2.val = a4.val-own.val := by
      obtain ⟨z,z1,z2,z3⟩ := RustText.subs a4 own low4
      obtain rfl : z = i2 := by simpa [z1,show Std.Usize.wrapping_sub a4 own = z from z2,lift] using h3
      exact z3
    have name_ : nm = l.install_name := by
      exact (same h5).symm
    have es_ := PartialLoop.pushed _ h4
    have cs_ := PartialLoop.pushed _ h6
    refine ⟨(by rw [next_]; omega : 1 ≤ next.val),(by rw [next_]; omega : next.val ≤ _),?_⟩
    show Copied stub own.val cs1.val es1.val (next.val-1)
    rw [next_,show index.val+1-1 = index.val-1+1 by omega]
    refine ⟨by rw [es_,cs_]; simp [inv.count],fun i c m => ?_,fun i r m => ?_⟩
    · rw [cs_] at m
      rcases Nat.lt_or_ge i cs.val.length with lt | ge
      · rw [List.getElem?_append_left lt] at m; exact inv.child i c m
      · rw [List.getElem?_append_right ge] at m
        obtain ⟨z,m⟩ := List.getElem?_eq_some_iff.mp m
        have i_ : i+1 = index.val := by have := inv.count.1; simp at z; omega
        simp only [List.getElem_singleton] at m
        subst m
        rw [show i+2 = index.val+1 by omega,i_]
        exact ⟨l,x,name_,rfl,rfl,rfl,rfl,⟨rfl,v1⟩,⟨rfl,v2⟩,⟨rfl,v3⟩⟩
    · rw [es_] at m
      rcases Nat.lt_or_ge i es.val.length with lt | ge
      · rw [List.getElem?_append_left lt] at m; exact inv.range i r m
      · rw [List.getElem?_append_right ge] at m
        obtain ⟨z,m⟩ := List.getElem?_eq_some_iff.mp m
        have i_ : i+1 = index.val := by have := inv.count.2; simp at z; omega
        simp only [List.getElem_singleton] at m
        subst m
        rw [show i+2 = index.val+1 by omega,i_]
        exact ⟨l,x,by rw [i1_]; have := starts _ l low x; omega,by rw [← v4,i2_]; omega⟩

/-! Which libraries are passed on -/

open MachoLink (Library)

/-- The walk over Bald's names and the Lean linker's find the same ones. -/
structure Alike (root : String) (spec : String → Option Nat) (next : Nat → List String) (first : List String) (l : Library) (others : List Library) : Prop where
  root : CoreLink.named root = l.installName
  spec : ∀ x, spec x = others.findIdx? (·.installName == CoreLink.named x)
  first : ∀ y, y ∈ first.map CoreLink.named ↔ y ∈ l.reexports
  next : ∀ (i : Nat) o, others[i]? = some o → ∀ y, y ∈ (next i).map CoreLink.named ↔ y ∈ o.reexports

theorem found_at {others : List Library} {y : String} {i : Nat} (h : others.findIdx? (·.installName == y) = some i) : ∃ o, others[i]? = some o ∧ others.find? (·.installName == y) = some o := by
  induction others generalizing i with
  | nil => cases h
  | cons o others ih =>
    rw [List.findIdx?_cons] at h
    rw [List.find?_cons]
    cases c : o.installName == y with
    | true => rw [c] at h; cases h; exact ⟨o,rfl,rfl⟩
    | false =>
      rw [c] at h
      obtain ⟨j,h1,h2⟩ := Option.map_eq_some_iff.mp h
      subst h2
      obtain ⟨o',a,b⟩ := ih h1
      exact ⟨o',by simpa using a,b⟩

theorem found_none {others : List Library} {y : String} (h : others.findIdx? (·.installName == y) = none) : others.find? (·.installName == y) = none := by
  rw [List.findIdx?_eq_none_iff] at h
  rw [List.find?_eq_none]
  intro x m; rw [h x m]; simp

theorem Alike.to {root spec next first l others} (a : Alike root spec next first l others) {x : String} (h : Named root spec next first x) : Stub.Passed l others (CoreLink.named x) := by
  induction h with
  | first m => exact .first ((a.first _).mp (List.mem_map_of_mem m))
  | @more x y i _ ne f m ih =>
    rw [a.spec] at f
    obtain ⟨o,h1,h2⟩ := found_at f
    exact .more ih (fun e => ne (Stub.named_inj (e.trans a.root.symm))) h2 ((a.next i o h1 _).mp (List.mem_map_of_mem m))

theorem Alike.back {root spec next first l others} (a : Alike root spec next first l others) {y : String} (h : Stub.Passed l others y) : ∃ x, CoreLink.named x = y ∧ Named root spec next first x := by
  induction h with
  | first m =>
    obtain ⟨x,m,e⟩ := List.mem_map.mp ((a.first _).mpr m)
    exact ⟨x,e,.first m⟩
  | @more x y o _ ne f m ih =>
    obtain ⟨y',rfl,ih⟩ := ih
    cases g : others.findIdx? (·.installName == CoreLink.named y') with
    | none => rw [found_none g] at f; cases f
    | some i =>
      obtain ⟨o',h1,h2⟩ := found_at g
      rw [h2] at f; cases f
      obtain ⟨x',m,e⟩ := List.mem_map.mp ((a.next i _ h1 _).mpr m)
      exact ⟨x',e,.more ih (fun e => ne (by rw [e]; exact a.root)) ((a.spec _).trans g) m⟩

theorem Alike.iff {root spec next first l others} (a : Alike root spec next first l others) {x : String} : Named root spec next first x ↔ Stub.Passed l others (CoreLink.named x) :=
  ⟨a.to,fun h => by obtain ⟨y,e,h⟩ := a.back h; exact Stub.named_inj e ▸ h⟩

/-- Bald's driver marks the libraries of the file that are passed on. -/
theorem mark_ok {kept : alloc.vec.Vec Std.Usize} {cs v : alloc.vec.Vec Inlined} (h : reexports.resolve_loop kept cs = ok v) :
    v.val.length = cs.val.length ∧ ∀ (i : Nat) c, cs.val[i]? = some c → v.val[i]? = some { c with reexported := c.reexported || (kept.val.map (·.val)).contains i } := by
  unfold reexports.resolve_loop at h
  refine PartialLoop.returns_any (fun (x : alloc.vec.into_iter.IntoIter Std.Usize × alloc.vec.Vec Inlined) => ∃ gone, kept.val = gone++alloc.vec.Vec.val x.1 ∧ x.2.val.length = cs.val.length ∧
      ∀ (i : Nat) c, cs.val[i]? = some c → x.2.val[i]? = some { c with reexported := c.reexported || (gone.map (·.val)).contains i })
    (fun (v : alloc.vec.Vec Inlined) => v.val.length = cs.val.length ∧ ∀ (i : Nat) c, cs.val[i]? = some c → v.val[i]? = some { c with reexported := c.reexported || (kept.val.map (·.val)).contains i })
    ?_ ⟨[],rfl,rfl,fun i c m => by simpa using m⟩ h
  rintro ⟨it,w⟩ out ⟨gone,e,len,inv⟩ b
  simp only at e len inv
  unfold reexports.resolve_loop.body at b
  two b with o it1 hn
  unfold alloc.vec.into_iter.IteratorIntoIter.next at hn
  split at hn
  · rename_i none_
    cases same hn
    cases same b
    rw [none_,List.append_nil] at e
    rw [e]; exact ⟨len,inv⟩
  · rename_i k rest some_
    cases same hn
    two b with c put hc
    cases same b
    obtain ⟨g1,g2⟩ := PartialLoop.got_mut _ hc
    simp only at g1 g2
    refine ⟨gone++[k],by rw [e]; exact (congrArg (gone++·) some_).trans (by simp [alloc.vec.Vec.from_val]),by rw [g2,List.length_set]; exact len,fun i c' m => ?_⟩
    rw [g2]
    have at_ := inv i c' m
    by_cases same_ : k.val = i
    · subst same_
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1]
      rw [g1] at at_
      cases at_
      simp
    · rw [List.getElem?_set_ne same_,at_]
      have : ((gone++[k]).map (·.val)).contains i = (gone.map (·.val)).contains i := by
        rw [Bool.eq_iff_iff]
        simp only [List.contains_iff_mem,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton]
        exact ⟨fun h => h.resolve_right fun e => same_ e.symm,.inl⟩
      rw [this]

theorem other_ok {v w : alloc.vec.Vec String} {name_ : String} (h : alloc.vec.Vec.retain reexports.resolve.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4StringBool v name_ = ok w) :
    ∀ x, x ∈ w.val ↔ x ∈ v.val ∧ x ≠ name_ := by
  rw [alloc.vec.Vec.retain_filter _ v name_ (fun x => decide (x ≠ name_)) (fun x => by
    unfold reexports.resolve.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4StringBool
    simp only [reexports.resolve.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4StringBool.call_mut,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,alloc.string.String.Insts.CoreCmpPartialEqString.eq,Std.bind_ok,bind_tc_ok]
    simp)] at h
  rw [← same h]
  intro x
  simp [List.mem_filter]

theorem finds_ok {cs : alloc.vec.Vec Inlined} {others : List Library} (names : cs.val.map (fun c => CoreLink.named c.install_name) = others.map (·.installName)) {n : String} {s : Str} {o}
    (hn : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref n = ok s) (h : reexports.resolve.closure.Insts.CoreOpsFunctionFnTupleShared4StrOptionUsize.call cs s = ok o) :
    o.map (·.val) = others.findIdx? (·.installName == CoreLink.named n) := by
  have t := alloc.string.String.bytes_of_borrow hn
  unfold reexports.resolve.closure.Insts.CoreOpsFunctionFnTupleShared4StrOptionUsize.call at h
  peel h with it hi
  two h with o1 it1 hp
  cases same h
  cases same hi
  have same_ : (fun c : Inlined => decide (alloc.string.String.bytes c.install_name = s.val)) = fun c => CoreLink.named c.install_name == CoreLink.named n := by
    funext c
    rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq,← t]
    exact ⟨fun h => by rw [RustText.bytes_inj h],fun h => by rw [Stub.named_inj h]⟩
  rw [core.slice.iter.IteratorSliceIter.position_eq _ s (fun c => decide (alloc.string.String.bytes c.install_name = s.val)) (fun x => by
    simp [reexports.resolve.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5InlinedBool,reexports.resolve.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5InlinedBool.call_mut,
      alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq]),same_] at hp
  have val_ : (alloc.vec.Vec.deref cs).val = cs.val := by simp [alloc.vec.Vec.deref]
  have move : others.findIdx? (·.installName == CoreLink.named n) = cs.val.findIdx? (fun c => CoreLink.named c.install_name == CoreLink.named n) := by
    have a := List.findIdx?_map (f := fun c : Inlined => CoreLink.named c.install_name) (l := cs.val) (p := (· == CoreLink.named n))
    have b := List.findIdx?_map (f := fun o : Library => o.installName) (l := others) (p := (· == CoreLink.named n))
    rw [names] at a
    exact b.symm.trans a
  rw [move,List.findIdx?_eq_guard_findIdx_lt]
  simp only [val_] at hp
  split at hp
  · rename_i lt
    cases same hp
    simp [Option.guard,lt]
  · rename_i no
    cases same hp
    simp [Option.guard,no]

/-- Which libraries `resolve` marks, and which names it leaves. -/
structure Resolved (d d' : MachoDylib) (l : Library) (others : List Library) : Prop where
  rest : d' = { d with inlined := d'.inlined, reexported := d'.reexported }
  count : d'.inlined.val.length = d.inlined.val.length
  marked : ∀ (i : Nat) c, d.inlined.val[i]? = some c → ∃ b, d'.inlined.val[i]? = some { c with reexported := b } ∧
    (b = true ↔ ∃ x, Stub.Passed l others x ∧ x ≠ l.installName ∧ others.findIdx? (·.installName == x) = some i)
  outside : ∀ x, x ∈ d'.reexported.val.map CoreLink.named ↔ Stub.Passed l others x ∧ x ≠ l.installName ∧ ∀ o ∈ others, o.installName ≠ x

theorem resolve_ok {d d' : MachoDylib} {es es' : Slice String} {rs : Slice (core.ops.range.Range Std.Usize)} (h : reexports.resolve d es rs = ok (d',es')) {l : Library} {others : List Library}
    (root : CoreLink.named d.install_name = l.installName) (names : d.inlined.val.map (fun c => CoreLink.named c.install_name) = others.map (·.installName))
    (first : ∀ y, y ∈ d.reexported.val.map CoreLink.named ↔ y ∈ l.reexports) (next : ∀ (i : Nat) o, others[i]? = some o → ∀ y, y ∈ (passes es.val rs.val i).map CoreLink.named ↔ y ∈ o.reexports)
    (apart : Apart rs.val) (new : ∀ c ∈ d.inlined.val, c.reexported = false) : Resolved d d' l others := by
  have same_name {x : String} : x ≠ d.install_name ↔ CoreLink.named x ≠ l.installName := by
    rw [← root]; exact ⟨fun ne e => ne (Stub.named_inj e),fun ne e => ne (by rw [e])⟩
  unfold reexports.resolve at h
  peel h with b hb
  have b_ : b = decide (d.inlined.val.length = 0) := (same hb).symm
  subst b_
  rcases tested h with ⟨c,h⟩ | ⟨c,h⟩
  · have none_ : d.inlined.val = [] := List.eq_nil_of_length_eq_zero (by simpa using c)
    rw [none_] at names
    have none2 : others = [] := by simpa using names.symm
    subst none2
    peel h with w hw
    cases same h
    have w_ := other_ok hw
    refine ⟨rfl,rfl,fun i c m => by rw [none_] at m; simp at m,fun y => ?_⟩
    have direct : Stub.Passed l [] y ↔ y ∈ l.reexports := ⟨fun h => by cases h with | first m => exact m | more _ _ f => simp at f,.first⟩
    rw [direct,← first]
    constructor
    · intro m
      obtain ⟨x,m0,rfl⟩ := List.mem_map.mp m
      obtain ⟨m1,ne⟩ := (w_ x).mp m0
      exact ⟨List.mem_map_of_mem m1,same_name.mp ne,by simp⟩
    · rintro ⟨m,ne,_⟩
      obtain ⟨x,m0,rfl⟩ := List.mem_map.mp m
      exact List.mem_map_of_mem ((w_ x).mpr ⟨m0,same_name.mpr ne⟩)
  · two h with pending gone ht
    peel h with s hs
    peel h with y hr
    obtain ⟨⟨kept,external⟩,es1⟩ := y
    peel h with it hi
    cases same hi
    peel h with v hv
    peel h with w hw
    cases same h
    have pending_ : pending = d.reexported := by
      unfold core.mem.take at ht
      peel ht with e he
      cases same ht; rfl
    subst pending_
    obtain ⟨r1,r2,_,_⟩ := reach_ok (spec := fun n => others.findIdx? (·.installName == CoreLink.named n)) (alloc.string.String.bytes_of_borrow hs) (fun n s o => finds_ok names) apart hr
    have alike : Alike d.install_name (fun n => others.findIdx? (·.installName == CoreLink.named n)) (passes es.val rs.val) d.reexported.val l others := ⟨root,fun _ => rfl,first,next⟩
    have w_ := other_ok hw
    obtain ⟨m1,m2⟩ := mark_ok hv
    refine ⟨rfl,m1,fun i c m => ⟨_,m2 i c m,?_⟩,fun y => ?_⟩
    · rw [new c (List.mem_of_getElem? m),Bool.false_or,List.contains_iff_mem,r1]
      constructor
      · rintro ⟨x,n,ne,f⟩; exact ⟨_,alike.to n,same_name.mp ne,f⟩
      · rintro ⟨y,n,ne,f⟩
        obtain ⟨x,rfl,n1⟩ := alike.back n
        exact ⟨x,n1,same_name.mpr ne,f⟩
    · have no {x : String} : others.findIdx? (·.installName == CoreLink.named x) = none ↔ ∀ o ∈ others, o.installName ≠ CoreLink.named x := by
        rw [List.findIdx?_eq_none_iff]; simp
      constructor
      · intro m
        obtain ⟨x,m0,rfl⟩ := List.mem_map.mp m
        obtain ⟨m1,ne⟩ := (w_ x).mp m0
        obtain ⟨n,_,f⟩ := (r2 x).mp m1
        exact ⟨alike.to n,same_name.mp ne,no.mp f⟩
      · rintro ⟨n,ne,f⟩
        obtain ⟨x,rfl,n1⟩ := alike.back n
        exact List.mem_map_of_mem ((w_ x).mpr ⟨(r2 x).mpr ⟨n1,same_name.mpr ne,no.mpr f⟩,same_name.mpr ne⟩)

theorem edge_file {stub : bald_macho_tbd_lines.Stub} {g : bald_macho_tbd_lines.Library → Std.Usize} {f : Stub.Place → Nat} (e : ∀ l, f ⟨CoreLink.named l.install_name,l.current_version.val,l.compatibility_version.val,l.exports.val,l.weak_exports.val,l.thread_local_exports.val,l.reexported.val,l.clients⟩ = (g l).val) (len i : Nat) :
    edge stub.libraries.val g len i = ((file stub).libraries[i]?.map f).getD len := by
  unfold edge file
  rw [List.getElem?_map,Option.map_map]
  congr 2
  funext l; exact (e l).symm

/-- **The driver's record of a stub says what the libraries of the file do**, if the reader's record does. -/
theorem record_ok {stub : bald_macho_tbd_lines.Stub} {d : MachoDylib} (h : yaml.record stub = ok d) {asked : String → Bool} {l : Library} {others : List Library}
    (is : Stub.SameFile asked (file stub) (l::others)) : (taken d).Means asked l others := by
  have count : stub.libraries.val.length = others.length+1 := by simpa [file] using is.count
  have place (i : Nat) (p : bald_macho_tbd_lines.Library) (h : stub.libraries.val[i]? = some p) : (file stub).libraries[i]? = some ⟨CoreLink.named p.install_name,p.current_version.val,p.compatibility_version.val,p.exports.val,p.weak_exports.val,p.thread_local_exports.val,p.reexported.val,p.clients⟩ := by
    unfold file; rw [List.getElem?_map,h]; rfl
  obtain ⟨main,main_⟩ : ∃ p, stub.libraries.val[0]? = some p := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have same0 := is.libraries 0 _ l (place 0 main main_) rfl
  obtain ⟨z1,z2,z3,z4⟩ := is.start _ (by rw [List.head?_eq_getElem?]; exact place 0 main main_)
  unfold yaml.record at h
  peel h with o ho
  obtain rfl := got ho
  peel h with y hy
  obtain ⟨_,_,_,own⟩ := y
  obtain ⟨_,_,_,own_⟩ := ends_ok (i := 1) hy
  peel h with n1 _x
  two h with children edges hl
  peel h with it hi
  cases same hi
  two h with o1 it1 hn
  have o1_ : o1 = some main := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next at hn
    split at hn
    · rename_i e
      have e : stub.libraries.val = [] := e
      rw [e] at main_; simp at main_
    · rename_i a t e
      have e : stub.libraries.val = a::t := e
      rw [e] at main_
      cases same hn; exact main_
  subst o1_
  peel h with root hr
  obtain rfl : main = root := same hr
  two h with external own_names hs
  peel h with md hm
  two h with s1 put hd
  two h with d1 es' hv
  cases same h
  -- What the pieces are.
  have file_ {g : bald_macho_tbd_lines.Library → Std.Usize} {f : Stub.Place → Nat} (e : ∀ l, f ⟨CoreLink.named l.install_name,l.current_version.val,l.compatibility_version.val,l.exports.val,l.weak_exports.val,l.thread_local_exports.val,l.reexported.val,l.clients⟩ = (g l).val) := edge_file (stub := stub) e
  have inside : own.val ≤ stub.lists.reexported.val.length := by
    rw [own_]; unfold edge
    cases x : stub.libraries.val[1]? with
    | none => exact Nat.le_refl _
    | some p => simpa [file] using is.inside _ (List.mem_of_getElem? (place 1 p x))
  have starts : ∀ (i : Nat) p, 1 ≤ i → stub.libraries.val[i]? = some p → own.val ≤ p.reexported.val := by
    intro i p le m
    have lt := (List.getElem?_eq_some_iff.mp m).1
    have one : stub.libraries.val[1]? = some stub.libraries.val[1] := List.getElem?_eq_getElem (by omega)
    rw [own_]; unfold edge; rw [one]
    exact is.order 1 i _ _ le (place 1 _ one) (place i p m)
  have copied := loop_ok starts inside ⟨rfl,rfl⟩ (by omega) hl
  rw [count,Nat.add_sub_cancel] at copied
  have split_ : external.val = stub.lists.reexported.val.drop own.val ∧ own_names.val = stub.lists.reexported.val.take own.val := by
    unfold alloc.vec.Vec.split_off at hs
    rw [dite_eq_left inside] at hs
    cases same hs; exact ⟨alloc.vec.Vec.from_val _ _,alloc.vec.Vec.from_val _ _⟩
  have s1_ : s1.val = external.val := by
    unfold alloc.vec.Vec.deref_mut at hd
    cases same hd; rfl
  have rs_ : (alloc.vec.Vec.deref edges).val = edges.val := by simp [alloc.vec.Vec.deref]
  -- The library of a child, and the one that the Lean linker has.
  have both {i : Nat} {p o} (m : stub.libraries.val[i+1]? = some p) (h : others[i]? = some o) : Stub.SameLibrary asked (file stub) (i+1) _ o := is.libraries (i+1) _ o (place (i+1) p m) (by simpa using h)
  have child_at {i : Nat} {o} (h : others[i]? = some o) : ∃ c p, children.val[i]? = some c ∧ stub.libraries.val[i+1]? = some p ∧ Child stub (i+2) p c := by
    have lt : i < children.val.length := by rw [copied.count.1]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨p,a,b⟩ := copied.child i _ (List.getElem?_eq_getElem lt)
    exact ⟨_,p,List.getElem?_eq_getElem lt,a,b⟩
  have res := resolve_ok hv (l := l) (others := others) same0.name_ (by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map,List.getElem?_map]
    cases x : others[i]? with
    | none => rw [List.getElem?_eq_none_iff.mpr (by rw [copied.count.1]; exact List.getElem?_eq_none_iff.mp x)]; rfl
    | some o =>
      obtain ⟨c,p,a,m,b⟩ := child_at x
      rw [a]
      simp only [Option.map_some]
      rw [b.name_]; exact congrArg some (both m x).name_) (by
    intro y
    rw [← same0.reexports y]
    unfold Stub.File.owned
    rw [show (0:Nat)+1 = 1 from rfl,← edge_file (stub := stub) (g := (·.reexported)) (f := (·.reexports)) (fun _ => rfl)]
    simp only [show main.reexported.val = 0 from z4]
    unfold Stub.part
    rw [show (file stub).reexports = stub.lists.reexported.val.map CoreLink.named from rfl,List.length_map,← own_,split_.2,List.map_take]
    simp) (by
    intro i o m y
    obtain ⟨_,p,_,at_,_⟩ := child_at m
    rw [← (both at_ m).reexports y]
    have lt : i < edges.val.length := by rw [copied.count.2]; exact (List.getElem?_eq_some_iff.mp m).1
    obtain ⟨p',at2,e1,e2⟩ := copied.range i _ (List.getElem?_eq_getElem lt)
    rw [at_] at at2; cases at2
    unfold Stub.File.owned passes
    rw [rs_,List.getElem?_eq_getElem lt,← edge_file (stub := stub) (g := (·.reexported)) (f := (·.reexports)) (fun _ => rfl)]
    simp only
    rw [show (file stub).reexports = stub.lists.reexported.val.map CoreLink.named from rfl,List.length_map,show i+1+1 = i+2 from rfl,← e2,s1_,split_.1,← e1]
    unfold Stub.part
    rw [List.drop_drop,List.map_take,List.map_drop,Nat.add_sub_add_right,Nat.add_comm own.val]) (by
    rw [rs_]
    have order (i j : Nat) (r q : core.ops.range.Range Std.Usize) (lt : i < j) (h1 : edges.val[i]? = some r) (h2 : edges.val[j]? = some q) : r.«end».val ≤ q.start.val := by
      obtain ⟨p1,a1,_,b1⟩ := copied.range i r h1
      obtain ⟨p2,a2,b2,_⟩ := copied.range j q h2
      have lt2 := (List.getElem?_eq_some_iff.mp a2).1
      have there : stub.libraries.val[i+2]? = some stub.libraries.val[i+2] := List.getElem?_eq_getElem (by omega)
      have := is.order (i+2) (j+1) _ _ (by omega) (place _ _ there) (place _ _ a2)
      unfold edge at b1
      rw [there] at b1
      simp only [Option.map_some,Option.getD_some] at b1 this
      omega
    intro i j r q ne h1 h2 k k1 k2 ⟨k3,k4⟩
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := order i j r q lt h1 h2; omega
    · have := order j i q r lt h2 h1; omega) (by
    intro c m
    obtain ⟨i,m⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,_,b⟩ := copied.child i c m
    exact b.passed)
  -- The driver's children, with their marks.
  have inner_at {i : Nat} {o} (h : others[i]? = some o) : ∃ c p b, d.inlined.val[i]? = some { c with reexported := b } ∧ stub.libraries.val[i+1]? = some p ∧ Child stub (i+2) p c ∧
      (b = true ↔ ∃ x, Stub.Passed l others x ∧ x ≠ l.installName ∧ others.findIdx? (·.installName == x) = some i) := by
    obtain ⟨c,p,a,m,ch⟩ := child_at h
    obtain ⟨b,e,mark⟩ := res.marked i c a
    exact ⟨c,p,b,e,m,ch,mark⟩
  have len_ : d.inlined.val.length = others.length := res.count.trans copied.count.1
  have rest := res.rest
  have own_part {names : List String} {g : Inlined → core.ops.range.Range Std.Usize} {k : bald_macho_tbd_lines.Library → Std.Usize} {f : Stub.Place → Nat}
      (e : ∀ l, f ⟨CoreLink.named l.install_name,l.current_version.val,l.compatibility_version.val,l.exports.val,l.weak_exports.val,l.thread_local_exports.val,l.reexported.val,l.clients⟩ = (k l).val)
      (zero : (k main).val = 0) (at_ : ∀ i p c b, Child stub i p c → (g { c with reexported := b }).start = k p) :
      Stub.part names 0 ((d.inlined.val[0]?.map fun i => (g i).start.val).getD names.length) = (file stub).owned names f 0 ⟨CoreLink.named main.install_name,main.current_version.val,main.compatibility_version.val,main.exports.val,main.weak_exports.val,main.thread_local_exports.val,main.reexported.val,main.clients⟩ := by
    unfold Stub.File.owned
    rw [e main,zero,← edge_file (stub := stub) (g := k) (f := f) e]
    congr 1
    unfold edge
    cases x : others[0]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp x
      rw [List.getElem?_eq_none_iff.mpr (by omega : d.inlined.val.length ≤ 0),List.getElem?_eq_none_iff.mpr (by omega : stub.libraries.val.length ≤ 0+1)]; rfl
    | some o =>
      obtain ⟨c,p,b,e1,e2,ch,_⟩ := inner_at x
      rw [e1,e2]
      simp only [Option.map_some,Option.getD_some]
      rw [at_ _ p c b ch]
  have part_ {names : List String} {r : core.ops.range.Range Std.Usize} {k : bald_macho_tbd_lines.Library → Std.Usize} {f : Stub.Place → Nat} {i : Nat} {p : bald_macho_tbd_lines.Library}
      (e : ∀ l, f ⟨CoreLink.named l.install_name,l.current_version.val,l.compatibility_version.val,l.exports.val,l.weak_exports.val,l.thread_local_exports.val,l.reexported.val,l.clients⟩ = (k l).val)
      (h : r.start = k p ∧ r.«end».val = edge stub.libraries.val k names.length (i+2)) :
      slot names r = (file stub).owned names f (i+1) ⟨CoreLink.named p.install_name,p.current_version.val,p.compatibility_version.val,p.exports.val,p.weak_exports.val,p.thread_local_exports.val,p.reexported.val,p.clients⟩ := by
    unfold Stub.File.owned slot
    rw [e p,h.1,h.2,edge_file (stub := stub) (g := k) (f := f) e]
  have texts_len (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : (texts v).length = v.val.length := by simp [texts]
  refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · show CoreLink.named d.install_name = _
    rw [rest]; exact same0.name_
  · show d.current_version.val = _
    rw [rest]; exact same0.current
  · show d.compatibility_version.val = _
    rw [rest]; exact same0.compatibility
  · have e : d.exports = stub.lists.exports := by rw [rest]
    show ∀ x, x ∈ Stub.part (texts d.exports) 0 _ ↔ _
    rw [e,own_part (g := (·.exports)) (k := (·.exports)) (f := (·.exports)) (fun _ => rfl) z1 fun _ _ _ _ c => c.exports.1]
    exact same0.names.exports
  · have e : d.weak_exports = stub.lists.weak_exports := by rw [rest]
    show ∀ x, x ∈ Stub.part (texts d.weak_exports) 0 _ ↔ _
    rw [e,own_part (g := (·.weak_exports)) (k := (·.weak_exports)) (f := (·.weak)) (fun _ => rfl) z2 fun _ _ _ _ c => c.weak.1]
    exact same0.names.weak
  · have e : d.thread_local_exports = stub.lists.thread_local_exports := by rw [rest]
    show ∀ x, x ∈ Stub.part (texts d.thread_local_exports) 0 _ ↔ _
    rw [e,own_part (g := (·.thread_local_exports)) (k := (·.thread_local_exports)) (f := (·.threads)) (fun _ => rfl) z3 fun _ _ _ _ c => c.threads.1]
    exact same0.names.threads
  · show ∀ x, x ∈ d.allowable_clients.val.map CoreLink.named ↔ _
    rw [rest]; exact is.clients l rfl
  · show d.parent_umbrella.map CoreLink.named = _
    rw [rest]; exact is.umbrella l rfl
  · simpa [taken] using len_
  · intro i n o h1 h2
    obtain ⟨c,p,b,e1,e2,ch,_⟩ := inner_at h2
    have s2 := both e2 h2
    simp only [taken,List.getElem?_map,e1,Option.map_some] at h1
    cases h1
    refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,?_⟩
    · simp only; rw [ch.name_]; exact s2.name_
    · simp only; rw [ch.current]; exact s2.current
    · simp only; rw [ch.compatibility]; exact s2.compatibility
    · simp only
      rw [show d.exports = stub.lists.exports by rw [rest],part_ (k := (·.exports)) (f := (·.exports)) (fun _ => rfl) (by rw [texts_len]; exact ch.exports)]
      exact s2.names.exports
    · simp only
      rw [show d.weak_exports = stub.lists.weak_exports by rw [rest],part_ (k := (·.weak_exports)) (f := (·.weak)) (fun _ => rfl) (by rw [texts_len]; exact ch.weak)]
      exact s2.names.weak
    · simp only
      rw [show d.thread_local_exports = stub.lists.thread_local_exports by rw [rest],part_ (k := (·.thread_local_exports)) (f := (·.threads)) (fun _ => rfl) (by rw [texts_len]; exact ch.threads)]
      exact s2.names.threads
    · intro some_
      simp only; rw [ch.limited]; exact s2.limited some_
  · intro i n h1
    have lt : i < others.length := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp only [taken,List.length_map] at this; omega
    obtain ⟨c,p,b,e1,e2,ch,mark⟩ := inner_at (List.getElem?_eq_getElem lt)
    simp only [taken,List.getElem?_map,e1,Option.map_some] at h1
    cases h1
    exact mark
  · exact res.outside
#print axioms record_ok
end MachoDylibStub
