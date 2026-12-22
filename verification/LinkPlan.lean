import LinkResolveArchive
import LinkResolveCorrect
import LinkResolveSections
import LinkLayout

/-!
A cached binding depends on the complete ordered list of surviving
candidates for this name. A placed address is never part of the cached
binding. Placement, reachability, and the sites to rewrite are derived
again for the current inputs.
-/
namespace LinkPlan
open LinkResolve LinkLayout

structure Site where
  owner : Nat
  offset : Nat
  kind : Kind
  /-- No key for a copied literal or a RELA use of STN_UNDEF. -/
  key : Option Nat
  addend : Int
  /-- The RELA symbol can use zero as its unresolved weak value. -/
  weakUndef : Bool
  deriving DecidableEq, Repr

structure Block where
  object : Object
  id : Nat
  sites : List Site
  /-- SHF_GNU_RETAIN roots this block only after input selection. -/
  retain : Bool
  /-- The PC field in an FDE follows the liveness of its code. -/
  unwind : Bool
  /-- Symbol-bearing NONE records can keep definitions alive without
  owning a field in the output. -/
  markers : List Ref
  /-- A SHF_LINK_ORDER record follows the section named by sh_link. -/
  linkOrder : Option Nat
  deriving DecidableEq

structure Source where
  input : Input
  blocks : List Block
  roots : List Nat
  gc : Bool
  /-- Script exclusions are separate from COMDAT losers. All original
  blocks remain available for accounting. -/
  excluded : List Nat := []

structure Row where
  key : Nat
  deps : List Defn
  result : Option Defn

abbrev Cache := List Row

def record (i : Input) (k : Nat) : Row :=
  ⟨k, candidates i k, lookup i k⟩

def trusted (r : Row) : Bool := decide (r.result = (spec r.deps).winner)

def usable (i : Input) (k : Nat) (r : Row) : Bool :=
  r.key == k && decide (r.deps = candidates i k) && trusted r

def cached (i : Input) (c : Cache) (k : Nat) : Option Defn :=
  match c.find? (usable i k) with
  | some r => r.result
  | none => lookup i k

theorem hit (i : Input) (k : Nat) : usable i k (record i k) := by
  simp [usable, trusted, record, lookup, resolve_exact]

theorem cached_exact (i : Input) (c : Cache) : cached i c = lookup i := by
  funext k
  unfold cached
  split
  · rename_i r h
    have ok := List.find?_some h
    simp only [usable, trusted, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [ok.2, ok.1.2, lookup, resolve_exact]
  · rfl

/-- A stale winner cannot pass, even when its key and section number
are unchanged, or its row came from a different link entirely. -/
theorem invalidate {i : Input} {k : Nat} {r : Row}
    (bad : r.result ≠ lookup i k) : usable i k r = false := by
  cases use : usable i k r with
  | false => rfl
  | true =>
    simp only [usable, trusted, Bool.and_eq_true, decide_eq_true_eq] at use
    exact False.elim (bad (by rw [use.2, use.1.2, lookup, resolve_exact]))

abbrev Resolve := Nat → Option Defn

def belongs (s : Source) (b : Block) : Bool :=
  decide (b.object ∈ select s.input ∧ b.id ∉ discarded s.input ∧ b.id ∉ s.excluded)

def selected (s : Source) : List Block := s.blocks.filter (belongs s)

/-- A section normally points at the very same object as the input list.
Avoid comparing all its definitions once per section. The file slot rules
out the other objects. Equal copies still match. -/
private def hasObject (os : List Object) (o : Object) : Bool :=
  os.any fun x => x.fileSlot == o.fileSlot && withPtrEq x o (fun _ => decide (x = o)) (by simp_all)

private theorem hasObject_eq (os : List Object) (o : Object) :
    hasObject os o = decide (o ∈ os) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasObject,withPtrEq,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨x,mem,_,rfl⟩
    exact mem
  · exact fun mem => ⟨o,mem,rfl,rfl⟩

/-- Hold the archive selection and discarded group IDs outside the
predicate. Looking them up for each block would rerun extraction. -/
def selectBy (s : Source) (block : α → Block) (xs : List α) :=
  let os := select s.input
  let removed := losers [] (competing os)
  xs.filter fun x => hasObject os (block x).object &&
    decide ((block x).id ∉ removed ∧ (block x).id ∉ s.excluded)

theorem selectBy_eq (s : Source) (block : α → Block) (xs : List α) :
    selectBy s block xs = xs.filter (belongs s ∘ block) := by
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, hasObject_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

def selectedBlocks (s : Source) := selectBy s id s.blocks

@[csimp] theorem selected_shared : selected = selectedBlocks := by
  funext s
  exact (selectBy_eq s id s.blocks).symm

/-- Code keeps its frame description. Merely describing a function
does not make that function reachable. -/
def Block.edge (b : Block) (a : Site) (d : Defn) :=
  if b.unwind then (d.sectionId, a.owner) else (a.owner, d.sectionId)

def referenceEdges (s : Source) (r : Resolve) : List (Nat × Nat) :=
  (selected s).flatMap fun b =>
    b.sites.filterMap fun a => do
      let d ← a.key.bind r
      return b.edge a d

/-- Group reachability follows the selected input, independently of
any symbol or relocation between the group members. -/
def groupEdges (s : Source) : List (Nat × Nat) :=
  (selected s).flatMap fun b =>
    (b.object.sectionGroups.filter fun g => g.sections.contains b.id).flatMap fun g =>
      g.sections.map fun id => (b.id,id)

def markerEdges (s : Source) (r : Resolve) : List (Nat × Nat) :=
  (selected s).flatMap fun b =>
    b.markers.filterMap fun m => (r m.key).map fun d => (b.id,d.sectionId)

def orderedEdges (s : Source) : List (Nat × Nat) :=
  (selected s).filterMap fun b => b.linkOrder.map (·,b.id)

def edges (s : Source) (r : Resolve) :=
  referenceEdges s r ++ (markerEdges s r ++ (groupEdges s ++ orderedEdges s))

theorem ordered_edge {s : Source} {x y : Nat} :
    (x,y) ∈ orderedEdges s ↔ ∃ b ∈ selected s, b.linkOrder = some x ∧ b.id = y := by
  simp only [orderedEdges,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨b,mem,_,link,rfl,row⟩
    exact ⟨b,mem,link,row⟩
  · rintro ⟨b,mem,link,row⟩
    exact ⟨b,mem,x,link,rfl,row⟩


theorem marker_edge {s : Source} {r : Resolve} {x y : Nat} :
    (x,y) ∈ markerEdges s r ↔
      ∃ b ∈ selected s, ∃ m ∈ b.markers, ∃ d,
        r m.key = some d ∧ b.id = x ∧ d.sectionId = y := by
  simp only [markerEdges,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff,
    Prod.mk.injEq]

theorem group_edge {s : Source} {x y : Nat} :
    (x,y) ∈ groupEdges s ↔
      ∃ b ∈ selected s, ∃ g ∈ b.object.sectionGroups, b.id ∈ g.sections ∧ b.id = x ∧ y ∈ g.sections := by
  simp only [groupEdges,List.mem_flatMap,List.mem_filter,List.contains_iff_mem,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨b,mem,g,⟨group,source⟩,id,member,eq,rfl⟩
    exact ⟨b,mem,g,group,source,eq,member⟩
  · rintro ⟨b,mem,g,group,source,eq,member⟩
    exact ⟨b,mem,g,⟨group,source⟩,y,member,eq,rfl⟩

def reachable (s : Source) (r : Resolve) : Block → Bool :=
  let marked := live s.roots (edges s r)
  fun b => !s.gc || marked.contains b.id

def kept (s : Source) (r : Resolve) : List Block :=
  (selected s).filter (reachable s r)

/-- Use the same selection for blocks and for the input contributions
that carry them. -/
def keptBy (s : Source) (r : Resolve) (block : α → Block) (xs : List α) :=
  (xs.filter (belongs s ∘ block)).filter (reachable s r ∘ block)

/-- Build the graph once per filter pass, only when GC is on. -/
def filterLive (s : Source) (r : Resolve) (block : α → Block) (xs : List α) :=
  let chosen := selectBy s block xs
  if s.gc then
    let marked := Std.HashSet.ofList (live s.roots (edges s r))
    chosen.filter fun x => marked.contains (block x).id
  else chosen

@[csimp] theorem keptBy_shared : @keptBy = @filterLive := by
  funext α s r block xs
  cases gc : s.gc <;> simp [keptBy,filterLive,selectBy_eq,reachable,gc,Function.comp_def]

def keptBlocks (s : Source) (r : Resolve) := keptBy s r id s.blocks

@[csimp] theorem kept_shared : kept = keptBlocks := rfl

theorem kept_sibling {s : Source} {r : Resolve} {b c : Block} {g : Group}
    (keptB : b ∈ kept s r) (chosen : c ∈ selected s) (group : g ∈ b.object.sectionGroups)
    (member : b.id ∈ g.sections) (sibling : c.id ∈ g.sections) : c ∈ kept s r := by
  simp [kept,reachable,live_exact] at keptB ⊢
  refine ⟨chosen,keptB.2.imp_right fun path => .step path ?_⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (group_edge.mpr ⟨b,keptB.1,g,group,member,rfl,sibling⟩)))

theorem kept_ordered {s : Source} {r : Resolve} {b c : Block}
    (keptB : b ∈ kept s r) (chosen : c ∈ selected s) (link : c.linkOrder = some b.id) :
    c ∈ kept s r := by
  simp [kept,reachable,live_exact] at keptB ⊢
  refine ⟨chosen,keptB.2.imp_right fun path => .step path ?_⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (ordered_edge.mpr ⟨c,chosen,link,rfl⟩)))

theorem kept_marker {s : Source} {r : Resolve} {b c : Block} {m : Ref} {d : Defn}
    (keptB : b ∈ kept s r) (chosen : c ∈ selected s)
    (row : m ∈ b.markers) (win : r m.key = some d)
    (target : d.sectionId = c.id) : c ∈ kept s r := by
  simp [kept,reachable,live_exact] at keptB ⊢
  refine ⟨chosen,keptB.2.imp_right fun path => .step path ?_⟩
  exact List.mem_append_right _ (List.mem_append_left _
    (marker_edge.mpr ⟨b,keptB.1,m,row,d,win,rfl,target⟩))

theorem kept_exact (s : Source) (c : Cache) (b : Block) :
    b ∈ kept s (cached s.input c) ↔
    b ∈ s.blocks ∧ b.object ∈ select s.input ∧ b.id ∉ discarded s.input ∧
      b.id ∉ s.excluded ∧ (s.gc = false ∨ Reach s.roots (edges s (lookup s.input)) b.id) := by
  rw [cached_exact]
  simp [kept, selected, belongs, reachable, live_exact, and_assoc, and_left_comm, and_comm]

structure Base where
  id : Nat
  address : Nat
  file : Nat
  deriving DecidableEq, Repr

abbrev Layout := List Base

def atId (l : Layout) (id : Nat) : Base :=
  (l.find? (fun b => b.id == id)).getD ⟨id,0,0⟩

def target (l : Layout) (d : Defn) := (atId l d.sectionId).address + d.value

/-- SIZE uses the byte count of the same winner that would supply an address. -/
def targetFor (l : Layout) (k : Kind) : Defn → Nat :=
  if k.isSize then Defn.size else target l

def place (l : Layout) (r : Resolve) (a : Site) : Field :=
  let b := atId l a.owner
  ⟨a.kind, b.file + a.offset, b.address + a.offset,
    ((a.key.bind r).map (targetFor l a.kind)).getD 0, a.addend⟩

def sites (s : Source) (r : Resolve) := (kept s r).flatMap Block.sites

def plan (s : Source) (l : Layout) (r : Resolve) :=
  (sites s r).map (place l r)

def oracle (i : Input) (k : Nat) : Option Defn :=
  (strong (candidates i k)).head?.or (candidates i k).head?

theorem lookup_oracle (i : Input) : lookup i = oracle i := funext (lookup_exact i)

theorem cache_independent (s : Source) (c : Cache) (l : Layout) :
    plan s l (cached s.input c) = plan s l (oracle s.input) := by
  rw [cached_exact, lookup_oracle]

def update (s : Source) (c : Cache) :=
  ((sites s (cached s.input c)).filterMap Site.key).eraseDups.map (record s.input)

theorem updated (s : Source) (c : Cache) (r : Row) (mem : r ∈ update s c) :
    usable s.input r.key r := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  exact hit _ k

end LinkPlan
