import LinkReferenceScriptPhdr
import LinkReferenceScriptFiles

/-! Reuse the common region allocator with run boundaries chosen by
PHDRS instead of the automatic file-gap heuristic. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Packing

def name (g : Group) := String.ofList (g.name.map Char.ofNat)

def tags (s : Spec) (g : Group) := (s.named.lookup (name g)).getD []

/-- Carry a tag through an orphan or an output without an explicit
suffix. An empty tag list before the first LOAD fails membership. -/
def inheritTags (s : Spec) (g : Group) (prev : List String) :=
  carry s prev (name g)

def add (g : Group) (join : Bool) : List Run → List Run
  | [] => [⟨g,[],by simp⟩]
  | r::rs =>
    if ok : join ∧ Before g r.first then
      ⟨g,r.groups,by
        refine List.pairwise_cons.mpr ⟨?_,r.order⟩
        intro t inside
        rcases List.mem_cons.mp inside with rfl | tail
        · exact ok.2
        exact ok.2.trans ((List.pairwise_cons.mp r.order).1 _ tail)⟩ :: rs
    else ⟨g,[],by simp⟩ :: r::rs

/-- Joining a TLS template or the frame index to an ordinary LOAD does
not create a new load boundary. Keep every tag for membership checks. -/
def loadTags (s : Spec) (ns : List String) :=
  ns.filter fun n => s.decls.any fun d => d.kind == 1 && d.name == n

def batchesFor (s : Spec) : List String → List Group → List Run
  | _,[] => []
  | prev,g::gs =>
    let cur := inheritTags s g prev
    let join := gs.head?.any fun h => loadTags s (inheritTags s h cur) == loadTags s cur &&
      ScriptLayout.fitsGap h.zero (finish (g.requested.getD 0) g.parts g.padding) (h.requested.getD 0)
    add g join (batchesFor s cur gs)

theorem grouped (s : Spec) (prev : List String) (gs : List Group) :
    (batchesFor s prev gs).flatMap Run.groups = gs := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
    specialize ih (inheritTags s g prev)
    rw [batchesFor]
    cases eq : batchesFor s (inheritTags s g prev) gs with
    | nil => rw [eq] at ih; exact congrArg (g :: ·) ih
    | cons r rs =>
      rw [eq] at ih
      rw [add]
      split <;> exact congrArg (g :: ·) ih

/-- A FILEHDR load owns the page containing the program table. Its
first contribution may start at the very next byte. -/
def start (s : Spec) := if s.decls.any (·.fileHdr) then size s.decls else up (size s.decls)

def allocatedFor (s : Spec) (gs : List Group) :=
  allocateDeclared (origin+start s) (start s) (batchesFor s [] gs)

/-- Bound synthetic file padding before materializing the image.
Virtual gaps and the length of NOBITS tails do not consume file space. -/
def affordable : Nat → List Packing.Region → Bool
  | _,[] => true
  | f,r::rs => ScriptLayout.fitsGap false f r.file && affordable (up r.fileStop) rs

def endOf (s : Spec) (rs : List Packing.Region) :=
  (rs.getLast?.map fun r => up r.fileStop).getD (start s)

@[inline] def rows (s : Spec) (j : Job) :=
  (allocatedFor s (design j).groups).flatMap Packing.Region.outputs

@[inline] def placed (s : Spec) (j : Job) := (rows s j).indexed.flatMap members

@[inline] def placement (s : Spec) (j : Job) : Layout :=
  (placed s j).map Slot.base ++ j.absoluteBases

/-- The property carrier is private PROGBITS only in the intermediate
object. Its bytes belong to an allocated SHT_NOTE in the final image. -/
def noteOutput (g : Group) := g.first.note || g.first.name == ScriptWords.propertyName

def declaredRow (os : List OutputSection) (o : OutputSection) : AllocSection :=
  {linkedRow os 0 o with content := .input (noteOutput o.placed.group)}

@[inline] def tables (s : Spec) (j : Job) : OutputTables :=
  let placedLabels := sectionLabels j (placed s j)
  let input := if j.parts.any (fun p => p.labels.any (·.other ≥ 32))
    then placedLabels.map (withEntry j (placed s j)) else placedLabels
  let syms := input ++ absolutes j ++ j.options.definitions.map (assignedLabel j)
  let locals := syms.filter fun x => x.info < 16
  let globals := uniqueGlobals (syms.filter fun x => x.info ≥ 16)
  let last := endOf s (allocatedFor s (design j).groups)
  ⟨(rows s j).map (declaredRow (rows s j)) ++ attributeSections j.options.riscvAttributes last,
    ⟨[],0,0,0,0,0⟩ :: (locals ++ globals),locals.length+1,last,j.options.riscvAttributes⟩

theorem after_headers {s : Spec} {gs : List Group} {x : OutputSection}
    (mem : x ∈ (allocatedFor s gs).flatMap Packing.Region.outputs) :
    size s.decls ≤ x.file := by
  have room : size s.decls ≤ start s := by
    unfold start
    split
    · exact Nat.le_refl _
    exact (up_spec _).1
  obtain ⟨r,allocated,row⟩ := List.mem_flatMap.mp mem
  have lower := Nat.le_trans room (allocated_after allocated)
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp row
  unfold OutputSection.file OutputSection.offset
  split <;> exact Nat.le_trans lower (Nat.le_add_right ..)

theorem output_order (s : Spec) (j : Job) :
    (rows s j).map (fun x => x.placed.group) = (design j).groups := by
  have eq (r : Packing.Region) :
      r.outputs.map (fun x => x.placed.group) = r.run.groups := by
    rw [Packing.Region.outputs,List.map_map]
    exact arranged ..
  rw [rows,List.map_flatMap]
  simp only [eq]
  have h := congrArg (List.flatMap Run.groups) (inventoryDeclared (origin+start s) (start s)
    (batchesFor s [] (design j).groups))
  rw [List.flatMap_map] at h
  exact h.trans (grouped ..)

end LinkReference.ScriptPhdr
