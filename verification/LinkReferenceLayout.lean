import LinkPlanIndex
import LinkReferenceRegions
import LinkReferenceSeparation
import LinkReferenceScript

/-! Index packed sections for the ELF directory. The placement witness
stays in input order, independently of the order of sections in memory.

Inline the layout projections here and in LinkReferenceElf so the native
compiler shares the plan between the header, directory and slot calculations.
Each independent call to `design` would repeat grouping or script execution. -/
namespace LinkReference
open LinkObjects LinkPlan Packing

@[inline] def batches (j : Job) := runs (design j).groups
@[inline] def noteCount (j : Job) :=
  if j.options.script.isSome then 0 else ((design j).groups.filter (·.first.note)).length
@[inline] def phCount (j : Job) := (batches j).length + j.extraHeaders + noteCount j + 2
@[inline] def noteStart (j : Job) := 64 + 56 * phCount j
@[inline] def headerEnd (j : Job) := noteStart j + j.propertyBytes.length
@[inline] def beginAt (j : Job) := up (headerEnd j)
/-- Before the declared LOADs are built, symbol and branch resolution
also run the automatic layout. With FILEHDR the first payload may lie
on the image base page. Keep the provisional read-only mapping just
below that page. The declared writer uses the script's actual mapping. -/
def headerBase (j : Job) :=
  if j.options.declaredFileHdr && j.propertyBytes.isEmpty then origin - beginAt j else origin

theorem headerBase_aligned (j : Job) : headerBase j % page = 0 := by
  have a : beginAt j % page = 0 := (up_spec _).2.2
  unfold headerBase
  split
  · unfold page origin
    unfold page at a
    omega
  decide

@[inline] def regions (j : Job) := allocate (headerBase j + beginAt j) (beginAt j) (batches j)
@[inline] def endAt (j : Job) := extent false (headerBase j + beginAt j) (beginAt j) (batches j)
@[inline] def fileEnd (j : Job) := extent true (headerBase j + beginAt j) (beginAt j) (batches j)
@[inline] def outputs (j : Job) := (regions j).flatMap Region.outputs

theorem region_count (j : Job) : (regions j).length = (batches j).length := by
  simpa [regions] using congrArg List.length (inventory (headerBase j + beginAt j) (beginAt j) (batches j))

theorem region_section {rs : List Region} {s : OutputSection} (m : s ∈ rs.flatMap Region.outputs) :
    s.region ∈ rs ∧ s.placed ∈ s.region.sections := by
  obtain ⟨r,mem,inside⟩ := List.mem_flatMap.mp m
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp inside
  exact ⟨mem,h⟩

theorem output_mem {j : Job} {s : OutputSection} (m : s ∈ outputs j) :
    s.region ∈ regions j ∧ s.placed ∈ s.region.sections := region_section m

theorem Packing.allocated_groups (n f : Nat) (gs : List Group) :
    ((allocate n f (runs gs)).flatMap Region.outputs).map (fun s => s.placed.group) = gs := by
  have eq (r : Region) :
      r.outputs.map (fun s => s.placed.group) = r.run.groups := by
    rw [Region.outputs,List.map_map]
    exact arranged ..
  rw [List.map_flatMap]
  simp only [eq]
  have h := congrArg (List.flatMap Run.groups) (inventory n f (runs gs))
  rw [List.flatMap_map] at h
  exact h.trans (grouped _)

theorem output_groups (j : Job) :
    (outputs j).map (fun s => s.placed.group) = (design j).groups :=
  allocated_groups ..

theorem region_part {j : Job} {r : Region} (m : r ∈ regions j) : r.run.first.first ∈ j.parts := by
  rw [← (design j).perm.mem_iff,← output_groups,List.flatMap_map]
  refine List.mem_flatMap.mpr ⟨⟨r,locate r.cursor r.run.first,r.fileStop,rfl⟩,
    List.mem_flatMap.mpr ⟨r,m,List.mem_map_of_mem r.first⟩,List.mem_cons_self⟩

structure Slot where
  index : Nat
  output : OutputSection
  piece : Piece

def Slot.part (s : Slot) := s.piece.part
def Slot.file (s : Slot) := s.output.offset s.part.zeroFill s.piece.addr
/-- An empty contribution has no file bytes. A fixed witness lets an
audit recover the exact layout even at an unmapped endpoint. The ELF
section header still carries the physical file offset. -/
def coordinate (p : Part) (pos : Nat) := if p.size = 0 then 0 else pos

def Slot.base (s : Slot) : Base := ⟨s.part.block.id,s.piece.addr,coordinate s.part s.file⟩
def Slot.fileStop (s : Slot) := s.file + fileSize s.part

def members (x : Nat × OutputSection) := x.2.placed.pieces.map (Slot.mk x.1 x.2)
@[inline] def slots (j : Job) := (outputs j).indexed.flatMap members

theorem member_section {os : List OutputSection} {s : Slot} (m : s ∈ os.indexed.flatMap members) :
    os[s.index]? = some s.output ∧ s.piece ∈ s.output.placed.pieces := by
  obtain ⟨⟨i,t⟩,atRow,inside⟩ := List.mem_flatMap.mp m
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp inside
  exact ⟨List.mk_mem_indexed_iff_getElem?.mp atRow,h⟩

theorem slot_section {j : Job} {s : Slot} (m : s ∈ slots j) :
    (outputs j)[s.index]? = some s.output ∧ s.piece ∈ s.output.placed.pieces := member_section m

/-- The automatic and declared allocators share this exact enumeration,
including repeated names, empty inputs and inter-contribution gaps. -/
theorem member_parts (os : List OutputSection) :
    (os.indexed.flatMap members).map Slot.part = (os.map (·.placed.group)).flatMap Group.parts := by
  have eq (x : Nat × OutputSection) :
      (members x).map Slot.part = x.2.placed.group.parts := by
    rw [members,List.map_map]
    exact preserved ..
  have pairs := congrArg (List.flatMap (fun s : OutputSection => s.placed.group.parts))
    (List.indexed_map_snd os)
  rw [List.flatMap_map] at pairs
  rw [List.map_flatMap,List.flatMap_map]
  simp only [eq]
  exact pairs

theorem layout_exact (j : Job) : ((slots j).map Slot.part).Perm j.parts := by
  rw [slots,member_parts,output_groups]
  exact (design j).perm

theorem slot_for {j : Job} {p : Part} (m : p ∈ j.parts) :
    ∃ s ∈ slots j, s.part = p := List.mem_map.mp ((layout_exact j).mem_iff.mpr m)

theorem slot_part {j : Job} {s : Slot} (m : s ∈ slots j) : s.part ∈ j.parts :=
  (layout_exact j).mem_iff.mp (List.mem_map_of_mem m)

theorem slot_member {j : Job} {s : Slot} (m : s ∈ slots j) : s.part ∈ s.output.placed.group.parts := by
  rw [← preserved s.output.placed.addr s.output.placed.group.parts s.output.placed.group.padding]
  exact List.mem_map_of_mem (slot_section m).2

theorem slot_bounds {j : Job} {s : Slot} (m : s ∈ slots j) :
    s.output.placed.addr ≤ s.piece.addr ∧ s.piece.stop ≤ s.output.placed.stop ∧
    s.base.address % max 1 s.part.alignment = 0 := aligned (slot_section m).2

theorem separated (j : Job) :
    (slots j).Pairwise (fun s t => s.piece.stop ≤ t.piece.addr) := by
  have sec := Region.outputs_ordered (regions j) (separate ..)
  have pairs : (outputs j).indexed.Pairwise (fun a b => a.2.placed.stop ≤ b.2.placed.addr) := by
    have h : (outputs j).Pairwise (fun a b => a.placed.stop ≤ b.placed.addr) := sec
    rw [← List.indexed_map_snd (outputs j),List.pairwise_map] at h
    exact h
  rw [slots,List.pairwise_flatMap]
  constructor
  · intro x _
    rw [members,List.pairwise_map]
    exact disjoint ..
  apply List.Pairwise.imp _ pairs
  intro a b h s ms t mt
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ms
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mt
  exact Nat.le_trans (aligned mx).2.1 (Nat.le_trans h (aligned my).1)

theorem slot_span {j : Job} {s : Slot} (m : s ∈ slots j) :
    let r := s.output.region
    r ∈ regions j ∧ r.perm = partPermissions s.part ∧
    r.addr ≤ s.piece.addr ∧ s.piece.stop ≤ r.stop ∧
    (if s.part.zeroFill then r.backed ≤ s.piece.addr ∧ s.file = r.fileStop
     else s.piece.stop ≤ r.backed ∧ s.file = r.file + (s.piece.addr - r.addr)) := by
  obtain ⟨region,output⟩ := output_mem (List.mem_of_getElem? (slot_section m).1)
  obtain ⟨lo,hi,span⟩ := Region.spans output
  obtain ⟨a,b,_⟩ := slot_bounds m
  obtain ⟨_,z,perm⟩ := Group.attributes (slot_member m)
  refine ⟨region,(Region.permissions output).trans perm,Nat.le_trans lo a,Nat.le_trans b hi,?_⟩
  rw [z] at span
  cases h : s.part.zeroFill <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at span ⊢
  · exact ⟨Nat.le_trans b span,by simp [Slot.file,OutputSection.offset,h]⟩
  · exact ⟨Nat.le_trans span a,by simp [Slot.file,OutputSection.offset,h,s.output.diskEnd_eq]⟩

theorem file_exact {j : Job} {s : Slot} (m : s ∈ slots j) :
    beginAt j ≤ s.file ∧ s.fileStop ≤ fileEnd j := by
  obtain ⟨mem,_,a,_,span⟩ := slot_span m
  obtain ⟨_,lo,_,hi⟩ := bounds mem
  change _ ≤ fileEnd j at hi
  unfold Slot.fileStop fileSize
  unfold Piece.stop at span
  change _ ≤ _ ∧ s.file + (if s.piece.part.zeroFill then 0 else s.piece.part.size) ≤ _
  unfold Slot.part at span
  unfold Region.fileStop at hi span
  cases h : s.piece.part.zeroFill <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at span ⊢
  all_goals omega

@[inline] def layout (j : Job) : Layout :=
  let packed := (slots j).map Slot.base
  j.parts.map (fun p => atId packed p.block.id) ++ j.absoluteBases

/-- Index the packed bases once, then restore input order. -/
@[inline] def indexedLayout (j : Job) : Layout :=
  let packed := AddressIndex.build ((slots j).map Slot.base)
  j.parts.map (fun p => AddressIndex.atBase packed p.block.id) ++ j.absoluteBases

@[csimp] theorem layout_indexed : layout = indexedLayout := by
  funext j
  simp only [layout,indexedLayout,AddressIndex.atBase_build]

theorem id_eq (l : Layout) (id : Nat) : (atId l id).id = id := by
  unfold atId
  cases h : l.find? (fun b => b.id == id) with
  | none => rfl
  | some v =>
    have hit := List.find?_some h
    exact eq_of_beq (show (v.id == id) = true from hit)

theorem lookup_base {l : Layout} (distinct : (l.map Base.id).Nodup)
    {b : Base} (mem : b ∈ l) : atId l b.id = b := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [atId]
    have neq : x.id ≠ b.id := fun h => distinct.1 (h.symm ▸ List.mem_map_of_mem (f := Base.id) tail)
    simpa [atId,List.find?_cons,neq] using ih distinct.2 tail

theorem distinct_slots {j : Job} (distinct : ((layout j).map Base.id).Nodup) :
    (((slots j).map fun s => s.part.block.id) ++ j.absoluteIds).Nodup := by
  simp only [layout,List.map_append,List.map_map,Function.comp_def,id_eq,Job.absoluteBases] at distinct
  rw [show (fun x : Nat => x) = _root_.id from rfl,List.map_id] at distinct
  have h := (layout_exact j).map (fun p => p.block.id)
  rw [List.map_map] at h
  exact (h.append_right j.absoluteIds).nodup_iff.mpr distinct

theorem distinct_ids {j : Job} (placed : covered j.source (layout j)) :
    (((slots j).map fun s => s.part.block.id) ++ j.absoluteIds).Nodup :=
  distinct_slots (of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1)

/-- Even when relocations also need alias bases, determining a physical
slot's address requires only distinct ids in the packed layout. -/
theorem address_of_nodup {j : Job} (distinct : ((layout j).map Base.id).Nodup)
    {s : Slot} (m : s ∈ slots j) : atId (layout j) s.part.block.id = s.base := by
  have packed : (((slots j).map Slot.base).map Base.id).Nodup := by
    rw [List.map_map]
    exact (List.nodup_append.mp (distinct_slots distinct)).1
  apply lookup_base (b := s.base) distinct
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨s.part,slot_part m,lookup_base (b := s.base) packed (List.mem_map_of_mem m)⟩

theorem address {j : Job} (placed : covered j.source (layout j)) {s : Slot} (m : s ∈ slots j) :
    atId (layout j) s.part.block.id = s.base :=
  address_of_nodup (of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1) m

theorem layout_order (j : Job) (placed : covered j.source (layout j)) :
    layout j = j.parts.map (fun p => atId (layout j) p.block.id) ++ j.absoluteBases := by
  have distinct := of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1
  refine congrArg (· ++ j.absoluteBases) (List.map_congr_left fun p m => ?_)
  exact (lookup_base distinct (List.mem_append_left _ (List.mem_map_of_mem m)) |>.symm :
    _ = atId (layout j) (atId ((slots j).map Slot.base) p.block.id).id) |>.trans
    (by rw [id_eq])

/-- Look up each contribution's base once before checking pairs.
Scanning the layout for both ends of every pair would take cubic time. -/
def withBase (l : Layout) (p : Part) := (p,atId l p.block.id)

/-- Fetch all input bases in one pass without assuming that the
layout is valid. A missing ID still receives the specification's default. -/
def withBases (l : Layout) (ps : List Part) :=
  let t := AddressIndex.build l
  ps.map fun p => (p,AddressIndex.atBase t p.block.id)

theorem withBases_eq (l : Layout) (ps : List Part) :
    withBases l ps = ps.map (withBase l) := by
  simp only [withBases,AddressIndex.atBase_build]
  rfl

def registered (l : Layout) (ps : List Part) :=
  let t := AddressIndex.build l
  ps.all fun p => t.rows.contains p.block.id

theorem registered_iff (l : Layout) (ps : List Part) :
    registered l ps ↔ ∀ p ∈ ps, atId l p.block.id ∈ l := by
  simp only [registered,List.all_eq_true,AddressIndex.member,List.contains_iff_mem]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  constructor
  · intro hit
    have yes : (l.find? (fun b => b.id == p.block.id)).isSome := by
      simp [List.mem_map] at hit
      simpa [List.find?_isSome] using hit
    obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp yes
    simpa [atId,found] using List.mem_of_find?_eq_some found
  · intro used
    exact List.mem_map.mpr ⟨_,used,id_eq l p.block.id⟩

def ApartAt (p q : Part × Base) : Prop :=
  p.2.address + p.1.size ≤ q.2.address ∨ q.2.address + q.1.size ≤ p.2.address

instance (p q : Part × Base) : Decidable (ApartAt p q) := by
  unfold ApartAt
  infer_instance

def Apart (l : Layout) (p q : Part) : Prop :=
  ApartAt (withBase l p) (withBase l q)

instance (l : Layout) (p q : Part) : Decidable (Apart l p q) := by
  unfold Apart
  infer_instance

theorem placed_apart (l : Layout) (ps : List Part) :
    (ps.map (withBase l)).Pairwise ApartAt ↔ ps.Pairwise (Apart l) :=
  List.pairwise_map

/-- Check only adjacent ranges in address order. The projection is
separate from ELF and script order, including for zero-length parts. -/
def apart (l : Layout) (ps : List Part) :=
  Intervals.check ((withBases l ps).map fun (p,b) => ⟨b.address,p.size⟩)

theorem apart_exact (l : Layout) (ps : List Part) : apart l ps ↔ ps.Pairwise (Apart l) := by
  rw [apart,Intervals.separated,withBases_eq,List.pairwise_map,List.pairwise_map]
  rfl

/-- Recover script positions using the size of the candidate's own
headers. A different segment partition can change SIZEOF_HEADERS. -/
def ScriptAt (j : Job) (l : Layout) (size : Nat) : Prop :=
  ∀ src ∈ j.options.script,
    let result := ScriptLayout.replay src j size
    result.isSome = true ∧ ∀ p ∈ result, ∀ g ∈ p.groups, ∀ a ∈ g.requested,
      ∀ x ∈ place a g.parts g.padding, (atId l x.part.block.id).address = x.addr

instance (j : Job) (l : Layout) (size : Nat) : Decidable (ScriptAt j l size) := by
  unfold ScriptAt
  infer_instance

/-- Distinct zero-initialized objects must keep distinct identities, even
when they contain no file-backed sites. Absolute symbols use base zero. -/
def Positioned (j : Job) (l : Layout) (size : Nat) : Prop :=
  (∀ id ∈ j.absoluteIds, atId l id = ⟨id,0,0⟩) ∧
  (∀ p ∈ j.parts, atId l p.block.id ∈ l) ∧ j.parts.Pairwise (Apart l) ∧
  ScriptAt j l size

instance (j : Job) (l : Layout) (size : Nat) : Decidable (Positioned j l size) := by
  unfold Positioned
  rw [← registered_iff,← apart_exact]
  infer_instance

theorem positioned {j : Job} {size : Nat} (placed : covered j.source (layout j))
    (script : ScriptAt j (layout j) size) : Positioned j (layout j) size := by
  refine ⟨?_,?_,?_,script⟩
  · intro id abs
    have distinct := of_decide_eq_true ((Bool.and_eq_true _ _).mp placed).1
    apply lookup_base (b := ⟨id,0,0⟩) distinct
    exact List.mem_append_right _ (List.mem_map_of_mem abs)
  · intro p part
    have h := List.mem_append_left j.absoluteBases
      (List.mem_map_of_mem (f := fun q => atId (layout j) q.block.id) part)
    rwa [← layout_order j placed] at h
  · rw [← (layout_exact j).pairwise_iff (R := Apart (layout j)) (fun h => Or.symm h),
      List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (separated j)
    intro s t es et h
    simp only [Apart,ApartAt,withBase,address placed es,address placed et,Slot.base]
    exact .inl h

end LinkReference
