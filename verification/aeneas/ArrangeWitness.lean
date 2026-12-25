import ArrangeClaims
import LinkShared

/-! The assumptions of stage 83 can hold together. In the link of `LinkShared`, two objects share `.text`, `.data` and `.bss`, a COMMON symbol
joins `.bss`, and the reference leaves out the empty `.bss` of the second object. -/
open Aeneas Aeneas.Std Result
namespace ArrangeWitness
noncomputable section
open LinkObjects LinkReference LinkPlan BaldStage LinkShared
open LinkResolve hiding Common Demand
open bald_output_apply_types
set_option maxRecDepth 100000

/-- The linker defines no name for this link. So the reference selects one program. -/
theorem unasked {c : Named.Choice} {j : Job} (h : Named.Resolves demand.request c j) : decodedJob demand.request = .ok j := by
  obtain ⟨members,read,dynamic,⟨bounds,omitted⟩,members',read',_,_,symbols,made,_⟩ := h
  cases members
  cases decodes.symm.trans read
  obtain ⟨none_,static,plain,absent⟩ := boundless
  rw [none_] at omitted bounds
  rw [static] at dynamic
  obtain ⟨symbols_,value,bounds_,omitted_,dynamic_⟩ := c
  dsimp only at omitted bounds dynamic
  have omitted : omitted_ = [] := omitted.trans absent
  have bounds : bounds_ = [] := List.map_eq_nil_iff.mp bounds
  subst omitted bounds dynamic
  have same : (Named.Choice.sections ⟨symbols_,value,[],[],false⟩ demand.request) = demand.request := rfl
  rw [same] at members' read' symbols
  cases members'
  cases decodes.symm.trans read'
  have symbols : symbols_ = [] := symbols.trans plain
  subst symbols
  exact made

section
open StoreInput StoreLink StoreGnu
open BinDelivers hiding Part

/-! ## What the binners make of it -/

def letters (n : String) (small : n.toList.length ≤ 16 := by decide) : Slice Std.U8 := .from (OutputLookup.word n) (by simp [OutputLookup.word]; scalar_tac)

/-- An input that is aligned to one byte. -/
def item (n : Slice Std.U8) (flags : Std.U64) (kind : Std.U32) (room : Std.U64) : Item := ⟨n,flags,flags,kind,kind,0#u64,1#u64,room,0,by decide,rfl⟩

def text : Slice Std.U8 := letters ".text"
def data : Slice Std.U8 := letters ".data"
def zeros : Slice Std.U8 := letters ".bss"

/-- The inputs with their output sections and offsets. The last one is the empty `.bss`. -/
def all : List Place := [
  (item text 6#u64 1#u32 1#u64,0,0),(item data 3#u64 1#u32 1#u64,1,0),(item zeros 3#u64 8#u32 1#u64,2,0),
  (item text 6#u64 1#u32 1#u64,0,1),(item data 3#u64 1#u32 1#u64,1,1),(item zeros 3#u64 8#u32 0#u64,2,1)]

def output (n : Slice Std.U8) (flags : Std.U64) (kind : Std.U32) (align size : Std.U64) : bald_output_apply_types.bald_layout_merge_types.OutputSection :=
  ⟨n,flags,kind,none,align,size,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

def binned (n : Slice Std.U8) (flags : Std.U64) (kind : Std.U32) (size : Std.U64) : bald_layout_bin_serial.bald_layout_merge_types.OutputSection :=
  ⟨n,flags,kind,none,1#u64,size,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

/-- The sections of the binners. -/
def last : bald_layout_bin_serial.bald_layout_script_types.OutSecs :=
  ⟨false,.from [binned text 6#u64 1#u32 2#u64,binned data 3#u64 1#u32 2#u64,binned zeros 3#u64 8#u32 1#u64] (by simp; scalar_tac),[],⟨[]⟩⟩

theorem laid : Laid gnu last all := by
  refine laid_of_holds ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · intro k s at_
    match k with
    | 0 => cases at_; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | 1 => cases at_; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | 2 => cases at_; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | k + 3 => simp [last] at at_

/-! ## The program -/

theorem program {t : Target} (h : Selects demand t) : (∀ p ∈ t.job.parts ++ t.tls, p ∈ decoded.2.1) ∧ t.tls = [] ∧ t.job.source.input = decoded.1 := by
  cases h with
  | runtime mode _ => cases mode
  | ordinary _ resolves =>
    have made := unasked resolves
    unfold decodedJob at made
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨ms,members,made⟩ := bind_read made
    cases members
    obtain ⟨_,_,made⟩ := bind_read made
    obtain ⟨j,parsed,made⟩ := bind_read made
    obtain ⟨_,_,made⟩ := bind_read made
    cases made
    have plan := parsed_plan parsed
    obtain ⟨ps,read⟩ := plan.inputs
    have same := Except.ok.inj (decodes.symm.trans read)
    simp only [Prod.mk.injEq] at same
    obtain ⟨input,rfl,absolute⟩ := same
    refine ⟨fun p mp => ?_,rfl,input.symm⟩
    have mp := (List.mem_filter.mp ((List.append_nil _ ▸ mp : p ∈ List.filter _ _))).1
    rw [(plan.roots read).2] at mp
    exact (List.mem_filter.mp (List.mem_filter.mp mp).1).1

theorem six : decoded.2.1.length = 6 := by rw [← List.length_map (f := shape),listed]; rfl

/-- The parts of the reference, in its order. -/
def part (n : Nat) (low : n < 6 := by decide) : Part := decoded.2.1[n]'(six ▸ low)

theorem shaped (n : Nat) (low : n < 6) : shape (part n low) = shapes[n]'low := by
  have h : (decoded.2.1.map shape)[n]? = shapes[n]? := by rw [listed]
  rw [List.getElem?_map,List.getElem?_eq_getElem (six ▸ low),List.getElem?_eq_getElem (l := shapes) low] at h
  exact Option.some.inj h

theorem one_of {p : Part} (mp : p ∈ decoded.2.1) : ∃ n, ∃ low : n < 6, p = part n low := by
  obtain ⟨n,low,rfl⟩ := List.mem_iff_getElem.mp mp
  exact ⟨n,six ▸ low,rfl⟩

/-- The part has these properties. -/
abbrev Has (p : Part) (s : Shape) : Prop :=
  p.block.id = s.id ∧ p.name = s.title ∧ p.flags = s.flags ∧ p.size = s.size ∧ p.alignment = s.align ∧ p.zeroFill = s.zero ∧ p.block.object.fileSlot = s.file

theorem facts (n : Nat) (low : n < 6) : Has (part n low) (shapes[n]'low) := by
  have h := shaped n low
  exact ⟨congrArg Shape.id h,congrArg Shape.title h,congrArg Shape.flags h,congrArg Shape.size h,congrArg Shape.align h,congrArg Shape.zero h,congrArg Shape.file h⟩

theorem noteless (n : Nat) (low : n < 6) : (part n low).note = false := by
  have h := plain _ (List.getElem_mem (six ▸ low : n < decoded.2.1.length))
  simp only [simple,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact h.1.1

/-- The empty `.bss` of the second object, as a part. The reference has none for it. -/
def spare : Part := {part 2 with block := {(part 2).block with id := 8589934595}, size := 0}

def meant (a : Place) : Part :=
  if a.2.2 = 0 then (if a.2.1 = 0 then part 0 else if a.2.1 = 1 then part 1 else part 2)
  else if a.2.1 = 0 then part 3 else if a.2.1 = 1 then part 4 else spare

def out (id : Nat) : Nat := if id = 1 ∨ id = 8589934593 then 0 else if id = 2 ∨ id = 8589934594 then 1 else 2
def mine (k : Nat) : List Place := all.filter (·.2.1 == k)
def tail (k : Nat) : List Tail := if k = 2 then [.part (part 5)] else []
def spot (p : Part) : Nat × Nat := (p.block.id / LinkIndex.stride,p.block.id % LinkIndex.stride)

def match_ : Match := ⟨[0,1],none,fun _ s => s,fun _ s => s⟩

instance : Foreign Unit := ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact Array.repeat _ 0#u32 | exact "" | exact id | constructor!)

def global (n : Slice Std.U8) (d : bald_resolve_types.Definition) : bald_resolve_types.Global (σ := Unit) :=
  { (by blank : bald_resolve_types.Global (σ := Unit)) with «name» := n, «def» := d }

def binding : Binding Unit :=
  ⟨[global (letters "_start") (.Section ⟨0#u32,1#u32⟩),global (letters "c") (.Common 8#u64 8#u64),global (letters "f") (.Section ⟨1#u32,1#u32⟩)],
    [[0#u32,1#u32],[2#u32]],fun _ _ => false⟩

def row (k : Std.U32) (n : Std.U64) : bald_layout_placement.Placement := ⟨k,n⟩

/-- Bald's layout: the COMMON symbol follows the byte of `.bss`, aligned to eight. -/
def sections : Sections where
  outputs := [output text 6#u64 1#u32 1#u64 2#u64,output data 3#u64 1#u32 1#u64 2#u64,output zeros 3#u64 8#u32 8#u64 16#u64]
  placements := fun file sec => match file,sec with
    | 0,1 => some (row 4294967295#u32 0#u64) | 0,2 => some (row 4294967294#u32 0#u64) | 0,3 => some (row 4294967293#u32 0#u64)
    | 1,1 => some (row 4294967295#u32 1#u64) | 1,2 => some (row 4294967294#u32 1#u64) | 1,3 => some (row 4294967293#u32 1#u64)
    | _,_ => none
  merges := []
  pools := fun _ => []
  commons := [(1#u32,2,8)]
  frames := []
  note := none
  metadata := []

/-- The names come from the proved functions. No input is a list of constructors, so the file never matters. -/
def World : Type := Unit
instance : bald_layout_bin_names.Foreign World :=
  ⟨_root_.bald_layout_default_names.small_name,_root_.bald_layout_default_names.gnu_extra_output_name,_root_.bald_layout_default_names.output_name,fun _ => ok false⟩
theorem linked : OrphanNames.Linked World := ⟨rfl,rfl,rfl⟩

/-- `default_orphan_name` returns this name. -/
theorem titled (n : Slice Std.U8) (is : Named.outputName (OutputNames.bytes n) = OutputNames.bytes n) : OrphanNames.Titled n (OutputNames.bytes n) := by
  obtain ⟨s,run,spelt⟩ := OrphanNames.orphan_exact linked (toStr "") n ⟨true,false,false,false,false,false,true⟩ rfl rfl fun _ => rfl
  have : s = n := BinRows.bytes_inj (spelt.trans is)
  exact ⟨World,_,(toStr ""),n,_,linked,rfl,rfl,fun _ => rfl,rfl,this ▸ run⟩

theorem p0 : Has (part 0) ⟨1,LinkReserved.ascii ".text",6,1,1,false,some 0⟩ := facts 0 (by decide)
theorem p1 : Has (part 1) ⟨2,LinkReserved.ascii ".data",3,1,1,false,some 0⟩ := facts 1 (by decide)
theorem p2 : Has (part 2) ⟨3,LinkReserved.ascii ".bss",3,1,1,true,some 0⟩ := facts 2 (by decide)
theorem p3 : Has (part 3) ⟨8589934593,LinkReserved.ascii ".text",6,1,1,false,some 1⟩ := facts 3 (by decide)
theorem p4 : Has (part 4) ⟨8589934594,LinkReserved.ascii ".data",3,1,1,false,some 1⟩ := facts 4 (by decide)
theorem p5 : Has (part 5) ⟨863288492018,LinkReserved.ascii ".bss",3,8,8,true,none⟩ := facts 5 (by decide)

/-- The six places one by one. -/
theorem places {P : Place → Prop} (a0 : P all[0]) (a1 : P all[1]) (a2 : P all[2]) (a3 : P all[3]) (a4 : P all[4]) (a5 : P all[5]) : ∀ a ∈ all, P a := by
  intro a ma
  simp only [all,List.mem_cons,List.not_mem_nil,or_false] at ma
  rcases ma with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem each_part {P : Part → Prop} (h : ∀ n (low : n < 6), P (part n low)) : ∀ p ∈ decoded.2.1, P p := fun p mp => by
  obtain ⟨n,low,rfl⟩ := one_of mp; exact h n low

theorem meant_ : meant all[0] = part 0 ∧ meant all[1] = part 1 ∧ meant all[2] = part 2 ∧ meant all[3] = part 3 ∧ meant all[4] = part 4 ∧ meant all[5] = spare :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem all_loaded : ∀ a ∈ all, Loaded a := places (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

theorem called (n : Slice Std.U8) (t : List Nat) (same : OutputNames.bytes n = t) (is : Named.outputName t = t) : OrphanNames.Titled n t := by
  subst same; exact titled n is

theorem ghost : Has spare ⟨8589934595,LinkReserved.ascii ".bss",3,0,1,true,some 0⟩ := by
  obtain ⟨_,name_,flags,_,align,zero,file⟩ := p2
  exact ⟨rfl,name_,flags,rfl,align,zero,file⟩

theorem spells : (∀ n ∈ [text,data,zeros],Named.outputName (OutputNames.bytes n) = OutputNames.bytes n) ∧ OutputNames.bytes text = LinkReserved.ascii ".text" ∧
    OutputNames.bytes data = LinkReserved.ascii ".data" ∧ OutputNames.bytes zeros = LinkReserved.ascii ".bss" := by decide +kernel

theorem noted : ∀ p ∈ decoded.2.1, p.note = false := each_part noteless

theorem means_of {n : Slice Std.U8} {flags : Std.U64} {kind : Std.U32} {room : Std.U64} {p : Part} {s : Shape} (has : Has p s) (note : p.note = false)
    (titled : OrphanNames.Titled n s.title) (same : flags.val = s.flags) (load : s.flags &&& 2 = 2 ∧ s.flags &&& 0x1000000 = 0)
    (kind_ : kind.val ≠ 7 ∧ (kind.val = 8 ↔ s.zero = true)) (align : s.align = 1) (size : room.val = s.size) :
    BinRows.Means (item n flags kind room) p := by
  obtain ⟨_,name_,flags_,size_,align_,zero,_⟩ := has
  exact ⟨name_ ▸ titled,rfl,same.trans flags_.symm,by rw [flags_]; exact load,by rw [zero]; exact kind_.2,by rw [note]; simp [item,kind_.1],
    by rw [align_,align]; rfl,by rw [size_]; exact size⟩

theorem means : ∀ a ∈ all, Loaded a → BinRows.Means a.1 (meant a) := by
  obtain ⟨is,st,sd,sz⟩ := spells
  have nt := st ▸ titled text (is _ (by simp)); have nd := sd ▸ titled data (is _ (by simp)); have nz := sz ▸ titled zeros (is _ (by simp))
  exact places (fun _ => means_of p0 (noteless 0 (by decide)) nt rfl (by decide) (by decide) rfl rfl) (fun _ => means_of p1 (noteless 1 (by decide)) nd rfl (by decide) (by decide) rfl rfl)
    (fun _ => means_of p2 (noteless 2 (by decide)) nz rfl (by decide) (by decide) rfl rfl) (fun _ => means_of p3 (noteless 3 (by decide)) nt rfl (by decide) (by decide) rfl rfl)
    (fun _ => means_of p4 (noteless 4 (by decide)) nd rfl (by decide) (by decide) rfl rfl) (fun _ => means_of ghost (noteless 2 (by decide)) nz rfl (by decide) (by decide) rfl rfl)

/-! ## The run of `arrange` -/

theorem parted {p : Part} (mp : p ∈ decoded.2.1) : p = part 0 ∨ p = part 1 ∨ p = part 2 ∨ p = part 3 ∨ p = part 4 ∨ p = part 5 := by
  obtain ⟨n,low,rfl⟩ := one_of mp
  match n with
  | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp
  | n + 6 => omega

/-- The output section of each part. -/
theorem outs : out (part 0).block.id = 0 ∧ out (part 1).block.id = 1 ∧ out (part 2).block.id = 2 ∧ out (part 3).block.id = 0 ∧ out (part 4).block.id = 1 ∧
    out (part 5).block.id = 2 ∧ out spare.block.id = 2 := by
  rw [p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,ghost.1]; decide

theorem ids : (part 0).block.id = 1 ∧ (part 1).block.id = 2 ∧ (part 2).block.id = 3 ∧ (part 3).block.id = 8589934593 ∧ (part 4).block.id = 8589934594 ∧
    (part 5).block.id = 863288492018 ∧ spare.block.id = 8589934595 := ⟨p0.1,p1.1,p2.1,p3.1,p4.1,p5.1,ghost.1⟩

/-- The binners store the first five parts, -/
theorem stored : ∀ p ∈ decoded.2.1, p ≠ part 5 → ∃ a ∈ all, Loaded a ∧ meant a = p := by
  intro p mp no
  rcases parted mp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨all[0],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩
  · exact ⟨all[1],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩
  · exact ⟨all[2],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩
  · exact ⟨all[3],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩
  · exact ⟨all[4],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩
  · exact absurd rfl no

/-- and not the COMMON symbol. -/
theorem apart : ∀ a ∈ all, meant a ≠ part 5 := by
  obtain ⟨i0,i1,i2,i3,i4,i5,i6⟩ := ids
  refine places ?_ ?_ ?_ ?_ ?_ ?_ <;> intro eq <;> have eq := congrArg (fun p : Part => p.block.id) eq
  · exact absurd (i0.symm.trans (eq.trans i5)) (by decide)
  · exact absurd (i1.symm.trans (eq.trans i5)) (by decide)
  · exact absurd (i2.symm.trans (eq.trans i5)) (by decide)
  · exact absurd (i3.symm.trans (eq.trans i5)) (by decide)
  · exact absurd (i4.symm.trans (eq.trans i5)) (by decide)
  · exact absurd (i6.symm.trans (eq.trans i5)) (by decide)

theorem common_only : ∀ p ∈ decoded.2.1, Common p → p = part 5 := by
  intro p mp c
  unfold Common at c
  rcases parted mp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [p0.2.2.2.2.2.2] at c; cases c
  · rw [p1.2.2.2.2.2.2] at c; cases c
  · rw [p2.2.2.2.2.2.2] at c; cases c
  · rw [p3.2.2.2.2.2.2] at c; cases c
  · rw [p4.2.2.2.2.2.2] at c; cases c
  · rfl

theorem unbinned {p : Part} (mp : p ∈ decoded.2.1) (no : ∀ a ∈ all, Loaded a → meant a ≠ p) : p = part 5 := by
  by_contra other
  obtain ⟨a,ma,la,eq⟩ := stored p mp other
  exact no a ma la eq

/-- The number of the output section is that of the place. -/
theorem homes : ∀ a ∈ all, out (meant a).block.id = a.2.1 := by
  obtain ⟨o0,o1,o2,o3,o4,_,o6⟩ := outs
  exact places o0 o1 o2 o3 o4 o6

theorem zero_loads (k : Nat) (o) (h : sections.outputs[k]? = some o) : (k = 0 ∧ o = output text 6#u64 1#u32 1#u64 2#u64) ∨
    (k = 1 ∧ o = output data 3#u64 1#u32 1#u64 2#u64) ∨ (k = 2 ∧ o = output zeros 3#u64 8#u32 8#u64 16#u64) := by
  match k with
  | 0 => cases h; simp
  | 1 => cases h; simp
  | 2 => cases h; simp
  | k + 3 => simp [sections] at h

theorem binned_at : ∀ a ∈ all, ∃ o, sections.outputs[a.2.1]? = some o ∧ ∃ s, last.secs.val[a.2.1]? = some s ∧ max 1 s.align.val ∣ max 1 o.align.val ∧
    (o.sh_type.val = 8 ↔ s.sh_type.val = 8) ∧ o.flags = s.flags := by
  refine places ?_ ?_ ?_ ?_ ?_ ?_ <;> exact ⟨_,rfl,_,rfl,by decide +kernel,by decide +kernel,rfl⟩

variable {x : Settings} {us : List (Parsed Unit)} {live : Nat → Nat → Bool} {t : Target}

theorem in_all {k : Nat} {a : Place} (ma : a ∈ mine k) : a ∈ all ∧ a.2.1 = k := by
  obtain ⟨ma,eq⟩ := List.mem_filter.mp ma
  exact ⟨ma,beq_iff_eq.mp eq⟩

theorem cargo_ {p : Part} {s : Shape} (h : Has p s) : BaldStage.cargo p = (.input s.id,⟨max 1 s.align,s.size⟩) := by
  obtain ⟨a,_,_,b,c,_⟩ := h
  unfold BaldStage.cargo; rw [a,b,c]

/-- What each output section holds. -/
theorem held_ : pieces meant (mine 0) (tail 0) = [(.input 1,⟨1,1⟩),(.input 8589934593,⟨1,1⟩)] ∧
    pieces meant (mine 1) (tail 1) = [(.input 2,⟨1,1⟩),(.input 8589934594,⟨1,1⟩)] ∧
    pieces meant (mine 2) (tail 2) = [(.input 3,⟨1,1⟩),(.input 8589934595,⟨1,0⟩),(.input 863288492018,⟨8,8⟩)] ∧ ∀ k, pieces meant (mine (k+3)) (tail (k+3)) = [] := by
  refine ⟨?_,?_,?_,fun k => ?_⟩
  · show [BaldStage.cargo (part 0),BaldStage.cargo (part 3)] = _
    rw [cargo_ p0,cargo_ p3]; rfl
  · show [BaldStage.cargo (part 1),BaldStage.cargo (part 4)] = _
    rw [cargo_ p1,cargo_ p4]; rfl
  · show [BaldStage.cargo (part 2),BaldStage.cargo spare,BaldStage.cargo (part 5)] = _
    rw [cargo_ p2,cargo_ ghost,cargo_ p5]; rfl
  · simp [pieces,mine,all,tail]

theorem bits (i : Nat) (low : i = 0 ∨ i = 2) : Nat.testBit 6 i = decide (i = 2) ∧ Nat.testBit 3 i = decide (i = 0) := by
  rcases low with rfl | rfl <;> decide

theorem kept (sel : Selects demand t) : Kept demand [] sections match_ binding t out last all meant mine tail := by
  obtain ⟨inside,none_,input⟩ := program sel
  have inner {p} (mp : p ∈ t.job.parts) : p ∈ decoded.2.1 := inside p (List.mem_append_left _ mp)
  exact {
    laid := laid
    means := means
    level := fun a ma c mc _ _ => all_loaded c mc
    numbers := fun a ma c mc _ _ => by rw [homes a ma,homes c mc]
    whole_ := fun p c => by
      by_cases common : p = part 5
      · subst common; exact .inr (by rw [outs.2.2.2.2.2.1]; simp [tail])
      · exact .inl (stored p (inside p c.1) common)
    made := fun a ma la => by
      obtain ⟨o,here,s,there,align,kind,flags⟩ := binned_at a ma
      -- The COMMON symbol adds no flag that `.bss` doesn't have.
      have adds {i : Nat} (h : s.flags.val.testBit i = true ∨ ∃ q ∈ t.job.parts, (∀ a ∈ all, Loaded a → meant a ≠ q) ∧
          (∃ c ∈ all, Loaded c ∧ c.2.1 = a.2.1 ∧ out (meant c).block.id = out q.block.id) ∧ q.flags.testBit i = true) : o.flags.val.testBit i = true := by
        rcases h with yes | ⟨q,mq,no,⟨c,mc,_,same,near⟩,yes⟩
        · exact flags ▸ yes
        · obtain rfl := unbinned (inner mq) no
          rw [homes c mc,outs.2.2.2.2.2.1,same] at near
          rw [near] at there
          cases there
          rw [flags]
          rw [p5.2.2.1] at yes
          exact yes
      refine ⟨o,by rw [homes a ma]; exact here,by rw [homes a ma]; exact .refl _,⟨s,there,align,kind,fun i _ => ⟨fun yes => .inl (flags ▸ yes),adds⟩⟩,fun s' there' i _ => ?_⟩
      obtain rfl := Option.some.inj (there.symm.trans there')
      exact ⟨fun yes => .inl (flags ▸ yes),adds⟩
    members := fun k a ma => by
      obtain ⟨mem,eq⟩ := in_all ma; subst eq
      exact ⟨mem,all_loaded a mem,homes a mem⟩
    room := fun k o at_ => by
      obtain ⟨h0,h1,h2,_⟩ := held_
      rcases zero_loads k o at_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [h0]; exact ⟨by decide +kernel,fun x mx => by cases mx⟩
      · rw [h1]; exact ⟨by decide +kernel,fun x mx => by cases mx⟩
      · rw [h2]
        refine ⟨by decide +kernel,fun x mx => ?_⟩
        obtain rfl : x = .part (part 5) := by simpa [tail] using mx
        show (BaldStage.cargo (part 5)).2.align ∣ _
        rw [cargo_ p5]; decide +kernel
    tails := fun k x mx => by
      unfold tail at mx
      split at mx
      · obtain rfl := List.mem_singleton.mp mx
        show 0 < (BaldStage.cargo (part 5)).2.align
        rw [cargo_ p5]; decide
      · cases mx
    once := fun k => by
      obtain ⟨h0,h1,h2,h3⟩ := held_
      match k with
      | 0 => rw [h0]; simp
      | 1 => rw [h1]; simp
      | 2 => rw [h2]; simp
      | k + 3 => rw [h3]; exact .nil
    added := fun p c no => by
      obtain rfl := unbinned (inside p c.1) no
      refine ⟨_,by rw [outs.2.2.2.2.2.1]; rfl,.inr fun q mq near live => ?_,fun _ => p5.2.2.2.2.2.1,fun _ h => absurd rfl h,?_⟩
      rotate_left
      · unfold BaldStage.Lodges; rw [p5.2.2.1]; decide +kernel
      rw [outs.2.2.2.2.2.1] at near
      obtain ⟨o0,o1,o2,o3,o4,_,_⟩ := outs
      rcases parted (inner mq) with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [o0] at near; cases near
      · rw [o1] at near; cases near
      · unfold partPermissions; rw [p2.2.2.1]; rfl
      · rw [o3] at near; cases near
      · rw [o4] at near; cases near
      · unfold partPermissions; rw [p5.2.2.1]; rfl
    small := fun p mp c => by rw [common_only p (inner mp) c,p5.2.1]; decide
    commons := fun p mp c a ma _ => by
      obtain rfl := common_only p (inner mp) c
      rw [outs.2.2.2.2.2.1,homes a ma]
      exact places (P := fun a => 2 = a.2.1 ↔ a.1.called.val = OutputLookup.word ".bss") (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) a ma
    others := fun p mp q mq none_ left right => by
      have five : Common (part 5) := p5.2.2.2.2.2.2
      rcases none_ with no | no
      · obtain rfl := unbinned (inner mp) no
        obtain rfl := unbinned (inner mq) (left five)
        simp [Named.together]
      · obtain rfl := unbinned (inner mq) no
        obtain rfl := unbinned (inner mp) (right five)
        simp [Named.together]
    near := fun p mp no gone => absurd (unbinned (inner mp) gone ▸ p5.2.2.2.2.2.2) no
    lanes := fun p mp => by rw [none_] at mp; cases mp
    pools := fun k r mr => by cases mr
    generated := fun p _ _ => ⟨by simp [sections],by simp [sections],fun h => by cases h⟩
    merging := fun k h => absurd rfl h
    notes := fun k mk => by cases mk
    rooms := .nil
    whole := fun p mp h => by
      exfalso
      revert h
      rcases parted (inner mp) with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [p0.2.1,p0.2.2.1]; decide +kernel
      · rw [p1.2.1,p1.2.2.1]; decide +kernel
      · rw [p2.2.1,p2.2.2.1]; decide +kernel
      · rw [p3.2.1,p3.2.2.1]; decide +kernel
      · rw [p4.2.1,p4.2.2.1]; decide +kernel
      · rw [p5.2.1,p5.2.2.1]; decide +kernel }

/-- The place holds section `j` of file `k`. -/
def Real (k j : Nat) (p : Part) : Prop := ∃ b f, [first,second][k]? = some b ∧ Relr.Elf.Objects.readInfoAs 8 1 b = .ok f ∧
  header b f j = some ⟨j,true,p.flags,p.size,p.zeroFill,p.name⟩ ∧ p.block.id = j + LinkIndex.stride * k

theorem header_ {b f size} (h : rowsOf b f = headers size) : header b f 1 = some ⟨1,true,6,1,false,LinkReserved.ascii ".text"⟩ ∧
    header b f 2 = some ⟨2,true,3,1,false,LinkReserved.ascii ".data"⟩ ∧ header b f 3 = some ⟨3,true,3,size,true,LinkReserved.ascii ".bss"⟩ := by
  simpa [rowsOf,headers] using h

theorem real : Real 0 1 (meant all[0]) ∧ Real 0 2 (meant all[1]) ∧ Real 0 3 (meant all[2]) ∧ Real 1 1 (meant all[3]) ∧ Real 1 2 (meant all[4]) ∧
    Real 1 3 (meant all[5]) := by
  obtain ⟨a1,a2,a3⟩ := header_ read₁.2
  obtain ⟨b1,b2,b3⟩ := header_ read₂.2
  have make {k j b f p} {s : Shape} (at_ : [first,second][k]? = some b) (read : Relr.Elf.Objects.readInfoAs 8 1 b = .ok f) (has : Has p s)
      (h : header b f j = some ⟨j,true,s.flags,s.size,s.zero,s.title⟩) (id : s.id = j + LinkIndex.stride * k) : Real k j p := by
    obtain ⟨i,n,fl,sz,_,z,_⟩ := has
    exact ⟨b,f,at_,read,by rw [n,fl,sz,z]; exact h,i.trans id⟩
  exact ⟨make rfl read₁.1 p0 a1 rfl,make rfl read₁.1 p1 a2 rfl,make rfl read₁.1 p2 a3 rfl,make rfl read₂.1 p3 b1 rfl,make rfl read₂.1 p4 b2 rfl,
    make rfl read₂.1 ghost b3 rfl⟩

/-- What a row of the section table says. -/
theorem header_row {b f j} {h : Header} (at_ : header b f j = some h) : ∃ s st, s ∈ f.sections.toList ∧ f.sections[Relr.Elf.Objects.sectionNames b]? = some st ∧
    Relr.Elf.Objects.nameAt b st (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4) = .ok h.title ∧
    s.index = h.index ∧ Edited.lasting s = h.lasting ∧ s.flags = h.flags ∧ s.size = h.size ∧ (s.kind == 8) = h.zero := by
  simp only [header,described,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at at_
  obtain ⟨s,here,st,strings,n,named,rfl⟩ := at_
  refine ⟨s,st,?_,strings,?_,rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨low,rfl⟩ := Array.getElem?_eq_some_iff.mp here
    exact Array.mem_toList_iff.mpr (Array.getElem_mem low)
  · cases h : Relr.Elf.Objects.nameAt b st (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4) with
    | error => rw [h] at named; cases named
    | ok m => rw [h] at named; cases named; rfl

theorem Real.spot {k j p} (h : Real k j p) (low : j < 2^32) : spot p = (k,j) := by
  obtain ⟨_,_,_,_,_,id⟩ := h
  unfold ArrangeWitness.spot LinkIndex.stride at *
  rw [id]; ext <;> simp <;> omega

theorem Real.stands {k j p} (h : Real k j p) (file : k < 2) (low : j < 2^32) : BaldStage.Stands [first,second] match_ (ArrangeWitness.spot p) p := by
  rw [h.spot low]
  obtain ⟨b,f,at_,read,row,id⟩ := h
  obtain ⟨s,_,ms,_,_,index,lasts,_⟩ := header_row row
  refine ⟨?_,low,b,f,s,at_,read,ms,index,lasts⟩
  match k with
  | 0 => exact id
  | 1 => exact id
  | k + 2 => omega

theorem Real.described {k j p} (h : Real k j p) {files} (contents : Equivalence.Contents demand files) (input : Input) (same : input = decoded.1) (file : k < 2) :
    SectionIn files input p := by
  obtain ⟨b,f,at_,read,row,id⟩ := h
  obtain ⟨s,st,ms,strings,named,index,_,flags,size,zero⟩ := header_row row
  obtain ⟨_,members,rfl⟩ := contents
  cases members
  refine ⟨k,b,f,s,st,?_,by simpa [demand] using at_,read,ms,strings,by rw [index]; exact id,named,flags,size,zero⟩
  rw [same,files_]
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 => omega

variable {t : Target}

theorem reals : ∀ a ∈ all, ∃ k j, Real k j (meant a) ∧ k < 2 ∧ j < 2^32 := by
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := real
  exact places ⟨_,_,r0,by decide,by decide⟩ ⟨_,_,r1,by decide,by decide⟩ ⟨_,_,r2,by decide,by decide⟩ ⟨_,_,r3,by decide,by decide⟩
    ⟨_,_,r4,by decide,by decide⟩ ⟨_,_,r5,by decide,by decide⟩

theorem slot_row : ∀ a ∈ all, TableRows.Row sections match_ (meant a) a.2.1 a.2.2 := by
  obtain ⟨i0,i1,i2,i3,i4,_,i6⟩ := ids
  exact places ⟨0,1,_,by decide,i0,rfl,rfl,rfl⟩ ⟨0,2,_,by decide,i1,rfl,rfl,rfl⟩ ⟨0,3,_,by decide,i2,rfl,rfl,rfl⟩ ⟨1,1,_,by decide,i3,rfl,rfl,rfl⟩
    ⟨1,2,_,by decide,i4,rfl,rfl,rfl⟩ ⟨1,3,_,by decide,i6,rfl,rfl,rfl⟩

theorem unmerged {file sec pl n} (h : sections.placements file sec = some pl) : pl.checked_merge_map ≠ .ok (some n) := by
  have : pl.out_sec ≠ bald_output_apply_types.bald_layout_placement.PlacementTarget.MERGE := by
    simp only [sections] at h
    split at h <;> cases h <;> decide +kernel
  unfold bald_output_apply_types.bald_layout_placement.Placement.checked_merge_map
  simp [this]

theorem copied {p : Part} (mp : p ∈ t.job.parts ++ t.tls) : Copied sections match_ t p := ⟨mp,fun _ _ _ _ _ at_ h => absurd h (unmerged at_)⟩

theorem common_row {input : Input} (same : input = decoded.1) : CommonRows.Row sections binding input (part 5) 2 8 := by
  obtain ⟨d,found,is⟩ := Option.map_eq_some_iff.mp common
  exact ⟨1#u32,_,letters "c",d,List.mem_singleton.mpr rfl,rfl,rfl,by rw [same]; exact found,is.trans p5.1.symm⟩

theorem spots : all.map (fun a => ArrangeWitness.spot (meant a)) = [(0,1),(0,2),(0,3),(1,1),(1,2),(1,3)] := by
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := real
  show [ArrangeWitness.spot (meant all[0]),ArrangeWitness.spot (meant all[1]),ArrangeWitness.spot (meant all[2]),ArrangeWitness.spot (meant all[3]),
    ArrangeWitness.spot (meant all[4]),ArrangeWitness.spot (meant all[5])] = _
  rw [r0.spot (by decide),r1.spot (by decide),r2.spot (by decide),r3.spot (by decide),r4.spot (by decide),r5.spot (by decide)]

theorem by_number {r : Part} (mr : r ∈ decoded.2.1) : (r = part 0 ∧ r.block.id = 1) ∨ (r = part 1 ∧ r.block.id = 2) ∨ (r = part 2 ∧ r.block.id = 3) ∨
    (r = part 3 ∧ r.block.id = 8589934593) ∨ (r = part 4 ∧ r.block.id = 8589934594) ∨ (r = part 5 ∧ r.block.id = 863288492018) := by
  obtain ⟨i0,i1,i2,i3,i4,i5,_⟩ := ids
  rcases parted mr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl,i0⟩
  · exact .inr (.inl ⟨rfl,i1⟩)
  · exact .inr (.inr (.inl ⟨rfl,i2⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl,i3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,i4⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl,i5⟩))))

theorem own : ∀ a ∈ all, ∀ r ∈ decoded.2.1, r.block.id = (meant a).block.id → meant a = r := by
  obtain ⟨i0,i1,i2,i3,i4,_,i6⟩ := ids
  have make {p : Part} {n : Nat} (is : p.block.id = n) (h : ∀ r ∈ decoded.2.1, r.block.id = n → p = r) : ∀ r ∈ decoded.2.1, r.block.id = p.block.id → p = r :=
    fun r mr eq => h r mr (eq.trans is)
  refine places (make i0 ?_) (make i1 ?_) (make i2 ?_) (make i3 ?_) (make i4 ?_) (make i6 ?_) <;> intro r mr eq <;>
    rcases by_number mr with ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ <;> first | exact h.symm | exact absurd (n.symm.trans eq) (by decide)

theorem wanted_ : ∀ a ∈ all, (meant a).flags &&& 0x80000000 = 0 ∧ LinkObjects.isUnwind (meant a).name = false := by
  have make {p s} (has : Has p s) (h : s.flags &&& 0x80000000 = 0 ∧ LinkObjects.isUnwind s.title = false) : p.flags &&& 0x80000000 = 0 ∧ LinkObjects.isUnwind p.name = false := by
    rw [has.2.1,has.2.2.1]; exact h
  exact places (make p0 (by decide +kernel)) (make p1 (by decide +kernel)) (make p2 (by decide +kernel)) (make p3 (by decide +kernel)) (make p4 (by decide +kernel))
    (make ghost (by decide +kernel))

theorem before_ : (pieces meant (mine 2) []).map Prod.snd = [⟨1,1⟩,⟨1,0⟩] := by
  show [(BaldStage.cargo (part 2)).2,(BaldStage.cargo spare).2] = _
  rw [cargo_ p2,cargo_ ghost]; rfl

/-- **`Ran` holds for each program that fits the link.** -/
def ran (sel : Selects demand t) : ArrangeClaims.Ran demand [first,second] [] sections match_ binding t :=
  have inside := (program sel).1
  have input := (program sel).2.2
  have inner {p} (mp : p ∈ t.job.parts) : p ∈ decoded.2.1 := inside p (List.mem_append_left _ mp)
  have plainly : ∀ p ∈ t.job.parts, ¬((LinkArrays.family p.name).isSome ∨ LinkObjects.startup p.name p.flags = true) := fun p mp h => by
    revert h
    rcases parted (inner mp) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p0.2.1,p0.2.2.1]; decide +kernel
    · rw [p1.2.1,p1.2.2.1]; decide +kernel
    · rw [p2.2.1,p2.2.2.1]; decide +kernel
    · rw [p3.2.1,p3.2.2.1]; decide +kernel
    · rw [p4.2.1,p4.2.2.1]; decide +kernel
    · rw [p5.2.1,p5.2.2.1]; decide +kernel
  {
    out, last, all, meant, mine, tail, spot
    stands := fun a ma _ => by obtain ⟨k,j,r,l,s⟩ := reals a ma; exact r.stands l s
    visited := by
      have h : (all.map fun a => ArrangeWitness.spot (meant a)).Pairwise ConstructorOrder.earlier := by
        rw [spots]; unfold ConstructorOrder.earlier; decide
      exact (List.pairwise_map.mp h).imp fun h _ _ => h
    described := fun files contents a ma _ => by obtain ⟨k,j,r,l,_⟩ := reals a ma; exact r.described contents _ input l
    own := fun a ma _ r mr eq => own a ma r (inside r mr) eq
    wanted := fun a ma _ => ⟨(wanted_ a ma).1,(wanted_ a ma).2,rfl⟩
    kept := kept sel
    rows := fun k => .inl ⟨fun a ma => by rw [(in_all ma).2]; rfl,fun a ma => by obtain ⟨m,rfl⟩ := in_all ma; exact slot_row a m⟩
    small := fun p _ => by unfold out; split <;> [decide; split <;> decide]
    blocks := fun k => by
      by_cases two : k = 2
      · subst two
        refine ⟨[],[part 5],[],rfl,?_,fun q n mq => by simp at mq⟩
        rw [before_]
        intro e me
        simp only [List.map_cons,List.map_nil,cargo_ p5] at me
        obtain rfl : e = (part 5,8) := by simpa [RunPacking.pack,RunPacking.up] using me
        exact common_row input
      · exact ⟨[],[],[],by simp [tail,two],fun e me => by simp at me,fun q n mq => by simp at mq⟩
    zeros := fun p mp _ => copied (List.mem_append_left _ mp)
    held := fun p mp h => absurd h (plainly p mp)
    sorted := fun _ p mp h => absurd (.inl h) (plainly p mp)
    unsorted := fun k a ma _ => by rw [(in_all ma).2]; rfl }
end

theorem alike {p q : Part} (mp : p ∈ decoded.2.1) (mq : q ∈ decoded.2.1) (same : p.block.id = q.block.id) : p = q := by
  rcases by_number mp with ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ | ⟨h,n⟩ <;> rcases by_number mq with ⟨h',n'⟩ | ⟨h',n'⟩ | ⟨h',n'⟩ | ⟨h',n'⟩ | ⟨h',n'⟩ | ⟨h',n'⟩ <;>
    first | exact h.trans h'.symm | exact absurd (n.symm.trans (same.trans n')) (by decide)

theorem decodedJob_of {r : Request} {ms j} (valid_ : r.options.definitions = []) (members : r.members = .ok ms)
    (all_ : Sequence.inspectAll (Packing.ScriptLayout.rules r.options) r.regular = .ok ()) (read : parseWith r.regular ms r.gc r.options .reference = .ok j)
    (some_ : Sequence.inspectAll (Packing.ScriptLayout.rules r.options) (selectedMembers r.regular.length ms j.source.input) = .ok ()) : decodedJob r = .ok j := by
  unfold decodedJob
  rw [valid_,members]
  simp only [List.all_nil,Relr.Elf.need,ite_true,Bind.bind,Except.bind,pure,Except.pure,all_,read,some_]

/-- The reference selects a program, all of whose fields have targets. -/
theorem selects : ∃ t, Selects demand t ∧ Scanned t ∧ t.job.source.input = decoded.1 ∧
    ∃ start, (winners decoded.1).find (key demand.request.options.start.bytes) = some start ∧ t.job.start = start ∧
      (∀ p ∈ t.job.parts ++ t.tls, p ∈ alive false demand.request.options decoded.1 decoded.2.1 start ∧ p.block.unwind = false) ∧
      ∀ p ∈ decoded.2.1, p ∈ t.job.parts := by
  have h := chosen
  unfold reached at h
  split at h
  case h_2 => cases h
  rename_i j made
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨h,every⟩ := h
  have ran_ : parseWith [first,second] [] false demand.request.options .reference = .ok j := by
    unfold parseWith; rw [decodes]; exact made
  have look : ∀ {ε : Type} {m : Except ε Unit}, m.isOk = true → m = .ok () := by intro _ m ok; cases m with | error => cases ok | ok u => rfl
  have job : decodedJob demand.request = .ok j := decodedJob_of rfl rfl (look inspected) ran_ rfl
  have input : j.source.input = decoded.1 := by
    obtain ⟨_,_,_,same,_⟩ := selected made; exact same
  obtain ⟨none_,static,plain_,absent⟩ := boundless
  have resolves : Named.Resolves demand.request {} j := by
    refine ⟨rfl,decodes,static.symm,?_,rfl,decodes,rfl,(fun _ no => nomatch no),plain_.symm,job,by rw [input]⟩
    dsimp only
    rw [none_]
    exact ⟨rfl,absent.symm⟩
  obtain ⟨start,win,begins,_,_,parts⟩ := selected made
  refine ⟨_,.ordinary rfl resolves,⟨(parsed_plan ran_).sound,h,fun _ no => nomatch no⟩,input,start,win,begins,fun p mp => ?_,fun p mp => ?_⟩
  rotate_left
  · have mem : shape p ∈ (Named.unframed j).parts.map shape := by rw [every,← listed]; exact List.mem_map_of_mem mp
    obtain ⟨q,mq,same⟩ := List.mem_map.mp mem
    have inner := (program (.ordinary rfl resolves)).1 q (List.mem_append_left _ mq)
    rw [← alike inner mp (congrArg Shape.id same)]; exact mq
  have mp : p ∈ (Named.unframed j).parts ++ [] := mp
  rw [List.append_nil] at mp
  obtain ⟨mp,plain_⟩ := List.mem_filter.mp mp
  exact ⟨parts ▸ mp,by simpa using plain_⟩

/-! ## What the earlier stages say -/

def settings : Settings := ⟨LinkReserved.ascii "_start",[],[],false,false,{},[]⟩

theorem prepared {b : ByteArray} (h : still b = true) : Equivalence.Prepared {} b b := by
  unfold still at h
  split at h
  · rename_i t ran_; exact .edited (new := none) ran_
  · cases h

theorem same_files : SameFiles settings demand [first,second] match_ decoded.1 where
  length := rfl
  distinct := by decide
  same files contents k b n at_ slot := by
    obtain ⟨_,members,rfl⟩ := contents
    cases members
    have low : k < 2 := (List.getElem?_eq_some_iff.mp at_).1
    have : n = k := by
      match k with
      | 0 => cases slot; rfl
      | 1 => cases slot; rfl
      | k + 2 => omega
    subst this
    refine ⟨b,by simpa [demand] using at_,?_,fun f g rf rg => ?_⟩
    · match n with
      | 0 => cases at_; exact prepared stays.1
      | 1 => cases at_; exact prepared stays.2
      | n + 2 => omega
    · cases rf.symm.trans rg; exact Edited.Moved.refl rf
  small _ _ h := h
  selected n := by rw [files_]; simp [match_]
  ordered := by decide
  note := rfl
  identity _ _ _ no := nomatch no

/-! ## Bald's symbol tables -/

def symbol (n : Std.U32) (sect : Std.U16) (value size : Std.U64) : bald_output_apply_types.bald_elf_abi.Sym := ⟨n,16#u8,0#u8,sect,value,size⟩

def object (syms : List bald_output_apply_types.bald_elf_abi.Sym) (few : syms.length ≤ 3 := by decide) : Parsed Unit :=
  ⟨{ (by blank : bald_output_apply_types.bald_input_types.ObjectFile (σ := Unit)) with
      symbols := .from syms (by scalar_tac), first_global := 1#usize },fun _ => []⟩

/-- The symbols of the two objects, as Bald reads them. -/
def files : List (Parsed Unit) := [
  object [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,symbol 1#u32 1#u16 0#u64 0#u64,symbol 8#u32 0xfff2#u16 8#u64 8#u64],
  object [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,symbol 1#u32 1#u16 0#u64 0#u64]]

private theorem global_row {xs : List (List Nat × Nat)} {f : Relr.Elf.Objects.FileInfo} (all_ : spelt f = xs) {k : Nat} {s} (at_ : f.symbols[k]? = some s) :
    xs[k]? = some (s.name,s.binding) := by
  rw [← all_,spelt,List.getElem?_map,Array.getElem?_toList,at_]; rfl

/-- The global symbols of the files. -/
theorem uses {f k : Nat} {s : Relr.Elf.Objects.Symbol} (use : SameUse demand [first,second] match_ f k s) (global_ : s.binding ≠ 0) :
    f = 0 ∧ k = 1 ∧ s.name = LinkReserved.ascii "_start" ∨ f = 0 ∧ k = 2 ∧ s.name = joint ∨ f = 1 ∧ k = 1 ∧ s.name = LinkReserved.ascii "f" := by
  obtain ⟨files,old,new,a,g,n,⟨ms,group,rfl⟩,raw,slot,at_,_,readg,_,row⟩ := use.intro
  cases group
  match f with
  | 0 =>
    cases slot; cases at_
    have h := global_row symbols₁ (Except.ok.inj (readg.symm.trans read₁.1) ▸ row)
    match k with
    | 0 => simp [match_] at h; exact absurd h.2 global_
    | 1 => simp only [match_,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h; exact .inl ⟨rfl,rfl,h.1.symm⟩
    | 2 => simp only [match_,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h; exact .inr (.inl ⟨rfl,rfl,h.1.symm⟩)
    | k + 3 => simp [match_] at h
  | 1 =>
    cases slot; cases at_
    have h := global_row symbols₂ (Except.ok.inj (readg.symm.trans read₂.1) ▸ row)
    match k with
    | 0 => simp [match_] at h; exact absurd h.2 global_
    | 1 => simp only [match_,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h; exact .inr (.inr ⟨rfl,rfl,h.1.symm⟩)
    | k + 2 => simp [match_] at h
  | f + 2 => simp at raw

theorem winner {n : String} {id v z : Nat} (h : won decoded n = some (id,v,z)) : ∃ d, oracle decoded.1 (key (LinkReserved.ascii n)) = some d ∧ d.sectionId = id ∧ d.value = v ∧ d.size = z := by
  obtain ⟨d,found,is⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at is
  exact ⟨d,found,is.1,is.2.1,is.2.2⟩

private theorem number {syms few} {s} (at_ : syms[1]? = some s) (sect : s.st_shndx = 1#u16) :
    bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx (object syms few).file 1#usize = ok 1#u32 := by
  have at_ : (object syms few).file.symbols.index_usize 1#usize = ok s := by simp [Slice.index_usize,object,at_]
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx
  rw [at_]
  simp [bald_output_apply_types.bald_elf_types.SHN_XINDEX,sect]
  rfl

theorem bound : Bound demand [first,second] files match_ binding demand.request.options decoded.1 decoded.2.1 where
  names f k s use global_ := by
    obtain ⟨w0,w1,w2⟩ := names
    rcases uses use global_ with ⟨rfl,rfl,named⟩ | ⟨rfl,rfl,named⟩ | ⟨rfl,rfl,named⟩
    · obtain ⟨d,found,id,v,z⟩ := winner w0
      exact ⟨_,rfl,.inl ⟨d,by rw [named]; exact found,_,_,1#usize,1#u32,rfl,rfl,rfl,number rfl rfl,v,.inl ⟨id,z⟩⟩⟩
    · obtain ⟨d,found,id,v,z⟩ := winner w1
      refine ⟨_,rfl,.inl ⟨d,by rw [named]; exact found,v,z,by rw [id,named]; decide +kernel,part 5,List.getElem_mem _,p5.1.trans id.symm,p5.2.2.2.1,p5.2.2.2.2.2.1,?_⟩⟩
      rw [p5.2.2.2.2.1]; rfl
    · obtain ⟨d,found,id,v,z⟩ := winner w2
      exact ⟨_,rfl,.inl ⟨d,by rw [named]; exact found,_,_,1#usize,1#u32,rfl,rfl,rfl,number rfl rfl,v,.inl ⟨id,z⟩⟩⟩
  undefined _ g mem weak := by
    simp only [binding,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rcases weak with h | h <;> cases h
  own _ is := by
    obtain ⟨g,here,def_,_⟩ := is
    simp only [binding,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl <;> cases def_
  groups f sec _ _ := by rw [unlost]; simp [binding]

theorem live_ : Live demand files demand.request.options match_ (fun _ _ => true) decoded.1 decoded.2.1 where
  kept _ _ _ _ _ _ _ _ _ _ := rfl
  extra gc := nomatch gc

/-- The reference selects a program, and stages 80 to 82 describe it. -/
theorem known : ∃ t, Knows settings demand [first,second] files match_ binding (fun _ _ => true) t ∧ Scanned t ∧ ∀ p ∈ decoded.2.1, p ∈ t.job.parts := by
  obtain ⟨t,sel,scanned,input,start,win,begins,parts,every⟩ := selects
  exact ⟨t,⟨sel,demand.request.options,decoded.1,decoded.2.1,.plain,⟨⟨[],decoded.2.2,rfl,decodes⟩⟩,input,same_files,bound,live_,start,win,begins,parts⟩,scanned,every⟩

section
open LinkReference.Equivalence (Contents Contribution Contributes Separate)

/-- The sections that take memory. -/
def loads : List Header := [⟨1,true,6,1,false,LinkReserved.ascii ".text"⟩,⟨2,true,3,1,false,LinkReserved.ascii ".data"⟩,⟨3,true,3,1,true,LinkReserved.ascii ".bss"⟩,
  ⟨3,true,3,0,true,LinkReserved.ascii ".bss"⟩]

theorem loaded {files x} (contents : Contents demand files) (h : Contributes files decoded.1 x) : ∃ e ∈ loads, x.name = e.title ∧ x.header.flags = e.flags ∧
    x.header.size = e.size := by
  obtain ⟨k,b,f,st,_,at_,read,mem,load,strings,named,_⟩ := h
  obtain ⟨_,members,rfl⟩ := contents
  cases members
  have find {n} (all_ : closed b f = true) (rows : rowsOf b f = headers n) (sub : ∀ e, some e ∈ headers n → e ∈ loads) :
      ∃ e ∈ loads, x.name = e.title ∧ x.header.flags = e.flags ∧ x.header.size = e.size := by
    have h := List.all_eq_true.mp all_ x.header (Array.mem_toList_iff.mpr mem)
    simp only [Bool.or_eq_true,beq_iff_eq,load,false_or,List.contains_iff_mem,rows] at h
    have is : described b f x.header = some ⟨x.header.index,Edited.lasting x.header,x.header.flags,x.header.size,x.header.kind == 8,x.name⟩ := by
      have named := (Nat.mul_comm 64 x.header.index) ▸ named
      simp only [described,strings,named,Except.toOption,Option.bind_eq_bind,Option.bind_some]
    rw [is] at h
    exact ⟨_,sub _ h,rfl,rfl,rfl⟩
  match k with
  | 0 => cases at_; cases read₁.1.symm.trans read; exact find closed₁ read₁.2 (by intro e me; simp [headers] at me; simp [loads]; tauto)
  | 1 => cases at_; cases read₂.1.symm.trans read; exact find closed₂ read₂.2 (by intro e me; simp [headers] at me; simp [loads]; tauto)
  | k + 2 => simp [demand] at at_

/-- Inputs that share an output section agree with each other. -/
theorem separate {files} (contents : Contents demand files) : Separate false files decoded.1 := by
  have pair {P : List Nat → Nat → Nat → List Nat → Nat → Nat → Prop} (all_ : ∀ a ∈ loads, ∀ b ∈ loads, P a.title a.flags a.size b.title b.flags b.size) :
      ∀ x y, Contributes files decoded.1 x → Contributes files decoded.1 y → P x.name x.header.flags x.header.size y.name y.header.flags y.header.size := by
    intro x y hx hy
    obtain ⟨a,ma,n,f,s⟩ := loaded contents hx
    obtain ⟨b,mb,n',f',s'⟩ := loaded contents hy
    rw [n,f,s,n',f',s']; exact all_ a ma b mb
  have single {P : List Nat → Nat → Nat → Prop} (all_ : ∀ a ∈ loads, P a.title a.flags a.size) : ∀ x, Contributes files decoded.1 x → P x.name x.header.flags x.header.size :=
    fun x h => pair (P := fun a b c _ _ _ => P a b c) (fun a ma _ _ => all_ a ma) x x h h
  exact {
    access := pair (P := fun n f _ n' f' _ => Named.outputName n = Named.outputName n' → (f ||| Named.usual n) &&& 5 &&& 1 ≠ 0 → (f' ||| Named.usual n') &&& 5 &&& 4 = 0) (by decide +kernel)
    threads := pair (P := fun n f _ n' f' _ => Named.outputName n = Named.outputName n' → f &&& 0x400 = f' &&& 0x400) (by decide +kernel)
    commons := single (P := fun n f _ => Named.outputName n ∈ [".bss",".lbss"].map LinkReserved.ascii → f &&& 0x400 = 0) (by decide +kernel)
    spare := pair (P := fun n f s n' f' s' => Named.outputName n = Named.outputName n' → (s = 0 ∨ false = true) → s' ≠ 0 →
      (f ||| Named.usual n) &&& 5 &&& ((f' ||| Named.usual n') &&& 5) = (f ||| Named.usual n) &&& 5) (by decide +kernel)
    routines := fun x h m => absurd m (single (P := fun n _ _ => n ∉ [".init",".fini"].map LinkReserved.ascii) (by decide +kernel) x h)
    traces := single (P := fun n _ _ => ¬Equivalence.Traced n) (by unfold Equivalence.Traced; decide +kernel)
    arrays := fun x h m => absurd m (single (P := fun n _ _ => ¬(LinkArrays.family n).isSome) (by decide +kernel) x h) }

/-- **What stage 83 assumes of `arrange` holds for every program that the reference can select for this link.** -/
theorem example_runs {t : Target} (sel : Selects demand t) : Nonempty (ArrangeClaims.Ran demand [first,second] [] sections match_ binding t) := ⟨ran sel⟩

/-- **The assumptions of stage 83 hold together for this link**, and give its layout. -/
theorem example_holds : ∃ t, Knows settings demand [first,second] files match_ binding (fun _ _ => true) t ∧ Scanned t ∧ ∃ seat row,
    BaldStage.Binned demand [] sections match_ binding t seat row := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have contents : Contents demand [first,second] := ⟨[],rfl,rfl⟩
  have separate_ : Separate demand.request.gc [first,second] t.job.source.input := by rw [(program knows.selects).2.2]; exact separate contents
  have inside {n} (low : n < 6) : part n low ∈ t.job.parts ++ t.tls := List.mem_append_left _ (every _ (List.getElem_mem _))
  refine ⟨t,knows,scanned,_,_,binned_of_rows (BinDelivers.rows_of_delivered ((ran knows.selects).delivered knows scanned contents separate_ ?_))⟩
  exact places (P := fun a => BinDelivers.Loaded a → meant a ∉ t.job.parts ++ t.tls → (meant a).size = 0 ∨ (meant a).flags &&& 5 = 0 ∨
      demand.request.gc = true ∧ LinkObjects.startup (meant a).name (meant a).flags = false)
    (fun _ no => absurd (inside (by decide)) no) (fun _ no => absurd (inside (by decide)) no) (fun _ no => absurd (inside (by decide)) no)
    (fun _ no => absurd (inside (by decide)) no) (fun _ no => absurd (inside (by decide)) no) (fun _ _ => .inl ghost.2.2.2.1)

#print axioms example_runs
#print axioms example_holds
end
end
end ArrangeWitness
