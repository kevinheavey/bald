import MachoSlotPlan
import MachoOctets
import MachoLinkBaldStage

/-! Bald's rows for dyld as the requests of the claim about Mach-O links. -/
open Aeneas Aeneas.Std Result bald_macho_finish_dyld
open MachoSlotRows MachoSlotNamed MachoSlotMerge MachoSlotPlan
open MachoLink (Origin Pointer)
open MachoLink.Bald (Order Requests Bound)
open MachoOctets (octets)
namespace MachoSlotRequests
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def textOf (v : List Std.U8) : String := MachoLink.Image.letters (octets v)

/-- The address of a row's field. -/
def placeOf (s : SlotSegments) (seg : bald_macho_ids.OutputSegmentId) (off : Std.U64) : Nat := (spot s seg.val off.val).getD 0

/-- Where dyld looks for a name. -/
def originOf (library : bald_macho_ids.DylibOrdinal) : Origin := match MachoLink.Image.origin library.val with
  | .ok o => o
  | .error _ => .self

theorem everywhere_is : originOf everywhere = .weak := by
  have : everywhere.val = -3 := by
    unfold everywhere
    simp only [bald_macho_types.BIND_SPECIAL_DYLIB_WEAK_LOOKUP]
    rfl
  unfold originOf
  rw [this]; rfl

def boundOf (s : SlotSegments) (r : bald_macho_opcodes.Bind) : Bound :=
  ⟨placeOf s r.seg r.seg_off,textOf r.name.val,r.addend.val,originOf r.dylib_ordinal,r.weak⟩

def sharedOf (s : SlotSegments) (r : bald_macho_opcodes.WeakBind) : MachoLink.Bald.Shared := ⟨placeOf s r.seg r.seg_off,textOf r.name.val,r.addend.val⟩

/-- Bald's rows as requests. -/
def requests (s : SlotSegments) (rebases : List bald_macho_opcodes.Rebase) (binds : List bald_macho_opcodes.Bind) (weak : List bald_macho_opcodes.WeakBind) : Requests :=
  ⟨rebases.map fun r => placeOf s r.seg r.seg_off,binds.map (boundOf s),weak.map (sharedOf s)⟩

/-- What a reader finds for the rows of each of the three older tables. -/
def slidePointer (s : SlotSegments) (now : Nat → Int) (r : bald_macho_opcodes.Rebase) : Pointer := Requests.slide now (placeOf s r.seg r.seg_off)
def bindPointer (s : SlotSegments) (r : bald_macho_opcodes.Bind) : Pointer :=
  { address := placeOf s r.seg r.seg_off, word := .bind (originOf r.dylib_ordinal) (textOf r.name.val) r.addend.val r.weak }
def weakPointer (s : SlotSegments) (r : bald_macho_opcodes.WeakBind) : Pointer :=
  { address := placeOf s r.seg r.seg_off, word := .bind .weak (textOf r.name.val) r.addend.val false, stage := .shared }

/-- **What the encodings hold are the requests in one of the two forms.** -/
theorem encoded_is {par : bald_par.Par} {input : DyldInput} {text q} {binds : List bald_macho_opcodes.Bind} {fixups} (h : Encoded par input text q binds fixups)
    (s : SlotSegments) (now : Nat → Int) {weak : String → Bool} (pie : input.mode.no_pie = false)
    (names : ∀ r ∈ binds, weak (textOf r.name.val) = (decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) r.name)) :
    match fixups with
    | .Chained r => ∃ v planned, ChainedRows input q binds v.val ∧ plan_chained par v q.rebases input.image.layout text input.image.base = ok planned ∧ (∀ x, r = .Ok x → planned = .Ok x.planned ∧ x.layout = input.image.layout ∧ x.text_segment = text ∧ x.base = input.image.base ∧ x.page = input.image.page) ∧
        (∀ r ∈ v.val, (∃ b ∈ binds, r = if decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) b.name then { b with dylib_ordinal := everywhere } else b) ∨ ∃ w ∈ q.weak_binds.val, r = asBind everywhere w) ∧
        q.rebases.val.map (slidePointer s now)++v.val.map (bindPointer s) = (requests s q.rebases.val binds q.weak_binds.val).chained now weak
    | .Classic r b w => ∃ rs bs ws width, ClassicRows input q binds rs.val bs.val ws.val ∧ (∀ r ∈ rs.val, r ∈ q.rebases.val ∨ ∃ w ∈ q.weak_binds.val, r = asRebase w) ∧ bs.val = binds ∧
        (∀ r ∈ ws.val, r ∈ q.weak_binds.val ∨ ∃ b ∈ binds, r = asWeak b) ∧ (bald_macho_core.Arch.is_64 input.mode.arch = ok true → width = .Bits64) ∧ bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs width = ok (.Ok r) ∧ bald_macho_finish_dyld.bald_macho_dyld.encode_bind bs = ok (.Ok b) ∧
        bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind ws input.context.strong_overrides = ok (.Ok w) ∧
        rs.val.map (slidePointer s now)++bs.val.map (bindPointer s)++ws.val.map (weakPointer s) = (requests s q.rebases.val binds q.weak_binds.val).classic now weak := by
  cases fixups with
  | Chained r =>
    obtain ⟨_,v,planned,run,is,rows⟩ := h
    refine ⟨v,planned,rows,run,is,fun r m => ?_,?_⟩
    all_goals unfold ChainedRows at rows
    · rw [rows] at m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨b,there,rfl⟩ := List.mem_map.mp m
        exact .inl ⟨b,there,rfl⟩
      · obtain ⟨w,there,rfl⟩ := List.mem_map.mp m
        exact .inr ⟨w,there,rfl⟩
    rw [rows]
    simp only [Requests.chained,requests,List.map_append,List.map_map,List.append_assoc]
    refine congrArg₂ (·++·) rfl (congrArg₂ (·++·) (List.map_congr_left fun r m => ?_) (List.map_congr_left fun r m => ?_))
    · simp only [Function.comp_apply,← names r m,boundOf]
      split <;> rename_i c <;> simp [c,bindPointer,everywhere_is]
    · simp only [Function.comp_apply,bindPointer,asBind,everywhere_is,sharedOf]
  | Classic r b w =>
    obtain ⟨_,rs,bs,ws,width,⟨e1,e2,e3⟩,rest⟩ := h
    refine ⟨rs,bs,ws,width,⟨e1,e2,e3⟩,fun r m => ?_,e2,fun r m => ?_,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2,?_⟩
    · rw [e1,pie] at m
      simpa [eq_comm] using m
    · rw [e3] at m
      rcases List.mem_append.mp m with m | m
      · exact .inl m
      · obtain ⟨b,there,rfl⟩ := List.mem_map.mp m
        exact .inr ⟨b,(List.mem_filter.mp there).1,rfl⟩
    rw [e1,e2,e3,pie]
    simp only [Requests.classic,requests,List.map_append,List.map_map,Bool.false_eq_true,ite_false,List.append_assoc,List.filter_map]
    refine congrArg₂ (·++·) rfl (congrArg₂ (·++·) rfl (congrArg₂ (·++·) rfl (congrArg₂ (·++·) rfl ?_)))
    rw [show (binds.filter ((fun b => weak b.name) ∘ boundOf s)) = binds.filter fun r => decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) r.name from
      List.filter_congr fun r m => names r m]
    rfl
#print axioms encoded_is

open Classical in
/-- The name that a number stands for. -/
noncomputable def nameOf (t : bald_macho_names.NameTable) (n : bald_macho_names.NameId) : String :=
  if h : ∃ c, bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index t n = ok c then textOf h.choose.val else ""

theorem called_is {t n text} (h : Called t n text) : textOf text = nameOf t n := by
  obtain ⟨c,run,rfl⟩ := h
  have ex : ∃ c, bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index t n = ok c := ⟨c,run⟩
  unfold nameOf
  rw [dite_eq_left ex]
  rw [← ParFold.same (run.symm.trans ex.choose_spec)]

/-- The slots that the linker fills by way of dyld, each with what it asks for. -/
noncomputable def cells (input : DyldInput) (size : Std.U64) : List (Nat × Order) :=
  let f := input.fixups
  let t := input.context.names
  let weak := among input.context.weak_defs
  let named (p : bald_macho_names.NameId × Std.U64) : Prop := weak p.1 = true
  open Classical in
  ((slotsOf f.imports |>.filter (weak ·.1)).map fun p => (p.2.val,.share (nameOf t p.1) 0))++
  ((f.tlvp_rebases.val.map (·.2)++f.local_got_rebases.val).filter fun z => decide (¬ ∃ p ∈ slotsOf f.imports, named p ∧ p.2 = z)).map (fun z => (z.val,.slide))++
  f.got_names.val.zipIdx.map (fun n => (f.got_addr.val+n.2*size.val,.bind (nameOf t n.1) 0))++
  f.tlvp_imports.val.map fun p => (f.tlvp_addr.val+p.1.val*8,.bind (nameOf t p.2) 0)

private theorem alike {α β γ : Type} {R : α → β → Prop} {f : β → γ} {g : α → γ} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (each : ∀ x y, x ∈ xs → R x y → f y = g x) : ys.map f = xs.map g := by
  induction h with
  | nil => rfl
  | cons one _ ih =>
    rw [List.map_cons,List.map_cons,each _ _ List.mem_cons_self one,ih fun x y m => each x y (List.mem_cons_of_mem _ m)]

/-- **The requests are those for the pointers of the inputs and those for the slots.** -/
theorem table_is {par : bald_par.Par} {input : DyldInput} {self : Slots} {size p q} {binds : List bald_macho_opcodes.Bind}
    (h : Merged par input self size p q binds) (pie : input.mode.no_pie = false) (names : self.names = input.context.names)
    (inside : ∀ z o, (z,o) ∈ cells input size → Inside self.segments z) :
    (requests self.segments q.rebases.val binds q.weak_binds.val).table.Perm
      ((requests self.segments p.rebases.val (p.direct_binds.val.map (·.bind)) p.weak_binds.val).table++cells input size) := by
  obtain ⟨_,shares,slides⟩ := h.own
  obtain ⟨ws,w1,w2⟩ := shares
  obtain ⟨rs,r1,r2⟩ := slides
  obtain ⟨gs,ts,b1,g2,t2⟩ := h.others
  rw [pie] at r2
  simp only [Bool.false_eq_true,ite_false] at r2
  have at_ {z : Nat} {seg off} (h : Inside self.segments z → spot self.segments seg off = some z) (i : Inside self.segments z) :
      (spot self.segments seg off).getD 0 = z := by rw [h i]; rfl
  have e1 : (ws.map (sharedOf self.segments)).map (fun s => ((s.address,.share s.name s.addend) : Nat × Order)) =
      (slotsOf input.fixups.imports |>.filter (among input.context.weak_defs ·.1)).map fun p => (p.2.val,.share (nameOf input.context.names p.1) 0) := by
    rw [List.map_map]
    refine alike w2 fun x y m r => ?_
    have i := inside x.2.val (.share (nameOf input.context.names x.1) 0) (by
      simp only [cells,List.mem_append]; exact .inl (.inl (.inl (List.mem_map.mpr ⟨x,m,rfl⟩))))
    simp only [Function.comp_apply,sharedOf,placeOf,at_ r.spot i,called_is r.text,names,r.addend]
  have e2 : (rs.map fun r => placeOf self.segments r.seg r.seg_off).map (fun z => ((z,.slide) : Nat × Order)) =
      ((input.fixups.tlvp_rebases.val.map (·.2)++input.fixups.local_got_rebases.val).filter fun z =>
        decide (¬ ∃ p ∈ slotsOf input.fixups.imports, among input.context.weak_defs p.1 = true ∧ p.2 = z)).map fun z => (z.val,.slide) := by
    rw [List.map_map]
    refine alike r2 fun x y m r => ?_
    have i := inside x.val .slide (by simp only [cells,List.mem_append]; exact .inl (.inl (.inr (List.mem_map.mpr ⟨x,m,rfl⟩))))
    simp only [Function.comp_apply,placeOf,at_ r.spot i]
  have e3 : (gs.map (boundOf self.segments)).map (fun b => ((b.address,.bind b.name b.addend) : Nat × Order)) =
      input.fixups.got_names.val.zipIdx.map fun n => (input.fixups.got_addr.val+n.2*size.val,.bind (nameOf input.context.names n.1) 0) := by
    rw [List.map_map]
    refine alike g2 fun x y m r => ?_
    have i := inside _ (.bind (nameOf input.context.names x.1) 0) (by simp only [cells,List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨x,m,rfl⟩)))
    simp only [Function.comp_apply,boundOf,placeOf,at_ r.spot i,called_is r.text,names,r.addend]
  have e4 : (ts.map (boundOf self.segments)).map (fun b => ((b.address,.bind b.name b.addend) : Nat × Order)) =
      input.fixups.tlvp_imports.val.map fun p => (input.fixups.tlvp_addr.val+p.1.val*8,.bind (nameOf input.context.names p.2) 0) := by
    rw [List.map_map]
    refine alike t2 fun x y m r => ?_
    have i := inside _ (.bind (nameOf input.context.names x.2) 0) (by simp only [cells,List.mem_append]; exact .inr (List.mem_map.mpr ⟨x,m,rfl⟩))
    simp only [Function.comp_apply,boundOf,placeOf,at_ r.spot i,called_is r.text,names,r.addend]
  classical
  rw [List.perm_iff_count]
  intro x
  simp only [Requests.table,requests,cells,w1,r1,b1,List.map_append,e1,e2,e3,e4,List.count_append]
  omega
#print axioms table_is
end MachoSlotRequests
