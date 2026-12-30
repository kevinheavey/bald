import MachoSlotRequests
import MachoSlotTables

/-! The stage `Pointers` of the claim about Mach-O links, for Bald. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_macho_finish_dyld
open MachoSlotRows MachoSlotNamed MachoSlotMerge MachoSlotPlan MachoSlotRequests MachoSlotTables
open MachoLink (View Referent Piece Fixup)
open MachoLink.Meaning (Link Seen Image seen source)
open MachoLink.Bald (Selected Order Pointed Added Stored)
namespace MachoSlotStage
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false

/-- What the tables say of the names of other images. `weak` says for which of them dyld searches all images. -/
structure Tables (input : DyldInput) (l : Link) (v : View) (libraries : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (weak : String → Bool) : Prop where
  known : ∀ n g w, bald_macho_name_map.NameMap.get libraries n = ok (some g) → bald_macho_name_map.NameSet.contains input.context.weak_imports n = ok w →
    let name_ := nameOf input.context.names n
    ∃ p, l.job.resolved.home (.global name_) = .outside p ∧ source v (originOf g) = l.supplier p ∧ w = l.optional name_ ∧ weak name_ = p.weak
  searched : ∀ text : alloc.vec.Vec Std.U8, weak (textOf text.val) = (decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) text)
  /-- The slots are for names that have a library. -/
  gots : ∀ n ∈ input.fixups.got_names.val, ∃ g, bald_macho_name_map.NameMap.get libraries n = ok (some g)
  threads : ∀ p ∈ input.fixups.tlvp_imports.val, ∃ g, bald_macho_name_map.NameMap.get libraries p.2 = ok (some g)
  /-- dyld knows three special libraries. -/
  special : ∀ n g, bald_macho_name_map.NameMap.get libraries n = ok (some g) → -3 ≤ g.val
  clean : ∀ n text, Called input.context.names n text → 0#u8 ∉ text

/-- What `collect_pointers` returns for the pointers of the inputs. -/
structure Inputs (input : DyldInput) (place : SlotSegments) (libraries : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (x : Selected) (l : Link)
    (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (p : bald_macho_link_util.DataPointers) : Prop where
  rows : Pointed x l s im places (requests place p.rebases.val (p.direct_binds.val.map (·.bind)) p.weak_binds.val).table
  names : ∀ r ∈ p.direct_binds.val, ∃ n, Called input.context.names n r.bind.name.val ∧
    bald_macho_name_map.NameMap.get libraries n = ok (some r.bind.dylib_ordinal) ∧ bald_macho_name_map.NameSet.contains input.context.weak_imports n = ok r.bind.weak
  /-- Each pointer is in one segment, and its name ends where C says. -/
  rebases : ∀ r ∈ p.rebases.val, Whole place r.seg.val r.seg_off.val
  binds : ∀ r ∈ p.direct_binds.val, Whole place r.bind.seg.val r.bind.seg_off.val
  weak : ∀ r ∈ p.weak_binds.val, Whole place r.seg.val r.seg_off.val ∧ 0#u8 ∉ r.name.val

def segmentsOf (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) : SlotSegments :=
  { data := alloc.vec.Vec.deref input.image.layout.data_segs, text, base := input.image.base }

/-- **The image holds what was encoded.** The older tables are in the file, where the header says. A reader finds the rows of the chains. -/
def Holds (par : bald_par.Par) (input : DyldInput) (file : ByteArray) (v : View) (now : Nat → Int) (text : bald_macho_ids.OutputSegmentId) :
    FixupBlobs (core.result.Result ChainedInput anyhow.Error) → Prop
  | .Chained r => ∀ (rs : alloc.vec.Vec bald_macho_opcodes.Rebase) (bs : alloc.vec.Vec bald_macho_opcodes.Bind) planned,
      plan_chained par bs rs input.image.layout text input.image.base = ok planned → (∀ x, r = .Ok x → planned = .Ok x.planned) →
      v.pointers.toList.Perm (rs.val.map (slidePointer (segmentsOf input text) now)++bs.val.map (bindPointer (segmentsOf input text)))
  | .Classic r b w => ∃ d, Filed file d v (segmentsOf input text) now r.val b.val w.val ∧
      ∀ rs bs ws, bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs .Bits64 = ok (.Ok r) → bald_macho_finish_dyld.bald_macho_dyld.encode_bind bs = ok (.Ok b) →
        bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind ws input.context.strong_overrides = ok (.Ok w) →
        Small rs.val bs.val ws.val input.context.strong_overrides.val ∧
          ∀ r ∈ rs.val, ∃ q, d.view.position (placeOf (segmentsOf input text) r.seg r.seg_off) 8 = some q ∧ q+8 ≤ file.size

/-- A slot that is in a segment is there as a whole. -/
theorem whole {s : SlotSegments} {seg off z : Nat} (at_ : spot s seg off = some z)
    (room : ∀ d ∈ s.data.val, d.vmaddr.val ≤ z → z < d.vmaddr.val+d.vmsize.val → z+8 ≤ d.vmaddr.val+d.vmsize.val) : Whole s seg off := by
  unfold spot at at_
  split at at_
  · rename_i past
    obtain ⟨d,there,at_⟩ := Option.bind_eq_some_iff.mp at_
    split at at_
    · cases at_
      have := room d (List.mem_of_getElem? there) (by omega) (by omega)
      exact ⟨past,d,there,by omega⟩
    · cases at_
  · cases at_

private theorem chosen {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => intro y m; cases m
  | cons one _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨x,m,r⟩ := ih y m
      exact ⟨x,List.mem_cons_of_mem _ m,r⟩

/-- **Bald asks dyld for the pointers that the claim wants**, also for the cells and for tables of functions. -/
theorem pointers_right {par : bald_par.Par} {input : DyldInput} {out : DyldPlan} (run : plan par input = ok (.Ok out))
    (dyld : bald_macho_core.OutputMode.has_dyld input.mode.output = ok true) (flat : input.context.interposable.len = 0#usize) (pie : input.mode.no_pie = false)
    (rooms : ∀ text size, text.val ≤ 1 → bald_macho_core.Arch.ptr_size input.mode.arch = ok size → Rooms input text size ∧
      ∀ z o, (z,o) ∈ cells input size → Inside (segmentsOf input text) z ∧
        ∀ d ∈ input.image.layout.data_segs.val, d.vmaddr.val ≤ z → z < d.vmaddr.val+d.vmsize.val → z+8 ≤ d.vmaddr.val+d.vmsize.val)
    (wide : bald_macho_core.Arch.is_64 input.mode.arch = ok true) (strong : ∀ x ∈ input.context.strong_overrides.val, 0#u8 ∉ x.val)
    {x : Selected} {l : Link} {b : ByteArray} {v : View} {c : MachoLink.Runtime.Contents} {im : Image} {now : Nat → Int} {weak : String → Bool}
    {own : List (Nat × Order)} {cs : List (Nat × Referent × Option String)}
    {places : Nat → Piece × Nat × Fixup → Prop} (plain : l.job.arch ≠ .arm64e) (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p)
    (tables : ∀ libraries, librariesOf input = ok libraries → Tables input l v libraries weak)
    (inputs : ∀ text libraries p, text.val ≤ 1 → librariesOf input = ok libraries →
      bald_macho_link_util.collect_pointers par (pointersFor input text libraries) = ok (.Ok p) → Inputs input (segmentsOf input text) libraries x l (seen b v c) im places p)
    (added : ∀ size, bald_macho_core.Arch.ptr_size input.mode.arch = ok size → Added x l (seen b v c) im places now (cells input size) own cs)
    (stored : Stored l (seen b v c) im places now) (holds : ∀ text, text.val ≤ 1 → Holds par input b v now text out.fixups) :
    l.Pointers (seen b v c) im ∧ (∀ z r via, (z,r,via) ∈ cs → l.Cell (seen b v c) im r z via) ∧ ∀ z f, places z f → f ∈ l.runs 9 ++ l.runs 0xa →
      (∃ renamed y stored, l.field (seen b v c) im f.1 f.2.1 0 f.2.2 { renamed } = .ok (.pointer y) ∧ MachoLink.Bald.Settled l f.2.1 f.2.2 y ∧
        CoreLink.field f.1.data f.2.2.offset 8 = .ok stored) →
      (seen b v c).words z ∈ l.starts (seen b v c) im f := by
  obtain ⟨text,signed,libraries,size,p,q,binds,low,libs,size_,merged,encoded⟩ := plan_is run dyld flat fun text size h h' => (rooms text size h h').1
  obtain ⟨_,inside⟩ := rooms text size low size_
  have tables := tables libraries libs
  have inputs := inputs text libraries p low libs merged.collected
  have added := added size size_
  have table := table_is merged pie rfl fun z o m => (inside z o m).1
  obtain ⟨rowed,once⟩ := MachoLink.Bald.rowed inputs.rows added table stored
  -- Each request by name is for a name of the tables.
  have names : ∀ r ∈ binds, ∃ n, Called input.context.names n r.name.val ∧ bald_macho_name_map.NameMap.get libraries n = ok (some r.dylib_ordinal) ∧
      bald_macho_name_map.NameSet.contains input.context.weak_imports n = ok r.weak := by
    obtain ⟨gs,ts,is,g2,t2⟩ := merged.others
    have slot {z n r} (h : Binds (slotsFor input text signed libraries) z n r) (has : ∃ g, bald_macho_name_map.NameMap.get libraries n = ok (some g)) :
        ∃ n, Called input.context.names n r.name.val ∧ bald_macho_name_map.NameMap.get libraries n = ok (some r.dylib_ordinal) ∧
          bald_macho_name_map.NameSet.contains input.context.weak_imports n = ok r.weak := by
      obtain ⟨g,get⟩ := has
      obtain ⟨o,get',is⟩ := h.library
      cases ParFold.same (get.symm.trans get')
      exact ⟨n,h.text,by rw [is]; exact get,h.optional⟩
    intro r m
    rw [is] at m
    simp only [List.mem_append,List.mem_map] at m
    rcases m with (m | m) | ⟨r,m,rfl⟩
    · obtain ⟨n,mem,h⟩ : ∃ n ∈ input.fixups.got_names.val.zipIdx,
          Binds (slotsFor input text signed libraries) (input.fixups.got_addr.val+n.2*size.val) n.1 r := by
        obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp m
        have len := g2.length_eq
        exact ⟨input.fixups.got_names.val.zipIdx[k]'(by omega),List.getElem_mem _,g2.get (by omega) lt⟩
      exact slot h (tables.gots n.1 (List.fst_mem_of_mem_zipIdx mem))
    · obtain ⟨n,mem,h⟩ : ∃ n ∈ input.fixups.tlvp_imports.val, Binds (slotsFor input text signed libraries) (input.fixups.tlvp_addr.val+n.1.val*8) n.2 r := by
        obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp m
        have len := t2.length_eq
        exact ⟨input.fixups.tlvp_imports.val[k]'(by omega),List.getElem_mem _,t2.get (by omega) lt⟩
      exact slot h (tables.threads n mem)
    · exact inputs.names r m
  have known : (requests (segmentsOf input text) q.rebases.val binds q.weak_binds.val).Known l v weak := {
    once
    binds := fun b m => by
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      obtain ⟨n,called,get,optional⟩ := names r mr
      have := tables.known n _ _ get optional
      simp only [← called_is called] at this
      exact this }
  have same : ∃ chains : Bool, v.pointers.toList.Perm (if chains then
      (requests (segmentsOf input text) q.rebases.val binds q.weak_binds.val).chained now weak else
      (requests (segmentsOf input text) q.rebases.val binds q.weak_binds.val).classic now weak) := by
    have form := encoded_is encoded (segmentsOf input text) now (weak := weak) pie fun r _ => tables.searched r.name
    have holds := holds text low
    cases e : out.fixups with
    | Chained r =>
      rw [e] at form holds
      obtain ⟨bs,planned,plans,is,rows⟩ := form
      exact ⟨true,rows ▸ holds q.rebases bs planned plans is⟩
    | Classic r b w =>
      rw [e] at form holds
      obtain ⟨rs,bs,ws,width,from1,from2,from3,is64,e1,e2,e3,rows⟩ := form
      rw [is64 wide] at e1
      obtain ⟨d,filed,fits⟩ := holds
      obtain ⟨small,stored⟩ := fits rs bs ws e1 e2 e3
      have here_ {z : Nat} {o : Order} {seg off} (m : (z,o) ∈ cells input size)
          (at_ : Inside (segmentsOf input text) z → spot (segmentsOf input text) seg off = some z) : Whole (segmentsOf input text) seg off :=
        whole (at_ (inside z o m).1) fun d there => (inside z o m).2 d (by simpa [segmentsOf,alloc.vec.Vec.deref] using there)
      obtain ⟨_,⟨xs,w1,w2⟩,ys,r1,r2⟩ := merged.own
      rw [pie] at r2
      have rebases : ∀ r ∈ q.rebases.val, Whole (segmentsOf input text) r.seg.val r.seg_off.val := fun r m => by
        rw [r1] at m
        rcases List.mem_append.mp m with m | m
        · exact inputs.rebases r m
        · obtain ⟨z,m,at_⟩ := chosen r2 r m
          exact here_ (z := z.val) (o := .slide) (by
            simp only [cells,List.mem_append]; exact .inl (.inl (.inr (List.mem_map.mpr ⟨z,by simpa using m,rfl⟩)))) at_
      have weaks : ∀ r ∈ q.weak_binds.val, Whole (segmentsOf input text) r.seg.val r.seg_off.val ∧ 0#u8 ∉ r.name.val := fun r m => by
        rw [w1] at m
        rcases List.mem_append.mp m with m | m
        · exact inputs.weak r m
        · obtain ⟨p,m,at_⟩ := chosen w2 r m
          exact ⟨here_ (z := p.2.val) (o := .share (nameOf input.context.names p.1) 0) (by
            simp only [cells,List.mem_append]; exact .inl (.inl (.inl (List.mem_map.mpr ⟨p,m,rfl⟩)))) at_.spot,tables.clean _ _ at_.text⟩
      have bound : ∀ r ∈ binds, Whole (segmentsOf input text) r.seg.val r.seg_off.val ∧ -3 ≤ r.dylib_ordinal.val ∧ 0#u8 ∉ r.name.val := fun r m => by
        obtain ⟨n,called,get,_⟩ := names r m
        refine ⟨?_,tables.special n _ get,tables.clean n _ called⟩
        obtain ⟨gs,ts,is,g2,t2⟩ := merged.others
        rw [is] at m
        simp only [List.mem_append,List.mem_map] at m
        rcases m with (m | m) | ⟨r,m,rfl⟩
        · obtain ⟨x,m,at_⟩ := chosen g2 r m
          exact here_ (o := .bind (nameOf input.context.names x.1) 0) (by simp only [cells,List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨x,m,rfl⟩))) at_.spot
        · obtain ⟨x,m,at_⟩ := chosen t2 r m
          exact here_ (o := .bind (nameOf input.context.names x.2) 0) (by simp only [cells,List.mem_append]; exact .inr (List.mem_map.mpr ⟨x,m,rfl⟩)) at_.spot
        · exact inputs.binds r m
      have said : Said (segmentsOf input text) rs.val bs.val ws.val input.context.strong_overrides.val := {
        rebases := fun r m => (from1 r m).elim (rebases r) fun ⟨w,m,is⟩ => is ▸ (weaks w m).1
        binds := fun r m => bound r (from2 ▸ m)
        weak := fun r m => (from3 r m).elim (weaks r) fun ⟨b,m,is⟩ => is ▸ ⟨(bound b m).1,(bound b m).2.2⟩
        strong }
      exact ⟨false,rows ▸ (classic_read e1 e2 e3 small said filed stored).1⟩
  obtain ⟨chains,same⟩ := same
  exact MachoLink.Bald.stage rowed known same plain outside
#print axioms pointers_right
end MachoSlotStage
