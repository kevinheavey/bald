import MachoSlotRequests
import MachoSlotTables
import MachoSlotChained

/-! The stage `Pointers` of the claim about Mach-O links, for Bald. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_macho_finish_dyld
open MachoSlotRows MachoSlotNamed MachoSlotMerge MachoSlotPlan MachoSlotRequests MachoSlotTables MachoSlotChained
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
  /-- Each name has one number, and only names of other images have a library. -/
  one : ∀ n m text, Called input.context.names n text → Called input.context.names m text → n = m
  mine : ∀ n, among input.context.weak_defs n = true → bald_macho_name_map.NameMap.get libraries n = ok none

/-- What `collect_pointers` returns for the pointers of the inputs. -/
structure Inputs (input : DyldInput) (place : SlotSegments) (libraries : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) (x : Selected) (l : Link)
    (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (p : bald_macho_link_util.DataPointers) : Prop where
  rows : Pointed x l s im places (requests place p.rebases.val (p.direct_binds.val.map (·.bind)) p.weak_binds.val).table
  names : ∀ r ∈ p.direct_binds.val, ∃ n, Called input.context.names n r.bind.name.val ∧
    bald_macho_name_map.NameMap.get libraries n = ok (some r.bind.dylib_ordinal) ∧ bald_macho_name_map.NameSet.contains input.context.weak_imports n = ok r.bind.weak
  /-- Each pointer is in one segment, and its name ends where C says. -/
  rebases : ∀ r ∈ p.rebases.val, Whole place r.seg.val r.seg_off.val
  binds : ∀ r ∈ p.direct_binds.val, Whole place r.bind.seg.val r.bind.seg_off.val
  weak : ∀ r ∈ p.weak_binds.val, Whole place r.seg.val r.seg_off.val ∧ ∃ n, Called input.context.names n r.name.val ∧ bald_macho_name_map.NameMap.get libraries n = ok none
  /-- Only arm64e has signed pointers. -/
  plain : input.image.layout.arm64e = false → (∀ r ∈ p.rebases.val, r.auth = none) ∧ (∀ r ∈ p.direct_binds.val, r.bind.auth = none) ∧ ∀ r ∈ p.weak_binds.val, r.auth = none

def segmentsOf (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) : SlotSegments :=
  { data := alloc.vec.Vec.deref input.image.layout.data_segs, text, base := input.image.base }

/-- `q` and `binds` are the requests of this link. -/
def Asks (par : bald_par.Par) (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) (q : bald_macho_link_util.DataPointers) (binds : List bald_macho_opcodes.Bind) : Prop :=
  ∃ signed libraries size p, (input.image.layout.arm64e = false → signed.keys = []) ∧ librariesOf input = ok libraries ∧
    bald_macho_core.Arch.ptr_size input.mode.arch = ok size ∧ Merged par input (slotsFor input text signed libraries) size p q binds

/-- **The image holds what was encoded.** The tables are in the file, where the header says, and so are the pointers as the chains left them. -/
def Holds (par : bald_par.Par) (input : DyldInput) (file : ByteArray) (v : View) (now : Nat → Int) (text : bald_macho_ids.OutputSegmentId) :
    FixupBlobs (core.result.Result ChainedInput anyhow.Error) → Prop
  | .Chained r => Encoder σ ∧ ∃ x, r = .Ok x ∧ ∃ d output output' start out, build_chained par output start x = ok (.Ok out,output') ∧
      Filled file d v x (segmentsOf input text) start.val output' out.val ∧ Arranged x.layout (segmentsOf input text) start.val output.val.length ∧ Told (segmentsOf input text) now output start.val ∧
      ∀ q binds (bs : alloc.vec.Vec bald_macho_opcodes.Bind), Asks par input text q binds → ChainedRows input q binds bs.val → plan_chained par bs q.rebases input.image.layout text input.image.base = ok (.Ok x.planned) →
        bs.val.length+q.rebases.val.length ≤ Std.Usize.max ∧
        (∀ r ∈ q.rebases.val, Kept (segmentsOf input text) r.seg.val r.seg_off.val) ∧ ∀ b ∈ bs.val, Kept (segmentsOf input text) b.seg.val b.seg_off.val
  | .Classic r b w => ∃ d, Filed file d v (segmentsOf input text) now r.val b.val w.val ∧
      ∀ q binds (rs : alloc.vec.Vec bald_macho_opcodes.Rebase) (bs : Slice bald_macho_opcodes.Bind) (ws : alloc.vec.Vec bald_macho_opcodes.WeakBind), Asks par input text q binds → ClassicRows input q binds rs.val bs.val ws.val →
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
    (rooms : ∀ text size, text.val = textNumber input → bald_macho_core.Arch.ptr_size input.mode.arch = ok size → Rooms input text size ∧
      ∀ z o, (z,o) ∈ cells input size → Inside (segmentsOf input text) z ∧
        ∀ d ∈ input.image.layout.data_segs.val, d.vmaddr.val ≤ z → z < d.vmaddr.val+d.vmsize.val → z+8 ≤ d.vmaddr.val+d.vmsize.val)
    (wide : bald_macho_core.Arch.is_64 input.mode.arch = ok true) (strong : ∀ x ∈ input.context.strong_overrides.val, 0#u8 ∉ x.val)
    {x : Selected} {l : Link} {b : ByteArray} {v : View} {c : MachoLink.Runtime.Contents} {im : Image} {now : Nat → Int} {weak : String → Bool}
    {own : List (Nat × Order)} {cs : List (Nat × Referent × Option String)}
    {places : Nat → Piece × Nat × Fixup → Prop} (plain : l.job.arch ≠ .arm64e) (arm : input.image.layout.arm64e = decide (l.job.arch = .arm64e)) (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p)
    (tables : ∀ libraries, librariesOf input = ok libraries → Tables input l v libraries weak)
    (inputs : ∀ text libraries p, text.val = textNumber input → librariesOf input = ok libraries →
      bald_macho_link_util.collect_pointers par (pointersFor input text libraries) = ok (.Ok p) → Inputs input (segmentsOf input text) libraries x l (seen b v c) im places p)
    (added : ∀ size, bald_macho_core.Arch.ptr_size input.mode.arch = ok size → Added x l (seen b v c) im places now (cells input size) own cs)
    (stored : Stored l (seen b v c) im places now) (holds : ∀ text, text.val = textNumber input → Holds par input b v now text out.fixups) :
    l.Pointers (seen b v c) im ∧ (∀ z r via, (z,r,via) ∈ cs → l.Cell (seen b v c) im r z via) ∧ ∀ z f, places z f → f ∈ l.runs 9 ++ l.runs 0xa →
      (∃ renamed y stored, l.field (seen b v c) im f.1 f.2.1 0 f.2.2 { renamed } = .ok (.pointer y) ∧ MachoLink.Bald.Settled l f.2.1 f.2.2 y ∧
        CoreLink.field f.1.data f.2.2.offset 8 = .ok stored) →
      (seen b v c).words z ∈ l.starts (seen b v c) im f := by
  obtain ⟨text,signed,libraries,size,p,q,binds,low,signs,libs,size_,merged,encoded⟩ := plan_is run dyld flat fun text size h h' => (rooms text size h h').1
  obtain ⟨_,inside⟩ := rooms text size low size_
  have asks : Asks par input text q binds := ⟨_,_,_,_,signs,libs,size_,merged⟩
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
    have here_ {z : Nat} {o : Order} {seg off} (m : (z,o) ∈ cells input size)
        (at_ : Inside (segmentsOf input text) z → spot (segmentsOf input text) seg off = some z) : Whole (segmentsOf input text) seg off :=
      whole (at_ (inside z o m).1) fun d there => (inside z o m).2 d (by simpa [segmentsOf,alloc.vec.Vec.deref] using there)
    obtain ⟨_,⟨xs,w1,w2⟩,ys,r1,r2⟩ := merged.own
    rw [pie] at r2
    -- Nothing is signed.
    have off : input.image.layout.arm64e = false := by rw [arm]; simpa using plain
    have free {a} (h : Signs (slotsFor input text signed libraries) a) : a = none := h (signs off)
    obtain ⟨plain1,plain2,plain3⟩ := inputs.plain off
    have rebases : ∀ r ∈ q.rebases.val, Whole (segmentsOf input text) r.seg.val r.seg_off.val ∧ r.auth = none := fun r m => by
      rw [r1] at m
      rcases List.mem_append.mp m with m | m
      · exact ⟨inputs.rebases r m,plain1 r m⟩
      · obtain ⟨z,m,at_⟩ := chosen r2 r m
        exact ⟨here_ (z := z.val) (o := .slide) (by
          simp only [cells,List.mem_append]; exact .inl (.inl (.inr (List.mem_map.mpr ⟨z,by simpa using m,rfl⟩)))) at_.spot,free at_.sign⟩
    have weaks : ∀ r ∈ q.weak_binds.val, Whole (segmentsOf input text) r.seg.val r.seg_off.val ∧ (∃ n, Called input.context.names n r.name.val ∧ bald_macho_name_map.NameMap.get libraries n = ok none) ∧ r.auth = none := fun r m => by
      rw [w1] at m
      rcases List.mem_append.mp m with m | m
      · exact ⟨(inputs.weak r m).1,(inputs.weak r m).2,plain3 r m⟩
      · obtain ⟨p,m,at_⟩ := chosen w2 r m
        exact ⟨here_ (z := p.2.val) (o := .share (nameOf input.context.names p.1) 0) (by
          simp only [cells,List.mem_append]; exact .inl (.inl (.inl (List.mem_map.mpr ⟨p,m,rfl⟩)))) at_.spot,⟨_,at_.text,tables.mine _ (List.mem_filter.mp m).2⟩,free at_.sign⟩
    have bound : ∀ r ∈ binds, Whole (segmentsOf input text) r.seg.val r.seg_off.val ∧ -3 ≤ r.dylib_ordinal.val ∧ 0#u8 ∉ r.name.val ∧ r.auth = none := fun r m => by
      obtain ⟨n,called,get,_⟩ := names r m
      suffices Whole (segmentsOf input text) r.seg.val r.seg_off.val ∧ r.auth = none from ⟨this.1,tables.special n _ get,tables.clean n _ called,this.2⟩
      obtain ⟨gs,ts,is,g2,t2⟩ := merged.others
      rw [is] at m
      simp only [List.mem_append,List.mem_map] at m
      rcases m with (m | m) | ⟨r,m,rfl⟩
      · obtain ⟨x,m,at_⟩ := chosen g2 r m
        exact ⟨here_ (o := .bind (nameOf input.context.names x.1) 0) (by simp only [cells,List.mem_append]; exact .inl (.inr (List.mem_map.mpr ⟨x,m,rfl⟩))) at_.spot,free at_.sign⟩
      · obtain ⟨x,m,at_⟩ := chosen t2 r m
        exact ⟨here_ (o := .bind (nameOf input.context.names x.2) 0) (by simp only [cells,List.mem_append]; exact .inr (List.mem_map.mpr ⟨x,m,rfl⟩)) at_.spot,free at_.sign⟩
      · exact ⟨inputs.binds r m,plain2 r m⟩
    cases e : out.fixups with
    | Chained r =>
      rw [e] at form holds
      obtain ⟨bs,planned,made,plans,is,from_,rows⟩ := form
      obtain ⟨encoder,x,rfl,d,output,output',start,out,built,filled,laid,told,stored⟩ := holds
      obtain ⟨rfl,layout_,text_,base_,_⟩ := is x rfl
      obtain ⟨few,kept,kept'⟩ := stored _ _ _ asks made plans
      have s_ : MachoSlotFixups.segments x.layout x.text_segment x.base = segmentsOf input text := by rw [layout_,text_,base_]; rfl
      rw [← s_] at filled laid told
      suffices rowed : Rows (segmentsOf input text) q.rebases.val bs.val by
        have read := chained_read encoder built (by rw [layout_,text_,base_]; exact plans) laid told (s_ ▸ rowed) filled
        rw [s_] at read
        exact ⟨true,read.trans (List.Perm.of_eq rows)⟩
      have far : everywhere.val = -3 := by unfold everywhere; simp only [bald_macho_types.BIND_SPECIAL_DYLIB_WEAK_LOOKUP]; rfl
      -- A row for another image's name, and one for a name of this image.
      have kinds (b) (m : b ∈ bs.val) : (∃ c ∈ binds, b.name = c.name ∧ b.weak = c.weak ∧ b.seg = c.seg ∧ b.seg_off = c.seg_off ∧ b.auth = c.auth ∧
          b.dylib_ordinal = if decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) c.name then everywhere else c.dylib_ordinal) ∨
          ∃ w ∈ q.weak_binds.val, b = asBind everywhere w := by
        rcases from_ b m with ⟨c,mc,rfl⟩ | h
        · refine .inl ⟨c,mc,?_⟩
          split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        · exact .inr h
      exact {
        rebases := fun r m => ⟨(rebases r m).1,kept r m,(rebases r m).2⟩
        binds := fun b m => by
          have k := kept' b m
          rcases kinds b m with ⟨c,mc,_,_,h1,h2,h3,_⟩ | ⟨w,mw,rfl⟩
          · have h := bound c mc
            rw [h1,h2] at k
            rw [h1,h2,h3]
            exact ⟨h.1,k,h.2.2.2⟩
          · exact ⟨(weaks w mw).1,k,(weaks w mw).2.2⟩
        names := fun b m => by
          rcases kinds b m with ⟨c,mc,h1,_,_,_,_,h2⟩ | ⟨w,mw,rfl⟩
          · have h := bound c mc
            rw [h1,h2]
            refine ⟨?_,h.2.2.1⟩
            split
            · omega
            · exact h.2.1
          · obtain ⟨_,⟨n,called,_⟩,_⟩ := weaks w mw
            exact ⟨by simp only [asBind]; omega,tables.clean n _ called⟩
        one := fun b mb c mc same_ => by
          have other {b w} (mb : b ∈ binds) (mw : w ∈ q.weak_binds.val) (same_ : b.name = w.name) : False := by
            obtain ⟨n,called,get,_⟩ := names b mb
            obtain ⟨_,⟨m,called',none_⟩,_⟩ := weaks w mw
            rw [same_] at called
            cases tables.one n m _ called called'
            cases ParFold.same (get.symm.trans none_)
          rcases kinds b mb with ⟨b',m1,n1,w1,_,_,_,o1⟩ | ⟨w,mw,rfl⟩ <;> rcases kinds c mc with ⟨c',m2,n2,w2,_,_,_,o2⟩ | ⟨w',mw',rfl⟩
          · obtain ⟨n,called,get,optional⟩ := names b' m1
            obtain ⟨m,called',get',optional'⟩ := names c' m2
            have e : b'.name = c'.name := n1.symm.trans (same_.trans n2)
            rw [e] at called
            cases tables.one n m _ called called'
            have := Option.some.inj (ParFold.same (get.symm.trans get'))
            rw [o1,o2,w1,w2,e,this]
            exact ⟨rfl,ParFold.same (optional.symm.trans optional')⟩
          · exact (other m1 mw' (n1.symm.trans same_)).elim
          · exact (other m2 mw (n2.symm.trans same_.symm)).elim
          · exact ⟨rfl,rfl⟩
        few }
    | Classic r b w =>
      rw [e] at form holds
      obtain ⟨rs,bs,ws,width,made,from1,from2,from3,is64,e1,e2,e3,rows⟩ := form
      rw [is64 wide] at e1
      obtain ⟨d,filed,fits⟩ := holds
      obtain ⟨small,stored⟩ := fits _ _ rs bs ws asks made
      have said : Said (segmentsOf input text) rs.val bs.val ws.val input.context.strong_overrides.val := {
        rebases := fun r m => (from1 r m).elim (fun m => (rebases r m).1) fun ⟨w,m,is⟩ => is ▸ (weaks w m).1
        binds := fun r m => let h := bound r (from2 ▸ m); ⟨h.1,h.2.1,h.2.2.1⟩
        weak := fun r m => (from3 r m).elim (fun m => let ⟨h,⟨n,called,_⟩,_⟩ := weaks r m; ⟨h,tables.clean n _ called⟩) fun ⟨b,m,is⟩ => is ▸ ⟨(bound b m).1,(bound b m).2.2.1⟩
        strong }
      exact ⟨false,rows ▸ (classic_read e1 e2 e3 small said filed stored).1⟩
  obtain ⟨chains,same⟩ := same
  exact MachoLink.Bald.stage rowed known same plain outside
#print axioms pointers_right
end MachoSlotStage
