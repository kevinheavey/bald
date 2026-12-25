import DynTlsRefines
import LinkReferenceTlsServes
import BaldStageEntries
import BaldJoinLayout

/-! The initial thread-local block in the terms of stage 85. `DynTlsRefines` gives the
header that Bald computes from its output sections, and `LinkReferenceTlsServes` what such
a header means for the parts in them. The two translations have types of their own for the
same Rust structures. -/
open Aeneas Aeneas.Std Result
namespace TlsStage
open LinkObjects LinkPlan LinkReference BaldStage
open LinkReference.Tls.Audit (Lanes Lane Holds Serves)
open Relr.Dynamic.TlsLayout

abbrev Seg := bald_layout_segments.bald_layout_merge_types.OutputSection
abbrev Out := bald_output_apply_types.bald_layout_merge_types.OutputSection

/-- The section that later stages read. -/
def out (s : Seg) : Out :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

/-- What the block depends on. -/
def view (s : Out) : Mir.Section :=
  ⟨s.flags.val,s.addr.val,s.lma.val,s.offset.val,s.size.val,s.align.val,decide (s.sh_type.val = 8),
    (s.inputs &&& (1#u8 ||| 2#u8)) != 0#u8⟩

theorem view_out (s : Seg) : view (out s) = Extracted.view s := by
  have : (s.sh_type.val = 8) = (s.sh_type = 8#u32) := by rw [UScalar.eq_equiv]; rfl
  simp only [view,out,Extracted.view,this]

/-- LLD's rules also count an empty section if an input asks for it. Then the block can start there. -/
def Plain (lld : Bool) (ss : List Mir.Section) : Prop :=
  lld = true → ∀ s ∈ ss, s.flags &&& 1024 ≠ 0 → s.size = 0 → s.inputs = false

theorem either {lld : Bool} {ss : List Mir.Section} (plain : Plain lld ss) : Mir.layout lld ss = Mir.layout false ss := by
  cases lld with
  | false => rfl
  | true =>
    unfold Mir.layout
    rw [List.filter_congr fun s mem => ?_]
    by_cases flag : s.flags &&& 1024 = 0
    · simp [Mir.chosen,flag]
    by_cases size : s.size = 0
    · simp [Mir.chosen,plain rfl s mem flag size]
    · simp [Mir.chosen,size]

variable {σ : Type} [bald_output_apply_types.Foreign σ]
variable {d : Demand} {raw : List ByteArray} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses}
  {t : Target} {g : Plan} {sizes : List Nat}

/-- Thread-local parts have no entries, so stage 84 changes only their fields. -/
theorem moved_shape (scanned : Scanned t) (merged : Merged s m b t g) {x : Frames.Audit.Input}
    (own : t.runtime = some x) :
    ∃ f : Part → Part, g.tls t = (Frames.Audit.initial x g.stored).map f ∧
      ∀ p ∈ Frames.Audit.initial x g.stored, SameShape p (f p) := by
  unfold Plan.tls
  rw [own]
  dsimp only
  unfold Frames.Audit.moved
  split
  · exact ⟨id,by simp,fun p _ => SameShape.refl p⟩
  rename_i some_
  have divides : Entities.Divides (Named.store t.job g.stored) g.entries :=
    merged.divides.resolve_left fun e => some_ (by rw [e]; rfl)
  have unique := all_unique scanned.covered
  have ids : (Named.store t.job g.stored).parts.map (·.block.id) = t.job.parts.map (·.block.id) := by
    unfold Named.store
    split
    · rfl
    · rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      show (Named.stored g.stored p).block.id = _
      unfold Named.stored
      split <;> rfl
  have tls : (Frames.Audit.initial x g.stored).map (·.block.id) = t.tls.map (·.block.id) := by
    unfold Frames.Audit.initial Target.tls
    rw [own]
    split
    · rfl
    · rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      show (Named.stored g.stored p).block.id = _
      unfold Named.stored
      split <;> rfl
  have free : ∀ p ∈ Frames.Audit.initial x g.stored, g.entries.filter (·.owner == p.block.id) = [] := by
    intro p mem
    refine List.filter_eq_nil_iff.mpr fun e me => ?_
    simp only [beq_iff_eq]
    intro same
    obtain ⟨-,q,mq,owner,-⟩ := divides.2.1 e me
    rw [List.map_append,List.append_assoc] at unique
    have left : q.block.id ∈ t.job.parts.map (·.block.id) := ids ▸ List.mem_map_of_mem mq
    have right : p.block.id ∈ t.tls.map (·.block.id) := tls ▸ List.mem_map_of_mem mem
    exact (List.nodup_append.mp unique).2.2 _ left _ (List.mem_append_left _ right) (owner.symm.trans same)
  refine ⟨fun p => {p with block.sites := p.block.sites.map (Entities.move (oracle x.job.source.input) g.entries)},?_,
    fun p _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  generalize Frames.Audit.initial x g.stored = ps at free
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.map_cons,ih fun q mq => free q (List.mem_cons_of_mem _ mq)]
    unfold Entities.parts
    simp only [free p List.mem_cons_self,List.isEmpty_nil,ite_true,List.singleton_append]

/-- The header that a layout keeps. -/
def Kept (a : Addresses) (r : Option bald_layout_segments.bald_layout_types.TlsInfo) : Prop :=
  a.block = r.map fun h => ⟨h.vaddr.val,h.paddr.val,h.offset.val,h.filesz.val,h.memsz.val,h.align.val⟩

/-- **`tls_layout_in` gives the header of the thread-local block** and the thread pointer of a program, for sections without a script. -/
theorem header {lld : Bool} {page : Std.U64} {outs : Slice Seg} (outputs : a.outputs = outs.val.map out)
    {r : Option bald_layout_segments.bald_layout_types.TlsInfo × Std.U64} {members : Slice Std.Usize} (unscripted : members.val = [])
    (run : bald_layout_segments.tls_layout_in outs .X86_64 page (lld,members) = ok r) (plain : Plain lld (a.outputs.map view))
    (power : ∀ s ∈ a.outputs.map view, Holds s → s.align = 2^s.align.log2) (low : ∀ s ∈ a.outputs.map view, Holds s → s.addr + s.size + s.align ≤ 2^47) :
    r.1.map (fun h => ⟨h.vaddr.val,h.paddr.val,h.offset.val,h.filesz.val,h.memsz.val,h.align.val⟩) = Mir.layout false (a.outputs.map view) ∧
      ∀ t, Mir.layout false (a.outputs.map view) = some t → r.2.val = Mir.threadPointer t := by
  have views : outs.val.map Extracted.view = a.outputs.map view := by
    rw [outputs,List.map_map]
    exact List.map_congr_left fun s _ => (view_out s).symm
  have ok_ := Extracted.segment outs lld members page (fun s mem => by
    have mem : s ∈ Mir.selectedFrom Extracted.view lld [] 0 outs.val := by
      simpa only [Extracted.selectedSections,Extracted.indices,unscripted,List.map_nil] using mem
    have back : ∀ (i : Nat) (xs : List Seg), s ∈ Mir.selectedFrom Extracted.view lld [] i xs →
        s ∈ xs ∧ Mir.chosen lld (Extracted.view s) = true := by
      intro i xs
      induction xs generalizing i with
      | nil => simp [Mir.selectedFrom]
      | cons y ys ih =>
        unfold Mir.selectedFrom
        dsimp only
        split
        · rename_i yes
          intro mem
          rcases List.mem_cons.mp mem with rfl|mem
          · exact ⟨by simp,by simpa [Mir.includeAt] using yes⟩
          · exact ⟨List.mem_cons_of_mem _ (ih _ mem).1,(ih _ mem).2⟩
        · intro mem
          exact ⟨List.mem_cons_of_mem _ (ih _ mem).1,(ih _ mem).2⟩
    obtain ⟨here,yes⟩ := back 0 _ mem
    have mv : Extracted.view s ∈ a.outputs.map view := views ▸ List.mem_map_of_mem here
    have holds : Holds (Extracted.view s) := by
      obtain ⟨flag,size⟩ := (selection lld _).1.mp yes
      refine ⟨flag,fun zero => ?_⟩
      rcases size with no|⟨l,inputs⟩
      · exact no zero
      · rw [plain l _ mv flag zero] at inputs
        cases inputs
    have low := low _ mv holds
    have two := power _ mv holds
    refine ⟨?_,.inr ?_⟩
    · unfold Extracted.fits
      have low : s.addr.val + s.size.val + s.align.val ≤ 2^47 := low
      have top : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,Std.U64.numBits]
      rw [top]
      omega
    · exact ⟨s.align.val.log2,two⟩)
  rw [run] at ok_
  have ok_ : Extracted.project r = Extracted.outcome (Mir.layoutIn lld [] (outs.val.map Extracted.view)) := by
    simpa only [WP.spec_ok,Extracted.indices,unscripted,List.map_nil] using ok_
  rw [Mir.ordinary] at ok_
  have first := congrArg Prod.fst ok_
  have second := congrArg Prod.snd ok_
  simp only [Extracted.project,Extracted.outcome] at first second
  rw [← either plain,← views]
  exact ⟨first,fun t is => by rw [second,is]; rfl⟩

/-- A thread-local section with bytes that an input brings, or without bytes in the file, makes `has_tls_sections_in` true. -/
theorem reserved {outs : Slice Seg} {yes : Bool} (run : bald_layout_segments.has_tls_sections_in outs false = ok yes) {s : Seg} (mem : s ∈ outs.val)
    (holds : Holds (view (out s))) (filled : (view (out s)).inputs = true ∨ s.sh_type.val = 8) : yes = true := by
  rw [Extracted.reservation] at run
  rw [← Result.ok_injective run]
  refine List.any_eq_true.mpr ⟨_,List.mem_map_of_mem mem,?_⟩
  rw [view_out] at holds filled
  obtain ⟨flag,size⟩ := holds
  have kind : s.sh_type.val = 8 → (Extracted.view s).nobits = true := fun h => by
    rw [← view_out]; exact decide_eq_true h
  rcases filled with h | h
  · simp [Mir.reserves,Mir.present,flag,size,h]
  · simp [Mir.reserves,Mir.present,flag,size,kind h]

/-- The field `template` of `Addressed`: the block that Bald computes serves every
thread-local part of the program. -/
theorem template (scanned : Scanned t) (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (same : a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val)
    (segments : ∀ h ∈ a.loads, Sound h) (order : a.loads.Pairwise NextLoad)
    (extent : ∀ h ∈ a.loads, h.segment.filesz ≠ 0 → h.segment.offset + h.segment.filesz ≤ a.finish)
    {lld : Bool} {page : Std.U64} {outs : Slice Seg} (outputs : a.outputs = outs.val.map out)
    {r : Option bald_layout_segments.bald_layout_types.TlsInfo × Std.U64}
    {members : Slice Std.Usize} (unscripted : members.val = [])
    (run : bald_layout_segments.tls_layout_in outs .X86_64 page (lld,members) = ok r) (kept : Kept a r.1)
    (plain : Plain lld (a.outputs.map view)) (lanes : Lanes (a.outputs.map view) a.loads)
    (aligned : ∀ o ∈ a.outputs, Holds (view o) → o.addr.val % max 1 o.align.val = 0) :
    ∀ x, t.runtime = some x → ∀ f, Table a f → a.finish ≤ f.size → f.size ≤ Relr.Mapping.limit →
      Serves f (Frames.Audit.initial x g.stored) (g.layout a t) a.block := by
  intro x own f table size small
  -- The header of the shipped function.
  have header : a.block = Mir.layout false (a.outputs.map view) := by
    rw [kept]; exact (header outputs unscripted run plain lanes.power fun s m h => lanes.low s m h s m h).1
  obtain ⟨e,tls,shape⟩ := moved_shape scanned merged own
  -- The place of each part.
  let place : Part → Mir.Section × Nat := fun p =>
    (((a.outputs[(g.place p.block.id).1]?).map view).getD ⟨0,0,0,0,0,0,false,false⟩,(g.place p.block.id).2)
  have spot : ∀ p ∈ Frames.Audit.initial x g.stored, 0 < p.size → ∃ o ∈ a.outputs,
      a.outputs[(g.place p.block.id).1]? = some o ∧ Lane (a.outputs.map view) (g.layout a t) p (view o) (g.place p.block.id).2 := by
    intro p mem live
    have sh := shape p mem
    have here : e p ∈ g.tls t := tls ▸ List.mem_map_of_mem mem
    have mine : e p ∈ g.parts t := List.mem_append_right _ here
    obtain ⟨⟨o,at_,inside,off,al,kind⟩⟩ := BaldStage.fits arranged merged mine
    rw [sh.id] at at_ inside off
    rw [sh.size] at inside
    rw [sh.alignment] at off al
    obtain ⟨n,-⟩ := List.getElem?_eq_some_iff.mp at_
    have found : a.outputs[(g.place p.block.id).1]? = some a.outputs[(g.place p.block.id).1] :=
      List.getElem?_eq_getElem (same.1 ▸ n)
    obtain ⟨flags,type,sz,align⟩ := same.2 _ _ _ at_ found
    generalize a.outputs[(g.place p.block.id).1] = o' at *
    have mo : o' ∈ a.outputs := List.mem_of_getElem? found
    have flag := arranged.lanes.1 (e p) here (sh.size ▸ live) o (by rw [sh.id]; exact at_)
    have flag : o'.flags.val &&& 1024 ≠ 0 := by
      rw [flags]; simpa [isTls] using flag
    have holds : Holds (view o') := ⟨flag,by show o'.size.val ≠ 0; omega⟩
    have two : 0 < o'.align.val := by
      have : o'.align.val = _ := lanes.power (view o') (List.mem_map_of_mem mo) holds
      rw [this]; exact Nat.two_pow_pos _
    have base : atId (g.layout a t) p.block.id = g.base a (e p) := by
      have := at_part (a := a) merged mine
      rwa [sh.id] at this
    have spelled : g.base a (e p) = ⟨p.block.id,o'.addr.val + (g.place p.block.id).2,
        coordinate p (o'.offset.val + (g.place p.block.id).2)⟩ := by
      unfold Plan.base coordinate
      rw [sh.id,found,sh.size]
    have divides : max 1 p.alignment ∣ o'.align.val := by
      have : max 1 o'.align.val = o'.align.val := by omega
      exact this ▸ Nat.dvd_trans al align
    refine ⟨o',mo,found,⟨List.mem_map_of_mem mo,holds,?_,?_,?_,divides,?_,?_,?_⟩⟩
    · rw [base]
      exact List.mem_append_left _ (List.mem_map_of_mem mine)
    · show _ ≤ o'.size.val
      omega
    · have start := aligned o' mo holds
      have one : max 1 o'.align.val = o'.align.val := by omega
      rw [one] at start
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans divides (Nat.dvd_of_mod_eq_zero start)) (Nat.dvd_of_mod_eq_zero off))
    · have := (kind (sh.size ▸ live)).2
      rw [sh.zero] at this
      show p.zeroFill = decide (o'.sh_type.val = 8)
      rw [type]
      cases h : p.zeroFill <;> simp [h] at this ⊢ <;> exact this
    · rw [base,spelled]; rfl
    · intro _
      rw [base,spelled]
      show coordinate p _ = _
      unfold coordinate
      rw [ite_eq_right (by omega)]
      rfl
  rw [header]
  refine LinkReference.Tls.Audit.serves lanes ?_ table.loaded order ?_ small place ?_ ?_
  · rw [← header]; exact table.tls
  · intro h mem
    have ok_ := segments h mem
    have kind : h.segment.kind = 1 := by
      obtain ⟨_,-,rfl⟩ := List.mem_map.mp mem
      rfl
    refine ⟨kind,ok_.room,ok_.low,?_⟩
    by_cases empty : h.segment.filesz = 0
    · exact .inr empty
    · exact .inl (Nat.le_trans (extent h mem empty) size)
  · intro p mem live
    obtain ⟨o,-,found,lane⟩ := spot p mem live
    have : (place p).1 = view o := by simp [place,found]
    rw [this]
    exact lane
  · have clear := arranged.lanes.2
    rw [tls,List.pairwise_map] at clear
    refine clear.imp_of_mem fun {p q} mp mq h np nq => ?_
    obtain ⟨o,mo,found,lane⟩ := spot p mp np
    obtain ⟨o',mo',found',lane'⟩ := spot q mq nq
    have ep : (place p).1 = view o := by simp [place,found]
    have eq : (place q).1 = view o' := by simp [place,found']
    have h := h ((shape p mp).size ▸ np) ((shape q mq).size ▸ nq)
    rw [(shape p mp).id,(shape q mq).id,(shape p mp).size,(shape q mq).size] at h
    rw [ep,eq]
    show o.addr.val + _ + _ ≤ o'.addr.val + _ ∨ o'.addr.val + _ + _ ≤ o.addr.val + _
    by_cases one : (g.place p.block.id).1 = (g.place q.block.id).1
    · have := h one
      rw [one] at found
      obtain rfl := Option.some.inj (found.symm.trans found')
      simp only [place]
      omega
    · have inside : (g.place p.block.id).2 + p.size ≤ o.size.val := lane.inside
      have inside' : (g.place q.block.id).2 + q.size ≤ o'.size.val := lane'.inside
      have far := lanes.apart _ _ _ _ one (by simp [found]) (by simp [found']) lane.holds lane'.holds
      have far : o.addr.val + o.size.val ≤ o'.addr.val ∨ o'.addr.val + o'.size.val ≤ o.addr.val := far
      simp only [place]
      omega

#print axioms reserved
#print axioms header
#print axioms template

end TlsStage
