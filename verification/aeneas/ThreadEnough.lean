import ThreadFill
import PeTlsStage

/-! What `set_tls_alignment` asks for is enough for every thread-local section in the image: `PeTlsStage.enough` for the writer. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata
open PeLink
open PeLink.Meaning (Link)
open TlsAlignment (Fits asked)
namespace ThreadEnough
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]
open ThreadFill (Prepared Object asks)

/-! The crate for the alignments has its own translation too, and the two are the same. -/
theorem same_bits (old : Std.U32) (al : Slice Std.U64) :
    bald_pe_image_metadata.bald_pe_tls_alignment.characteristics old al = _root_.bald_pe_tls_alignment.characteristics old al := by
  unfold bald_pe_image_metadata.bald_pe_tls_alignment.characteristics _root_.bald_pe_tls_alignment.characteristics
  unfold bald_pe_image_metadata.bald_pe_tls_alignment.characteristics_loop _root_.bald_pe_tls_alignment.characteristics_loop
  unfold bald_pe_image_metadata.bald_coff_types.IMAGE_SCN_ALIGN_MASK _root_.bald_pe_tls_alignment.bald_coff_types.IMAGE_SCN_ALIGN_MASK
  rfl

private theorem same_align (ch : Std.U32) :
    bald_pe_image_metadata.bald_coff_types.align_of_characteristics ch = _root_.bald_pe_tls_alignment.bald_coff_types.align_of_characteristics ch := by
  unfold bald_pe_image_metadata.bald_coff_types.align_of_characteristics _root_.bald_pe_tls_alignment.bald_coff_types.align_of_characteristics
  unfold bald_pe_image_metadata.bald_coff_types.IMAGE_SCN_ALIGN_MASK _root_.bald_pe_tls_alignment.bald_coff_types.IMAGE_SCN_ALIGN_MASK
  unfold bald_pe_image_metadata.bald_coff_types.IMAGE_SCN_TYPE_NO_PAD _root_.bald_pe_tls_alignment.bald_coff_types.IMAGE_SCN_TYPE_NO_PAD
  rfl

theorem same_largest {T : Type} (inst : core.ops.function.Fn T Std.Usize (Option Std.U32)) (n : Std.Usize) (f : T) :
    bald_pe_image_metadata.bald_pe_tls_alignment.largest inst n f = _root_.bald_pe_tls_alignment.largest inst n f := by
  have body : bald_pe_image_metadata.bald_pe_tls_alignment.largest_loop.body inst = _root_.bald_pe_tls_alignment.largest_loop.body inst := by
    unfold bald_pe_image_metadata.bald_pe_tls_alignment.largest_loop.body _root_.bald_pe_tls_alignment.largest_loop.body
    simp only [same_align]
    rfl
  unfold bald_pe_image_metadata.bald_pe_tls_alignment.largest _root_.bald_pe_tls_alignment.largest
  unfold bald_pe_image_metadata.bald_pe_tls_alignment.largest_loop _root_.bald_pe_tls_alignment.largest_loop
  unfold bald_pe_image_metadata.bald_pe_tls_alignment.LARGEST _root_.bald_pe_tls_alignment.LARGEST
  rw [body]

theorem same_tls : bald_pe_image_metadata.bald_coff_types.section_family.is_tls = _root_.bald_pe_tls_alignment.bald_coff_types.section_family.is_tls := rfl

/-- One of the sections of this object is thread-local data with this header, and the image has it. `flags` marks objects with such sections. -/
def Has (o : bald_pe_placements.Placements (σ := σ) × Object (σ := σ)) (header : bald_coff_types.SectionHeader) : Prop :=
  ∃ (i count : Std.Usize) (at_ : bald_pe_write_plan.Placement) (title : Slice Std.U8) (headers : Slice bald_coff_types.SectionHeader) (flags : bald_coff_index.SectionFamilies),
    bald_coff_index.SectionFamilies.TLS = ok flags ∧ bald_coff.CoffObject.has_sections o.2 flags = ok true ∧
    bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref o.2.sections = ok headers ∧
    bald_pe_placements.Placements.len o.1 = ok count ∧ i.val < count.val ∧ headers.val[i.val]? = some header ∧
    bald_pe_placements.Placements.Insts.CoreOpsIndexIndexUsizePlacement.index o.1 i = ok at_ ∧ at_.disposition = .Retained ∧ at_.folded = false ∧
    bald_coff.CoffObject.section_name_at o.2 i = ok title ∧ (title.val = [46#u8,116#u8,108#u8,115#u8] ∨ ∃ x, title.val = [46#u8,116#u8,108#u8,115#u8,36#u8] ++ x)

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y : β} (ran : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := PartialLoop.bound ran

theorem asks_fits {o : bald_pe_placements.Placements (σ := σ) × Object (σ := σ)} {a : Std.U64} (run : asks o = ok a) : Fits a.val := by
  obtain ⟨places,object⟩ := o
  obtain ⟨flags,_,run⟩ := bound (show _ = ok a from run)
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | false => cases YieldLoop.same_value (show ok 0#u64 = ok a from run); exact .inl rfl
  | true =>
    obtain ⟨headers,_,run⟩ := bound (show _ = ok a from run)
    obtain ⟨count,_,run⟩ := bound run
    unfold bald_pe_image_metadata.bald_pe_tls_alignment.placed at run
    obtain ⟨n,_,run⟩ := bound run
    replace run := (same_largest _ _ _).symm.trans run
    exact (TlsAlignment.largest_covers run).1

theorem asks_covers {o : bald_pe_placements.Placements (σ := σ) × Object (σ := σ)} {header} (has : Has o header) {a : Std.U64} (run : asks o = ok a) :
    asked header.characteristics.val ≤ a.val := by
  obtain ⟨places,object⟩ := o
  obtain ⟨i,count,at_,title,headers,flags,hf,marked,hh,hc,inside,there,hp,kept,own,hn,tls⟩ := has
  dsimp only at marked hh hc hp hn
  obtain ⟨flags',hf',run⟩ := bound (show _ = ok a from run)
  cases YieldLoop.same_value (hf.symm.trans hf')
  obtain ⟨b,hb,run⟩ := bound run
  cases YieldLoop.same_value (marked.symm.trans hb)
  obtain ⟨headers',hh',run⟩ := bound (show _ = ok a from run)
  cases YieldLoop.same_value (hh.symm.trans hh')
  obtain ⟨count',hc',run⟩ := bound run
  cases YieldLoop.same_value (hc.symm.trans hc')
  unfold bald_pe_image_metadata.bald_pe_tls_alignment.placed at run
  obtain ⟨n,hn',run⟩ := bound run
  replace run := (same_largest _ _ _).symm.trans run
  have lt : i.val < headers.val.length := (List.getElem?_eq_some_iff.mp there).1
  refine (TlsAlignment.largest_covers run).2 i ?_ _ ?_
  · split at hn' <;> simp only [ok.injEq] at hn' <;> subst hn' <;> scalar_tac
  · have drop : bald_pe_write_plan.Placement.dropped at_ = ok false := by
      unfold bald_pe_write_plan.Placement.dropped
      rw [kept]
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq,
        bald_pe_write_plan.Disposition.read_discriminant,lift]
    have named : bald_pe_image_metadata.bald_coff_types.section_family.is_tls title = ok true := by rw [same_tls]; exact TlsAlignment.named_tls tls
    show bald_pe_image_metadata.bald_pe_tls_alignment.placed.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call _ _ (places,object,headers) i = _
    unfold bald_pe_image_metadata.bald_pe_tls_alignment.placed.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionU32.call
    obtain ⟨x,hx,is⟩ := Straight.result (Slice.index_usize_spec headers i lt)
    have : x = header := by rw [is]; exact (List.getElem?_eq_some_iff.mp there).2
    have hp : metadata.set_tls_alignment.closure.closure.Insts.CoreOpsFunctionFnTupleUsizeShared10Placement.call places i = ok at_ := hp
    have hn : metadata.set_tls_alignment.closure.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShared10SliceU8.call object i = ok title := hn
    simp [hp,drop,own,hn,named,hx,this]

private theorem calls {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → (∀ x ∈ xs, ∃ y ∈ ys, f x = ok y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = ok y := by
  intro xs ys run
  refine ⟨?_,ParLaws.each_from run⟩
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,one,run⟩ := bound (show _ = ok ys from run)
    obtain ⟨zs,rest,run⟩ := bound run
    cases YieldLoop.same_value run
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,.head _,one⟩
    · obtain ⟨w,there,is⟩ := ih rest z mem
      exact ⟨w,.tail _ there,is⟩

/-- **The directory of the image asks for enough alignment** for each thread-local section in the image. `m` is the image that Windows reads, `word` says that it has the
word from the file, and `s` is the section for the Lean linker. -/
theorem enough_written {par : bald_par.Par} {file file' : Slice Std.U8} {objects : Slice (Object (σ := σ))} {p : Prepared (σ := σ)} {d f record r}
    (run : metadata.set_tls_alignment par file objects p d f record = ok (r,file')) (room : ThreadFill.Room p d f file.val.length)
    {l : Link} {m : Memory} {a at_ : Nat} {t : Tls} (read : m.tlsAt a = Except.ok t) (place : ThreadFill.Word p d f at_)
    (word : m.number (a+4*m.width+4) 4 = Except.ok (LeFields.word file'.val at_)) {o} (mem : o ∈ p.placements.val.zip objects.val) {header} (has : Has o header)
    {s : PeLink.Section} (is : PeLink.alignment header.characteristics.val = Except.ok s.align) : l.align s ≤ t.align := by
  rcases ThreadFill.written run with ⟨_,no⟩ | ⟨at',als,sl,old,c,place',long,all,same,_,made,out⟩
  · exact absurd room no
  · have one : at'.val = at_ := by
      obtain ⟨s,n,hs,hn,_,h⟩ := place
      obtain ⟨s',n',hs',hn',_,h'⟩ := place'
      cases Option.some.inj (hs.symm.trans hs')
      cases YieldLoop.same_value (hn.symm.trans hn')
      rw [h,h']
    subst one
    rw [out,LeFields.word_self _ _ _ long] at word
    rw [same_bits] at made
    subst same
    obtain ⟨there,from_⟩ := calls all
    obtain ⟨y,ym,yes⟩ := there o mem
    refine PeTlsStage.enough made (fun a mem => ?_) read word ⟨y,ym,_,asks_covers has yes,is⟩
    obtain ⟨_,_,h⟩ := from_ a mem
    exact asks_fits h

#print axioms enough_written
end ThreadEnough
