import LayoutImages
import DefaultStage
import NoteStage

/-! The PT_NOTE headers of an image: what `note_groups` and `note_segment` make of the notes gives the conditions of the claim about them. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace LayoutNotes
open LoadStage LayoutStage LayoutImages NoteStage bald_layout_note_groups
open LayoutHeaders (Loads)
variable {l : bald_output_program_headers.ElfHeaderLayout} {a : BaldStage.Addresses} {rows : List HeaderRows.Phdr} {i : SystemLink.Stages.LayoutImage}
  {ss ss' : List Step.Section} {start : Nat} {order : Slice LoadBody.Id}

/-- The writer of the headers has its own type for the same segment. -/
def Same (n : bald_layout_records.NoteSegment) (m : bald_output_program_headers.bald_layout_records.NoteSegment) : Prop :=
  m.offset = n.offset ∧ m.address = n.address ∧ m.size = n.size

/-- A loaded note lies in one of the PT_NOTE segments, which has its alignment. -/
theorem near (L : Laid (ss.map staged) (ss'.map staged) a start)
    {outsecs outsecs' : Slice bald_layout_merge_types.OutputSection} {ids : Slice bald_layout_merge_types.OutputSectionId}
    (p : Placed outsecs ids (ss.map staged)) (p' : ∀ (k : Nat) o, (ss'.map staged)[k]? = some o → Lives o → NoteGroups.At outsecs' ids k (noted o)) (anchors : Slice Std.I64)
    (starts : Slice (String × Std.U64)) (none_ : starts.val = []) {v : alloc.vec.Vec NoteGroups.Group} {ns : List bald_layout_records.NoteSegment}
    (run : note_groups outsecs ids (none,anchors) starts = ok v) (made : List.Forall₂ (fun g n => note_segment outsecs' ids g = ok n) v.val ns)
    (same : List.Forall₂ Same ns l.note_segments.val)
    {j : Nat} {s t : Step.Section} (q₀ : ss[j]? = some s) (q : ss'[j]? = some t) (on : t.flags.val.testBit 1) (ty : t.sh_type.val = 7) (some_ : 0 < s.size.val) :
    ∃ (x : Nat) (n : bald_layout_records.NoteSegment) (m : bald_output_program_headers.bald_layout_records.NoteSegment), ns[x]? = some n ∧ l.note_segments.val[x]? = some m ∧
      m.address.val ≤ t.addr.val ∧ t.addr.val + t.size.val ≤ m.address.val + m.size.val ∧ n.align = core.cmp.impls.OrdU64.max s.align 1#u64 := by
  obtain ⟨v',run',each,every⟩ := gathered L p p' anchors starts none_
  obtain rfl : v = v' := by simpa using run.symm.trans run'
  obtain ⟨fl,ty',-,-⟩ := L.same.2 j (staged s) (staged t) (by simp [q₀]) (by simp [q])
  obtain ⟨g,mg,lo,hi,al⟩ := every j (staged s) (by simp [q₀]) (by rw [← fl]; exact on) (by rw [← ty']; exact ty) some_
  obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp mg
  have len := made.length_eq
  have len' := same.length_eq
  obtain ⟨n,h',G,al'⟩ := each _ (List.getElem_mem hx)
  have h := (List.forall₂_iff_get.mp made).2 x hx (by omega)
  simp only [List.get_eq_getElem] at h
  have e := h.symm.trans h'
  simp only [Result.ok.injEq] at e
  obtain ⟨-,b,c⟩ := (List.forall₂_iff_get.mp same).2 x (by omega) (by omega)
  simp only [List.get_eq_getElem] at b c
  have inside_ := G.each j (staged t) lo hi (by simp [q])
  refine ⟨x,_,_,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega),?_,?_,by rw [e,al',al]; rfl⟩
  · rw [b,e]; exact inside_.1
  · rw [b,c,e]; exact inside_.2

theorem passed (W : Written l a rows i) (L : Laid (ss.map staged) (ss'.map staged) a start) (C : DefaultStage.Covers order ss' a)
    (still : ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → s'.sh_type.val = 7 → s'.size = s.size)
    {outsecs outsecs' : Slice bald_layout_merge_types.OutputSection} {ids : Slice bald_layout_merge_types.OutputSectionId}
    (p : Placed outsecs ids (ss.map staged)) (p' : ∀ (k : Nat) o, (ss'.map staged)[k]? = some o → Lives o → NoteGroups.At outsecs' ids k (noted o)) (anchors : Slice Std.I64)
    (starts : Slice (String × Std.U64)) (none_ : starts.val = []) {v : alloc.vec.Vec NoteGroups.Group} {ns : List bald_layout_records.NoteSegment}
    (run : note_groups outsecs ids (none,anchors) starts = ok v) (made : List.Forall₂ (fun g n => note_segment outsecs' ids g = ok n) v.val ns)
    (same : List.Forall₂ Same ns l.note_segments.val) :
    (∀ (k : Nat) o', a.outputs[k]? = some o' → Takes o' → 0 < o'.size.val → o'.sh_type.val = 7 → ∃ n ∈ l.note_segments.val,
      n.address.val ≤ o'.addr.val ∧ o'.addr.val + o'.size.val ≤ n.address.val + n.size.val) ∧
    ∀ n ∈ l.note_segments.val, n.size.val ≠ 0 → Loads l n.address.val n.offset.val n.size.val := by
  obtain ⟨v',run',each,-⟩ := gathered L p p' anchors starts none_
  obtain rfl : v = v' := by simpa using run.symm.trans run'
  have all_ : List.Forall₂ (fun g n => note_segment outsecs' ids g = ok n ∧ Gathers a (ss'.map staged) g.1.val g.2.1.val n) v.val ns := by
    refine List.forall₂_iff_get.mpr ⟨made.length_eq,fun x hx hy => ?_⟩
    have h := (List.forall₂_iff_get.mp made).2 x hx hy
    obtain ⟨n,h',g,-⟩ := each _ (List.get_mem v.val ⟨x,hx⟩)
    have e := h.symm.trans h'
    simp only [Result.ok.injEq] at e
    exact ⟨h,by rw [e]; exact g⟩
  refine ⟨fun k o' f takes some_ ty => ?_,fun m mm size => ?_⟩
  · obtain ⟨t,mt,l',e,whole⟩ := C.listed o' (List.mem_of_getElem? f) takes.1
    obtain rfl := whole ⟨takes.1,takes.2,some_⟩
    obtain ⟨j,q⟩ := List.mem_iff_getElem?.mp mt
    obtain ⟨s,q₀⟩ : ∃ s, ss[j]? = some s := ⟨_,List.getElem?_eq_getElem (by
      have := L.same.1
      simp only [List.length_map] at this
      rw [← this]; exact (List.getElem?_eq_some_iff.mp q).1)⟩
    have size := still j s t q₀ q ty
    obtain ⟨x,n,m,-,fm,lo,hi,-⟩ := near L p p' anchors starts none_ run made same q₀ q takes.1 ty (by rw [← size]; exact some_)
    exact ⟨m,List.mem_of_getElem? fm,lo,hi⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp mm
    have len := all_.length_eq
    have len' := same.length_eq
    obtain ⟨h,mh,lo,hi,off⟩ := ((List.forall₂_iff_get.mp all_).2 x (by omega) (by omega)).2.load
    obtain ⟨o,b,c⟩ := (List.forall₂_iff_get.mp same).2 x (by omega) hx
    simp only [List.get_eq_getElem] at lo hi off o b c
    unfold BaldStage.Addresses.loads at mh
    rw [W.segments] at mh
    obtain ⟨_,mg,rfl⟩ := List.mem_map.mp mh
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
    have lo : s.vaddr.val ≤ _ := lo
    have hi : _ ≤ s.vaddr.val + s.filesz.val := hi
    rw [c] at size
    have begin_ : a.start (HeaderStage.segment s) = s.offset.val := by
      unfold BaldStage.Addresses.start
      exact ite_eq_left (show s.filesz.val ≠ 0 by omega)
    have off : _ = a.start (HeaderStage.segment s) + (_ - s.vaddr.val) := off
    rw [begin_] at off
    exact ⟨s,ms,by rw [b]; exact lo,by rw [b,c]; exact hi,by rw [b,o]; exact off.symm⟩

#print axioms near
#print axioms passed
end LayoutNotes
