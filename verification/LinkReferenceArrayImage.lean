import LinkReferenceArrayProofs
import LinkReferenceSectionImage

/-! An array's physical interval has no holes or trailing padding.
Read each absolute pointer at its original byte offset within the
contribution, using the actual ELF64 relocation and symbol slot. -/
namespace LinkReference.Arrays
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects Packing LinkLayout
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

private def Whole (p : Part) := p.alignment = 8 ∧ p.size % 8 = 0

private theorem vector {ps : List Part} {n : Nat} (aligned : n % 8 = 0)
    (whole : ∀ p ∈ ps, Whole p) :
    finish n ps [] = n + (ps.map Part.size).sum ∧
    ∀ (xs : List Part) p ys, ps = xs ++ p :: ys →
      Piece.mk p (n + (xs.map Part.size).sum) ∈ Packing.place n ps [] := by
  induction ps generalizing n with
  | nil => simp [finish]
  | cons a ps ih =>
    obtain ⟨⟨align,size⟩,rest⟩ := List.forall_mem_cons.mp whole
    have step : start a n = n := by
      have h := slot_start a n
      simp [align] at h
      omega
    have next := ih (n := n+a.size) (by omega) rest
    simp only [finish,Packing.place,List.headD_nil,List.tail_nil,Nat.add_zero,step,next.1,
      List.map_cons,List.sum_cons,Nat.add_assoc,true_and]
    intro xs p ys eq
    cases xs with
    | nil => simp at eq; simp [eq]
    | cons x xs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      exact List.mem_cons_of_mem _ (by simpa [Nat.add_assoc] using next.2 xs p ys tail)

private theorem width {g : Packing.Group} (whole : ∀ p ∈ g.parts, Whole p) : 8 ∣ g.align := by
  have lower := Group.alignment (g := g) (p := g.first) List.mem_cons_self
  rw [(whole _ List.mem_cons_self).1] at lower
  have upper : g.natural ≤ 8 := by
    unfold Group.natural
    generalize g.parts = ps at whole ⊢
    induction ps with
    | nil => decide
    | cons a ps ih =>
      obtain ⟨⟨align,_⟩,rest⟩ := List.forall_mem_cons.mp whole
      rw [List.foldr_cons,align]
      have bound := ih rest
      omega
  by_cases big : 3 ≤ g.exponent
  · rw [Group.align,Nat.max_eq_left (Nat.le_trans upper
      (show 2^3 ≤ 2^g.exponent from Nat.pow_le_pow_right (by decide) big))]
    exact Nat.pow_dvd_pow 2 big
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) (show g.exponent ≤ 3 by omega)
  have eq : g.align = 8 := by unfold Group.align at *; omega
  rw [eq]; exact Nat.dvd_refl _

variable {r : Request} {j : Job} {h : OutputSection}

private theorem no_gaps (ps : List Part) (n : Nat) {ds : List Nat} (zero : ds.all (· == 0)) :
    finish n ps ds = finish n ps [] ∧ Packing.place n ps ds = Packing.place n ps [] := by
  have step (xs : List Nat) (h : xs.all (· == 0)) :
      xs.headD 0 = 0 ∧ xs.tail.all (· == 0) := by
    cases xs with
    | nil => simp
    | cons => simpa using h
  induction ps generalizing n ds with
  | nil => simp only [finish,Packing.place,(step ds zero).1,List.headD_nil,and_self]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := step ds zero
    simp only [finish,Packing.place,a,List.headD_nil,List.tail_nil,Nat.add_zero]
    exact ⟨(ih _ b).1,congrArg (_ :: ·) (ih _ b).2⟩

theorem dense (ok : prepare r = .ok j)
    (mem : h ∈ outputs j) (array : h.row.array.isSome) :
    let ps := h.placed.group.parts
    h.row.size = (ps.map Part.size).sum ∧
    ∀ (xs : List Part) p ys, ps = xs ++ p :: ys →
      Piece.mk p (h.row.addr + (xs.map Part.size).sum) ∈ h.placed.pieces := by
  have plan : h.placed.group ∈ (design j).groups := by
    rw [← output_groups]
    exact List.mem_map_of_mem mem
  obtain ⟨k,family⟩ := Option.isSome_iff_exists.mp array
  obtain ⟨padding,_,all⟩ := typed ok plan List.mem_cons_self family
  have whole : ∀ p ∈ h.placed.group.parts, Whole p := by
    intro p m
    have live : p ∈ j.parts :=
      (design j).perm.mem_iff.mp (List.mem_flatMap.mpr ⟨_,plan,m⟩)
    have isArray : (LinkArrays.family p.name).isSome := by
      exact Option.isSome_iff_exists.mpr ⟨k,all p m⟩
    obtain ⟨_,_,_,_,origins⟩ := prepared ok
    rcases origins p live with ⟨_,_,rfl⟩ | ⟨_,_,_,_,origin⟩
    · simp only [commonPart] at isArray
      split at isArray <;> contradiction
    obtain ⟨_,_,_,size,align,_⟩ := source origin (.inr isArray)
    exact ⟨align,size⟩
  have base := (begins (output_mem mem).2).2
  have aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (width whole) (Nat.dvd_of_mod_eq_zero base))
  obtain ⟨size,pieces⟩ := vector aligned whole
  obtain ⟨endEq,piecesEq⟩ := no_gaps h.placed.group.parts h.placed.addr padding
  simp only [OutputSection.row,Placed.stop,Placed.pieces,endEq,piecesEq,size,Nat.add_sub_cancel_left,true_and]
  exact pieces

theorem callback_at {p : Part} {inputs idx b f s} {pos : Nat} {l : Layout} {out : ByteArray}
    (src : Origin inputs p idx b f s) (array : LinkArrays.isArray s.kind ∨ (LinkArrays.family p.name).isSome)
    (scope : Supported j) (file : SectionBounds.Loaded j l out)
    (live : p.block ∈ kept j.source (oracle j.source.input))
    (slot : pos ∈ rowOffsets f s) (kind : number b (pos+8) 4 = 1)
    (index : number b (pos+12) 4 ≠ 0) :
    let i := number b (pos+12) 4
    ∃ sym, f.symbols[i]? = some sym ∧
      let k := if sym.binding = 0 then localKey idx i else key sym.name
      let addr := ((lookup j.source.input k).map (target l)).getD 0
      let addend := signed64 (number b (pos+16) 8)
      memory out ((atId l p.block.id).address + LinkLegacy.destination b f s pos) 8 =
        (Relr.octets 8 (Form.wide.bits ((addr : Int) + addend))).map some := by
  obtain ⟨_,_,_,_,_,_,init⟩ := source src array
  obtain ⟨_,_,rs,complete,rows⟩ := exact_rows src init
  have active : pos ∈ activeRows b s (rowOffsets f s) :=
    List.mem_filter.mpr ⟨slot,by simp [skipRow,kind]⟩
  obtain ⟨n,atRow⟩ := List.mem_iff_getElem?.mp active
  obtain ⟨a,atSite,record⟩ := rows.2.2 n pos atRow
  have site : a ∈ sites j.source (oracle j.source.input) := by
    refine List.mem_flatMap.mpr ⟨p.block,live,?_⟩
    rw [complete]
    exact List.mem_append_left _ (List.mem_of_getElem? atSite)
  rcases record with ⟨zero,_⟩ | ⟨_,sym,raw,owner,offset,code,operand,addend,_⟩
  · contradiction
  rw [kind] at code
  have ty : a.kind = .abs64 := by simpa [kindOf,pure,Except.pure] using code.symm
  have bytes : let field := LinkPlan.place l (oracle j.source.input) a
               memory out field.place field.width = field.write.bytes.map some := by
    rcases file with plain | ⟨_,shared⟩
    · exact (loaded plain scope site).2
    · exact (Sharing.loaded shared scope site).2
  refine ⟨sym,raw,?_⟩
  simpa [LinkPlan.place,ty,owner,offset,operand,addend,targetFor,Kind.isSize,Kind.form,Form.width,
    Field.write,Field.width,Field.expression,Field.base,Relr.FileHistory.word,Relr.order,lookup_oracle]
    using bytes

theorem callback {p : Part} {inputs idx b f s} {pos : Nat} {l : Layout} {out : ByteArray}
    (src : Origin inputs p idx b f s) (array : LinkArrays.isArray s.kind)
    (scope : Supported j) (file : SectionBounds.Loaded j l out)
    (live : p.block ∈ kept j.source (oracle j.source.input))
    (slot : pos ∈ rowOffsets f s) (kind : number b (pos+8) 4 = 1)
    (index : number b (pos+12) 4 ≠ 0) :
    let i := number b (pos+12) 4
    ∃ sym, f.symbols[i]? = some sym ∧
      let k := if sym.binding = 0 then localKey idx i else key sym.name
      let addr := ((lookup j.source.input k).map (target l)).getD 0
      let addend := signed64 (number b (pos+16) 8)
      memory out ((atId l p.block.id).address + number b pos 8) 8 =
        (Relr.octets 8 (Form.wide.bits ((addr : Int) + addend))).map some := by
  have ne : s.kind ≠ 1 := by intro h; simp [h,LinkArrays.isArray] at array
  simpa [LinkLegacy.destination,LinkLegacy.reversed,ne] using
    callback_at src (.inl array) scope file live slot kind index

end LinkReference.Arrays
