import LinkReferenceScriptPhdrProofs
import LinkReferenceScriptProperty

/-! A note has a second, named view of the same bytes covered by the
ordinary load proof. A property payload must also have an exact
PT_GNU_PROPERTY view at that address and file offset. -/
namespace LinkReference.ScriptPhdr
open LinkObjects Relr.Dynamic Relr.Elf

variable {s : Spec} {j : Job} {machine flags : Nat} {b : ByteArray} {x : Span}

theorem property_payload (ok : check s j machine flags b) :
    PropertyPayload j (packed s j) := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i x ready
  unfold prepare at ready
  obtain ⟨_,payload,_⟩ := bind_read ready
  exact of_decide_eq_true (checked payload)

private theorem note_at {k : Nat} (ok : check s j machine flags b)
    (found : HasNote s (packed s j) k x) :
    ∃ (i : Nat) (d : Region.Decl) (h : Region.Header) (tags : List String),
      s.decls[i]? = some d ∧ (loads b)[i]? = some (program h) ∧ d.kind = k ∧
      (x.output,tags) ∈ Region.tagged [] ((packed s j).map Span.output) ∧
      d.name ∈ tags ∧ NoteView k x h := by
  obtain ⟨_,rows,_⟩ := implements ok
  obtain ⟨⟨i,d,h⟩,mem,kind,assigned,view⟩ := found
  obtain ⟨tags,selected,member,_⟩ := (Region.membership ..).mp assigned
  obtain ⟨bound,pair⟩ := List.mem_indexed mem
  rw [List.getElem_zip] at pair
  have current := Prod.mk.inj pair
  have pos : (headers s (packed s j))[i]? = some h :=
    List.getElem?_eq_some_iff.mpr ⟨_,current.2.symm⟩
  exact ⟨i,d,h,tags,List.getElem?_eq_some_iff.mpr ⟨_,current.1.symm⟩,
    by simp [rows,table,pos],kind,selected,member.1,view⟩

theorem published_note (ok : check s j machine flags b) (mem : x ∈ packed s j) (note : x.note) :
    ∃ (i : Nat) (d : Region.Decl) (h : Region.Header) (tags : List String),
      s.decls[i]? = some d ∧ (loads b)[i]? = some (program h) ∧ d.kind = 4 ∧
      (x.output,tags) ∈ Region.tagged [] ((packed s j).map Span.output) ∧
      d.name ∈ tags ∧ NoteView 4 x h :=
  note_at ok (((implements ok).2.2.2.1.1 x mem note).1)

private theorem exact_property {k : Nat} {h : Region.Header} (prop : x.property)
    (allowed : k = 4 ∨ k = propertyKind) (view : NoteView k x h) :
    program h = ⟨⟨k,x.output.pos.f,x.output.pos.v,x.output.size,x.output.size⟩,
      4,8,x.output.pos.lma⟩ := by
  obtain ⟨_,_,_,_,kind,flags,extent,_,_,file,physical,_,_,_,property⟩ := view
  rw [ite_eq_left prop] at property
  obtain ⟨_,align,size,addr⟩ := property
  simp only [addr,Nat.sub_self,Nat.add_zero] at file physical
  rcases allowed with rfl | rfl <;>
    simp [program,kind,flags,← extent,align,size,addr,← file,← physical,stackKind,propertyKind]

/-- Both declarations publish the same merged property payload. Their
slots differ, and neither includes bytes belonging to another section. -/
theorem property_views (ok : check s j machine flags b) (mem : x ∈ packed s j)
    (note : x.note) (prop : x.property) :
    let o := x.output
    ∃ i n : Nat, i ≠ n ∧
      (loads b)[i]? = some ⟨⟨4,o.pos.f,o.pos.v,o.size,o.size⟩,4,8,o.pos.lma⟩ ∧
      (loads b)[n]? = some ⟨⟨propertyKind,o.pos.f,o.pos.v,o.size,o.size⟩,4,8,o.pos.lma⟩ := by
  obtain ⟨i,_,_,_,_,a,_,_,_,plain⟩ := published_note ok mem note
  obtain ⟨n,_,_,_,_,z,_,_,_,property⟩ :=
    note_at ok (((implements ok).2.2.2.1.1 x mem note).2 prop)
  rw [exact_property prop (.inl rfl) plain] at a
  rw [exact_property prop (.inr rfl) property] at z
  refine ⟨i,n,?_,a,z⟩
  intro same
  rw [same,z] at a
  simp [propertyKind] at a

end LinkReference.ScriptPhdr
