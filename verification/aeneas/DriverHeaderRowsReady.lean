import DriverHeaderRowsPass

/-! The note writer and the directory writer are separate translations.
Only the section copy, absence of optional notes and the order link
are used here. No assumption about a finished byte array. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderRows
open HeaderStage HeaderImage
set_option maxHeartbeats 1500000

/-- The output section carried into the note layout, in its own types. -/
def forNotes (x : HeaderRows.Section) : NoteBytes.Section :=
  ⟨x.name,x.flags,x.sh_type,x.script_command,x.align,x.size,x.entsize,x.addr,x.lma,x.offset,
   x.rank,x.mbind_node,x.inputs,x.script_name_primary,x.backend_metadata,x.script_input_policy⟩

structure NoNotes (w : Work) : Prop where
  arch : w.notes.arch = .X86_64
  outputs : w.notes.outsecs.val = w.layout.outsecs.val.map forNotes
  id : w.notes.build_id = none
  property : w.notes.gnu_property = none
  attributes : w.notes.riscv_attributes = none
  package_ : w.notes.package = none
  memtag : w.notes.memtag = none

variable {w : Work} {a : BaldStage.Addresses} {s : BaldStage.Sections}
  {rs : alloc.vec.Vec HeaderRows.Phdr} {size : Nat}

theorem NoNotes.absent (h : NoNotes w) {id k} : ¬ NoteBytes.Meta w.notes id k := by
  intro m
  cases m <;> simp_all [h.property,h.attributes,h.package_,h.memtag]

theorem Emitted.front {l} (e : Emitted l a rs) (alone : LayoutStage.Alone a) :
    a.headers ≤ a.finish := by
  have ne : a.segments ≠ [] := by
    intro nil
    have bad := e.permissions
    simp [BaldStage.Addresses.loads,nil] at bad
  obtain ⟨g,m,_,le⟩ := alone.front ne
  have top := e.extent (a.program g) (List.mem_map_of_mem m)
  exact le.trans ((Nat.le_add_left _ _).trans top)

theorem Emitted.given (e : Emitted w.layout a rs) (alone : LayoutStage.Alone a)
    (notes : NoNotes w) (split : a.finish ≤ w.base.val) (shaped : HeaderPlan.Shaped w size) :
    Given w s a size := by
  obtain ⟨ends,wired⟩ := HeaderPlan.gives shaped
  have heads := (e.front alone).trans split
  have base : w.base.val ≤ w.plan.shoff.val :=
    ends.start.trans ((Nat.le_add_right _ _).trans ends.apart)
  have bound : w.base.val ≤ size := base.trans ((Nat.le_add_right _ _).trans_eq ends.finish)
  refine ⟨e.described,⟨notes.arch,fun _ _ m => (notes.absent m).elim,by simp [notes.id]⟩,
    ?_,fun _ _ m => (notes.absent m).elim,by simp [notes.id],⟨heads,split,bound⟩,?_⟩
  · intro k x there
    rw [notes.outputs,List.getElem?_map] at there
    obtain ⟨y,found,rfl⟩ := Option.map_eq_some_iff.mp there
    exact (e.rowed (n := size)).outputs k y found
  · have small {α : Type} (v : Option α) : SectionRows.one v ≤ 1 := by
      unfold SectionRows.one; split <;> decide
    have := small w.plan.symtab_name
    have := small w.plan.strtab_name
    have := small w.plan.symtab_shndx
    have := ends.few
    have := e.described.headers
    rw [wired.shnum,wired.shoff]
    omega

/-- The directory may omit further indices but cannot introduce or
duplicate them. The build-ID name is queried only when present. -/
theorem labelled {xs before after ss}
    (ordered_ : DriverAddressPass.Input xs before after ss)
    (kept : (w.tail.order.val.map SectionRows.number).Sublist (after.val.map LoadBody.number))
    (off : w.notes.build_id = none) : Labelled w a := by
  obtain ⟨keep,f⟩ := ordered_.filter_
  rw [f] at kept
  exact ⟨(ordered_.row.once.sublist (List.filter_sublist.map LoadBody.number)).sublist kept,
    by simp [off],by simp [off]⟩

/-- Ready for the same work and region. Returns, Known and the overall
shape remain the independent obligations of the other writers. -/
theorem ready {τ : Type} [bald_output_section_headers.Foreign τ] {x : BaldStage.Settings}
    {xs before after ss}
    (e : Emitted w.layout a rs) (alone : LayoutStage.Alone a)
    (ordered_ : DriverAddressPass.Input xs before after ss)
    (kept : (w.tail.order.val.map SectionRows.number).Sublist (after.val.map LoadBody.number))
    (notes : NoNotes w) (split : a.finish ≤ w.base.val) (shaped : HeaderPlan.Shaped w size)
    (returns : SectionRows.Returns τ w.tail) (mapped : size ≤ Std.Usize.max)
    (known : HeaderNote.Known x s w) :
    HeaderClaims.Ready τ x w s a size ∧ Within w size := by
  have g : Given w s a size := e.given alone notes split shaped
  exact ⟨⟨g,shaped,e.rowed,labelled ordered_ kept notes.id,returns,mapped,known⟩,
    e.within (g.sorted.1.trans g.sorted.2.2) (g.sorted.2.1.trans g.sorted.2.2)⟩

#print axioms NoNotes.absent
#print axioms Emitted.front
#print axioms Emitted.given
#print axioms labelled
#print axioms ready
end DriverHeaderRows
