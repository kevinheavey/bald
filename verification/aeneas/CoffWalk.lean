import CoffLoop

/-! The whole loop over the symbols of an object. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffSymbols CoffDeclare CoffComdats CoffLoop
namespace CoffWalk

/-- A symbol that declares a section, as Bald keeps it: at the start of section `n`, counted from zero. -/
def Moved (data : Slice Std.U8) (h : PeLink.Header) (row : PeLink.Row) (n : Nat) (s : bald_coff_types.Symbol) : Prop :=
  ∃ (t : bald_coff_types.Symbol) (m : Std.I32), Row data h row t ∧ s = { t with value := 0#u32, section_number := m } ∧ m.val = (n : Int)+1

/-- The declaring rows, with Bald's symbols and headers for them. The first section is `n`. -/
def Slots (data : Slice Std.U8) (h : PeLink.Header) : Nat → List PeLink.Row → List (Std.Usize × bald_coff_types.Symbol) → List bald_coff_types.SectionHeader → Prop
  | _, [], [], [] => True
  | n, r :: rs, d :: ds, x :: xs => d.1.val = r.place ∧ Moved data h r n d.2 ∧ Declared r x ∧ Slots data h (n+1) rs ds xs
  | _, _, _, _ => False

theorem above {b : ByteArray} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {place : Nat}, PeLink.Chain b h place rows → ∀ r ∈ rows, place ≤ r.place
  | [], _, _, _, hr => by cases hr
  | r :: rows, place, ⟨_,_,is,_,rest⟩, x, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · have := above rest x hr; omega

/-- A row that the Lean linker reads is in the file. -/
theorem row_room {data : Slice Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} (read : PeLink.rowAt (bytes data.val) h place = .ok row) :
    h.row place+8 ≤ data.val.length := by
  unfold PeLink.rowAt at read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  dsimp only at read
  have : ∃ v, CoreLink.field (bytes data.val) (h.row place+8) 4 = .ok v := by
    split at read
    · obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨v,hv,read⟩ := CoreLink.bind_ok.mp read
      exact ⟨v,hv⟩
    · obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨v,hv,read⟩ := CoreLink.bind_ok.mp read
      exact ⟨v,hv⟩
  obtain ⟨v,hv⟩ := this
  have := (PeLink.field_ok hv).1
  rw [LinkBytes.bytes_size] at this
  omega

/-- **All rounds of the loop.** What is no symbol is marked, and each declared section follows the others. -/
theorem all_rounds {data : Slice Std.U8} {h : PeLink.Header} {f : Fixed} : ∀ (rows : List PeLink.Row) (w : Walk), Going data h f w →
    PeLink.Chain (bytes data.val) h w.place.val rows → (∀ r ∈ rows, r.sect ≤ h.sections) →
    ∃ v ds xs, w.run f = v.run f ∧ Going data h f v ∧ v.place.val = h.rows ∧
      (v.records.bytes,v.records.start,v.records.count,v.records.big) = (w.records.bytes,w.records.start,w.records.count,w.records.big) ∧
      (∀ k, marked v.records.auxiliary k = (marked w.records.auxiliary k || decide (w.place.val ≤ k ∧ k < h.rows ∧ ∀ r ∈ rows, r.place ≠ k))) ∧
      v.sections.list = w.sections.list ++ xs ∧ v.declared.val = w.declared.val ++ ds ∧ Slots data h w.sections.list.length (rows.filter PeLink.Row.declares) ds xs ∧
      v.comdats.val.map seen = rows.foldl (track data h f.flag) (w.comdats.val.map seen) ∧
      CoffIndex.view v.index = rows.foldl (CoffIndex.Says.row (named data h)) (CoffIndex.view w.index) := by
  intro rows
  induction rows with
  | nil =>
    intro w g chain _
    have chain : h.rows ≤ w.place.val := chain
    have := g.inside
    refine ⟨w,[],[],rfl,g,by omega,rfl,fun k => ?_,by simp,by simp,trivial,rfl,rfl⟩
    have : ¬ (w.place.val ≤ k ∧ k < h.rows ∧ ∀ r ∈ ([] : List PeLink.Row), r.place ≠ k) := by omega
    rw [decide_eq_false this,Bool.or_false]
  | cons r rows ih =>
    intro w g chain sects
    obtain ⟨lt,read,is,room,rest⟩ := chain
    have fits := row_room read
    have later (v : Walk) (st : Stepped data h f w v r) {k : Nat} : (marked v.records.auxiliary k || decide (v.place.val ≤ k ∧ k < h.rows ∧ ∀ x ∈ rows, x.place ≠ k)) =
        (marked w.records.auxiliary k || decide (w.place.val ≤ k ∧ k < h.rows ∧ ∀ x ∈ r :: rows, x.place ≠ k)) := by
      rw [st.marks,Bool.or_assoc]
      congr 1
      rw [← Bool.decide_or]
      have low : ∀ x ∈ rows, v.place.val ≤ x.place := by rw [st.place,← Nat.add_right_comm]; exact fun x hx => by have := above rest x hx; omega
      apply decide_eq_decide.mpr
      have := st.place
      constructor
      · rintro (⟨a,b⟩ | ⟨a,b,c⟩)
        · refine ⟨by omega,by omega,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := low x hx; omega
        · refine ⟨by omega,b,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact c x hx
      · rintro ⟨a,b,c⟩
        by_cases here : k < v.place.val
        · have := c r (List.mem_cons_self ..)
          exact .inl ⟨by omega,here⟩
        · exact .inr ⟨by omega,b,fun x hx => c x (List.mem_cons_of_mem _ hx)⟩
    have sects' : ∀ x ∈ rows, x.sect ≤ h.sections := fun x hx => sects x (List.mem_cons_of_mem _ hx)
    have on (v : Walk) (st : Stepped data h f w v r) : PeLink.Chain (bytes data.val) h v.place.val rows := by rw [st.place]; exact rest
    cases kind : r.declares with
    | false =>
      obtain ⟨u,run,gu,st,same,same'⟩ := step_plain g lt read room (sects r (List.mem_cons_self ..)) fits kind
      obtain ⟨v,ds,xs,run',gv,last,keep,marks,cv,dv,slots,defs,listed⟩ := ih u gu (on u st) sects'
      rw [List.filter_cons,kind,← same]
      refine ⟨v,ds,xs,run.trans run',gv,last,keep.trans st.same,fun k => (marks k).trans (later u st),cv,by rw [dv,same'],slots,by rw [defs,st.comdats]; rfl,by rw [listed,st.index]; rfl⟩
    | true =>
      obtain ⟨u,x,s,n,run,gu,st,cu,dx,du,nv,rs⟩ := step_declares g lt read room fits kind
      obtain ⟨v,ds,xs,run',gv,last,keep,marks,cv,dv,slots,defs,listed⟩ := ih u gu (on u st) sects'
      rw [List.filter_cons,kind]
      refine ⟨v,_ :: ds,x :: xs,run.trans run',gv,last,keep.trans st.same,fun k => (marks k).trans (later u st),by rw [cv,cu]; simp,by rw [dv,du,List.append_assoc]; rfl,?_,by rw [defs,st.comdats]; rfl,by rw [listed,st.index]; rfl⟩
      rw [cu,List.length_append,List.length_singleton] at slots
      exact ⟨is.symm,⟨s,n,rs,rfl,nv⟩,dx,slots⟩

#print axioms all_rounds
end CoffWalk
