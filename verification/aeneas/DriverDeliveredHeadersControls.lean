import DriverDeliveredHeaders

/-! Controls at the producer and runtime boundary. The PC share below
uses the translated row. Its placement and the header plan remain
parameters. No driver selection or reference-image witness is used. -/
namespace DriverDeliveredHeaders
open Aeneas Aeneas.Std Result LinkRoutes DriverJobJoin DriverProductionPublish
open DriverCommittedField DriverProductionOutcome LinkReference.Equivalence
open DriverProductionHeaders HeaderStage BaldStage SystemLink.Meaning
open DriverFieldTransfer.Controls bald_output_apply_x86_64_section

attribute [local instance] DriverFieldTransfer.Controls.instForeignCallsUnit_driverFieldTransferControls

theorem Outcome.refused {fs working path fatal count renameOk result a p b}
    (h : Outcome fs working path fatal count renameOk result a p b)
    (bad : (fatal = true ∧ count ≠ 0#u64) ∨ renameOk = false) :
    run fs working path fatal count renameOk result = none ∧
    ¬∃ out, run fs working path fatal count renameOk result = some out ∧ Named out working path a p b := by
  have denied := h.1.2.2.2.1 bad
  exact ⟨denied,by simp [denied]⟩

private theorem orderedStores (ws : List Stores) :
    stores (ordered (jobs ws)) = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change stores (((w.map some ++ [none]).map (0, ·)) ++
      (ordered (jobs ws)).map fun (i,a) => (i+1,a)) = w ++ ws.flatten
    rw [← ih]
    simp [stores,List.filterMap_map,Function.comp_def]

/-- Exhibit an actual five-job log. No disjointness assumption is
needed for this particular order, with no unwind stores. -/
theorem orderly (initial : ByteArray) (one : Content) (tables headers : Stores) :
    ∃ ticks log, DriverAppliedJobs.applyJobs (queue one [] tables headers) initial ticks =
      some (log,write (write (write (write initial one.inputs) one.notes) tables) headers) := by
  let ws := queue one [] tables headers
  have h := (DriverAppliedJobs.realizable (ws := ws) initial).mp (ordered_joined (jobs ws))
  rw [visible_eq,orderedStores] at h
  simpa only [ws,queue,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil,
    write_append] using show ∃ ticks log, DriverAppliedJobs.applyJobs ws initial ticks =
      some (log,write initial ws.flatten) from ⟨_,_,h⟩

private theorem fieldAfter {w} {s : BaldStage.Sections} {a} {u v : Slice U8} {p : Nat}
    (sites : LayoutStage.Sited s.outputs a)
    (left : Left w s a u.val v.val)
    (zone : ∀ i, p+3 ≤ i → i < p+7 → inputZone s a i)
    (field : Field p (bytesOf u)) : Field p (bytesOf v) := by
  have fits := field.1
  have size : (bytesOf v).size = (bytesOf u).size := by rw [size_of,size_of,left.size]
  have eq (i : Nat) (lo : p+3 ≤ i) (hi : i < p+7) :
      Relr.Elf.bytes (bytesOf v) i = Relr.Elf.bytes (bytesOf u) i := by
    obtain ⟨k,_,ne,notMeta,here⟩ := zone i lo hi
    obtain ⟨start,stop,other⟩ := sites.files k i here
    have outside : ¬headerZone s a i := by
      rintro (h | ⟨j,m,z⟩)
      · exact Nat.not_lt_of_ge start h
      by_cases e : j = k
      · subst j; exact m.elim ne notMeta
      exact other j e z
    have same : (bytesOf v).data[i]? = (bytesOf u).data[i]? := by
      rw [byte,byte,left.same i outside (Nat.not_le_of_lt stop)]
    have hv : i < (bytesOf v).size := by omega
    have hu : i < (bytesOf u).size := by omega
    rw [Array.getElem?_eq_getElem (xs := (bytesOf v).data) hv,
      Array.getElem?_eq_getElem (xs := (bytesOf u).data) hu] at same
    rw [Relr.Elf.bytes,Relr.Elf.bytes,dite_eq_left hv,dite_eq_left hu]
    exact congrArg UInt8.toNat (Option.some.inj same)
  have same : Relr.Store.read (Relr.Elf.bytes (bytesOf v)) (p+3) 4 =
      Relr.Store.read (Relr.Elf.bytes (bytesOf u)) (p+3) 4 := by
    apply List.map_congr_left
    intro i m
    have := List.mem_range.mp m
    exact eq _ (by omega) (by omega)
  exact ⟨size.symm ▸ fits,same.trans field.2.1,(congrArg Relr.value same).trans field.2.2⟩

private theorem initialPC {n : Nat} (fits : 4104 ≤ n) (M I : Bool) :
    ∃ u, row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      Field 4096 (write (LinkRoutes.zeros n) (contribution 4096 src (fieldPiece 3 u))) := by
  have size : (LinkRoutes.zeros n).size = n := Array.size_replicate
  obtain ⟨u,_,_,initial,ran,exec,_⟩ := DriverProductionPublish.live M I (LinkRoutes.zeros n) (size.symm ▸ fits)
  let ins := contribution 4096 src (fieldPiece 3 u)
  let content : Content := ⟨ins,[]⟩
  have apart : Apart (stages content [] [] []) := by simp [Apart,stages,content]
  have bounds : DriverFreshZeros.Bounded n (stages content [] [] []) := by
    intro t mt z mz
    simp only [stages,content,List.mem_cons,List.not_mem_nil,or_false,or_self] at mt
    rcases mt with rfl | rfl
    · exact Nat.lt_of_lt_of_le (interval (p := 4096) (rowStores ran).1 z mz).2 fits
    · contradiction
  have field := (DriverCommittedField.readback (one := content) (p := 4096) (n := n)
    (frames := []) (tables := []) (headers := []) (before := []) (later := []) ran
    (by simp only [content,ins,List.nil_append,List.append_nil]) fits (by simp) apart bounds exec).2.2
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  rw [static_file content [] [] [] _ joined apart] at image
  have nil (b : ByteArray) : write b [] = b := rfl
  simp only [content,nil] at image
  rw [image] at field
  exact ⟨u,ran,field⟩

/-- The displaced instruction alone cannot certify the ELF header.
Changing e_machine preserves all four bytes and defeats every reader. -/
theorem damaged {b : ByteArray} (field : Field 4096 b) :
    Field 4096 (store b (18,255)) ∧
    ∀ startup f, File.open (store b (18,255)) startup ≠ .ok f := by
  have fits := field.1
  obtain ⟨size,_,_⟩ := corruptMachine (b := b) (by omega) none
  have same : Relr.Store.read (Relr.Elf.bytes (store b (18,255))) (4096+3) 4 =
      Relr.Store.read (Relr.Elf.bytes b) (4096+3) 4 := by
    apply List.map_congr_left
    intro i m
    have := List.mem_range.mp m
    have lo : 4096 + 3 + i < b.size := by omega
    have hi : 4096 + 3 + i < (store b (18,255)).size := by omega
    rw [Relr.Elf.bytes,Relr.Elf.bytes,dite_eq_left hi,dite_eq_left lo]
    exact congrArg UInt8.toNat (Array.getElem_setIfInBounds_ne
      (xs := b.data) (i := 18) (a := 255) (j := 4096+3+i) lo (by omega))
  exact ⟨⟨size.symm ▸ fits,same.trans field.2.1,(congrArg Relr.value same).trans field.2.2⟩,
    fun startup => (corruptMachine (b := b) (by omega) startup).2.2⟩

/-- A closed control independent of all layout and header assumptions. -/
theorem altered (M I : Bool) :
    ∃ u, row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      let b := write (LinkRoutes.zeros 4104) (contribution 4096 src (fieldPiece 3 u))
      Field 4096 b ∧ Field 4096 (store b (18,255)) ∧
      ∀ startup f, File.open (store b (18,255)) startup ≠ .ok f := by
  obtain ⟨u,ran,field⟩ := initialPC (Nat.le_refl 4104) M I
  exact ⟨u,ran,field,damaged field⟩

/-- On any suitable header plan with the displacement in a loaded input
zone, construct the store lists and a five-job schedule. Stage the
computed image and read the installed name. No Records, Plan.Facts,
scheduler success, writer result or final contents are supplied. -/
theorem pc {ν τ : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign τ]
    (par : Par) (g : NoteBytes.Grows ν)
    {x w s a n} (ready : HeaderClaims.Ready τ x w s a n)
    (sites : LayoutStage.Sited s.outputs a) (alone : LayoutStage.Alone a)
    (fits : 4104 ≤ n) (zone : ∀ i, 4099 ≤ i → i < 4103 → inputZone s a i)
    {sym : Stores} (later : ∀ z ∈ sym, w.base.val ≤ z.1) (M I : Bool) :
    ∃ (u old : Slice U8), ∃ ns ts hs ticks log b out,
      let one : Content := ⟨contribution 4096 src (fieldPiece 3 u),ns⟩
      row.Section.row M false I lookup sec () false src record = ok (.Ok false,(),false,u) ∧
      bytesOf old = write (LinkRoutes.zeros n) one.inputs ∧ Projected ν τ par w old sym ns ts hs ∧
      DriverAppliedJobs.applyJobs (queue one [] ts hs) (LinkRoutes.zeros n) ticks = some (log,b) ∧
      run (fun _ => none) "tmp" "out" false 1#u64 true (some b) = some out ∧
      Named out "tmp" "out" a 4096 b ∧
      run (fun _ => none) "tmp" "out" true 1#u64 true (some b) = none ∧
      run (fun _ => none) "tmp" "out" false 0#u64 false (some b) = none ∧
      ∀ startup f, File.open (store b (18,255)) startup ≠ .ok f := by
  obtain ⟨u,ran,field⟩ := initialPC fits M I
  let ins := contribution 4096 src (fieldPiece 3 u)
  let initial := write (LinkRoutes.zeros n) ins
  have size : (LinkRoutes.zeros n).size = n := Array.size_replicate
  have len : initial.size = n := by unfold initial; rw [DriverExtent.write_size,size]
  obtain ⟨old,oldEq,oldSize⟩ := HeaderClaims.slice_of initial (len.symm ▸ ready.mapped)
  rw [len] at oldSize
  obtain ⟨ns,ts,hs,trace,new,made,written⟩ := produce par g ready sites oldSize later
  have execution : Execution ν τ par x s a (bytesOf old) (bytesOf new) :=
    ⟨sites,alone,w,old,new,by rw [size_of,oldSize]; exact ready,rfl,rfl,made⟩
  have set : Settled w s a n := ⟨ready.given,sites.files⟩
  have left := (leaves par g set (HeaderPlan.gives ready.shaped).1 ready.returns old oldSize).2 new made
  have finalField := fieldAfter (p := 4096) sites left zone (by rw [oldEq]; exact field)
  obtain ⟨ticks,log,executed⟩ := orderly (LinkRoutes.zeros n) ⟨ins,ns⟩ ts hs
  rw [oldEq] at written
  let fs : Publish.Disk := fun _ => none
  have staged : stage fs "tmp" (bytesOf new) "tmp" = some (bytesOf new) := by simp [stage]
  obtain ⟨out,installed,shown,gone,_⟩ := Publish.installed (path := "out") staged (by rfl)
  refine ⟨u,old,ns,ts,hs,ticks,log,bytesOf new,out,ran,oldEq,trace,?_,?_,?_,
    DriverProductionOutcome.refused _ _ _ _ _ _ _ (.inr (.inl ⟨rfl,by decide⟩)),
    DriverProductionOutcome.refused _ _ _ _ _ _ _ (.inr (.inr rfl)),
    (damaged finalField).2⟩
  · rw [written]; exact executed
  · rw [run_eq,deliver,Option.bind_some,release_eq]
    exact installed
  · refine ⟨shown,gone,finalField,?_⟩
    intro data found point
    have same := Option.some.inj (found.symm.trans shown)
    rw [same]
    obtain ⟨f,ok,eq,start,tags,entries,loads⟩ := opened execution g point
    exact ⟨f,ok,eq,eq.symm ▸ finalField,start,tags,entries,loads⟩

#print axioms Outcome.refused
#print axioms orderly
#print axioms damaged
#print axioms altered
#print axioms pc

end DriverDeliveredHeaders
