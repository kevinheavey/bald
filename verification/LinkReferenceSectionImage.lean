import LinkReferenceSectionProofs

/-! Follow the section-boundary path through both constructors and both
audits. Read published values and relocated bytes at the actual load
addresses, including when unrelated constants were pooled. -/
namespace LinkReference.SectionBounds
open LinkObjects LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {r : Request} {v : View} {p : Plan} {j : Job} {x : Binding}
  {b : ByteArray} {pool stripped : Bool} {l : Layout}

private theorem run_ok {initial : ResultOf α} {fallback : Plan → ResultOf α} {a : α}
    (ok : run r v initial fallback = .ok a) :
    initial = .ok a ∨ ∃ p, provide r v = .ok (some p) ∧ fallback p = .ok a := by
  unfold run at ok
  split at ok
  · cases ok
    exact .inl rfl
  · right
    obtain ⟨_,found,next⟩ := bind_read ok
    split at next <;> try contradiction
    exact ⟨_,found,next⟩

theorem write_correct (ok : write pool j = .ok b) : validateJob pool j b = true := by
  cases pool with
  | true => exact Merge.write_correct ok
  | false =>
    unfold write at ok
    simp only [Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i out built
    cases ok
    exact (validate_iff ..).mpr (build_correct built)

theorem check_iff :
    check r pool b = true ↔ (if pool then Merge.check r b else Boundaries.check r b) = true ∨
      ∃ p, provide r (if pool then .pooled else .ordinary) = .ok (some p) ∧
        validateJob pool p.job b = true := by
  unfold check
  generalize (if pool then Merge.check r b else Boundaries.check r b) = normal
  unfold run
  cases normal
  · generalize found : provide r (if pool then .pooled else .ordinary) = d
    cases d with
    | error => simp [need,Bind.bind,Except.bind,Except.toOption]
    | ok o =>
      cases o with
      | none => simp [need,Bind.bind,Except.bind,Except.toOption]; rfl
      | some p =>
        cases h : validateJob pool p.job b <;> simp [need,Bind.bind,Except.bind,Except.toOption,h]
  · simp [need,pure,Except.pure,Except.toOption]

theorem link_correct (ok : link r pool = .ok b) : check r pool b = true := by
  apply check_iff.mpr
  rcases run_ok ok with plain | ⟨p,found,made⟩
  · left
    cases pool with
    | true => exact Merge.link_correct plain
    | false =>
      obtain ⟨plan,parsed,file⟩ := Boundaries.linked plain
      simp only [Bool.false_eq_true,↓reduceIte,Boundaries.check,parsed,(validate_iff ..).mpr file]
  exact .inr ⟨p,found,write_correct made⟩

def Loaded (j : Job) (l : Layout) (b : ByteArray) :=
  Implements j l b ∨ ∃ xs, Sharing.Verified j xs l b

theorem checked_image (ok : validateJob pool j b = true) (scope : Supported j) :
    Loaded j (if pool then Merge.placement j (Sharing.aliases j) else layout j) b := by
  cases pool with
  | false => exact .inl (implements ((validate_iff ..).mp ok) scope)
  | true =>
    change Merge.validateJob j b = true at ok
    simp only [Merge.validateJob,Runtime.Image.check,Bool.and_eq_true,decide_eq_true_eq,
      validateAt_iff] at ok
    exact .inr ⟨_,Merge.verified ok.1 ok.2.1 ok.2.2⟩

theorem audited (ok : audit r b stripped = .ok l) :
    (∃ p, Boundaries.resolve r (some (loads b)) = .ok p ∧ Loaded p.job l b) ∨
    (∃ p, provide r (.audit b stripped) = .ok (some p) ∧ Loaded p.job l b) := by
  rcases run_ok ok with plain | ⟨p,found,next⟩
  · obtain ⟨plan,resolved,file⟩ := Sharing.audited plain
    exact .inl ⟨plan,resolved,file.imp_right fun h => ⟨_,h⟩⟩
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,accepted,last⟩ := bind_read next
  cases last
  have valid := checked accepted
  refine .inr ⟨p,found,?_⟩
  dsimp only [Sharing.accept] at valid
  split at valid
  · exact .inl ((verifyAt_iff ..).mp valid)
  · exact .inr ⟨_,Sharing.verify_iff.mp valid⟩

theorem published_row (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied)
    (file : validateJob pool p.job b = true) :
    let t := if pool then Merge.tables p.job (Sharing.aliases p.job) else outputTables p.job
    ∃ i, readSymbol b 8 t.st t.strings i =
      .ok ⟨x.edge.name.bytes,shnAbs,16,p.job.other x.edge.name.bytes 16,x.target.value,0⟩ := by
  have assigned := (winner ok m).2.1
  let sym := assignedLabel p.job x.assignment
  cases pool with
  | true =>
    change Merge.validateJob p.job b = true at file
    simp only [Merge.validateJob,Runtime.Image.check,Bool.and_eq_true,decide_eq_true_eq] at file
    have mem : sym ∈ Merge.rows p.job (Sharing.aliases p.job) :=
      List.mem_append_right _ (List.mem_map_of_mem assigned)
    obtain ⟨i,_,read,_⟩ := Merge.symbol_row file.1 file.2.1 mem
    exact ⟨i,read⟩
  | false =>
    let t := outputTables p.job
    have image := (validate_iff p.job b).mp file
    have cells : Present b t.cells := (Present.append image.1.2).2
    have space : t.shoff ≤ b.size := by rw [image.1.1]; exact Nat.le_add_right ..
    have tail : sym ∈ t.symbols.tail :=
      (output_labels p.job).mpr (List.mem_append_right _ (List.mem_map_of_mem assigned))
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_tail tail)
    exact ⟨i,(OutputTables.symbol_row cells space slot (.inl (List.mem_map_of_mem tail))
      x.edge.name.clean).1⟩

theorem visibility (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied) :
    p.job.other x.edge.name.bytes 16 =
      if ((select p.job.source.input).flatMap Object.visibility).contains (x.edge.name.bytes,2) ||
         p.job.options.privateMarker x.edge.name.bytes then 2 else 3 := by
  simp [Job.other,Job.visibility,(winner ok m).2.2.1]

theorem relocated (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied)
    (file : Loaded p.job l b) {a : Site} (site : a ∈ sites p.job.source (oracle p.job.source.input))
    (use : a.key = some (key x.edge.name.bytes)) :
    let pos := (atId l a.owner).address + a.offset
    let base := match a.kind with
      | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    let val := if a.kind.isSize then 0 else x.target.value
    memory b pos a.kind.form.width =
      (Relr.octets a.kind.form.width (a.kind.form.bits ((val : Int) + a.addend - base))).map some := by
  have scope := (provided ok).1.2.2.2
  obtain ⟨_,assigned,_,win⟩ := winner ok m
  have id := assignment_base assigned
  have zero : atId l 0 = ⟨0,0,0⟩ := by
    rcases file with plain | ⟨_,merged⟩
    · exact plain.1.2.1.1 0 id
    · exact merged.2.2.1.2.1.1 0 id
  have addr : target l x.assignment.defn = x.target.value := by
    change (atId l 0).address + x.target.value = _
    rw [zero]
    exact Nat.zero_add _
  have stored : let f := place l (oracle p.job.source.input) a
                memory b f.place f.width = f.write.bytes.map some := by
    rcases file with plain | ⟨_,merged⟩
    · exact (loaded plain scope site).2
    · exact (Sharing.loaded merged scope site).2
  rw [lookup_oracle] at win
  have length : x.assignment.defn.size = 0 := rfl
  cases h : a.kind <;>
    simpa [place,use,win,h,targetFor,LinkLayout.Kind.isSize,addr,length,Field.write,Field.width,
      Field.expression,Field.base,Relr.FileHistory.word,Relr.order] using stored

end LinkReference.SectionBounds
