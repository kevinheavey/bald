import LinkReferenceSectionProofs

/-! Follow the section-boundary path through construction and both
audits. Read published values and relocated bytes at the actual load
addresses, including when unrelated constants were pooled. -/
namespace LinkReference.SectionBounds
open LinkObjects LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {r : Request} {v : View} {p : Plan} {j : Job} {x : Binding}
  {b : ByteArray} {stripped : Bool} {l : Layout}

theorem run_ok {initial : ResultOf α} {fallback : Plan → ResultOf α} {a : α}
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

def Loaded (j : Job) (l : Layout) (b : ByteArray) :=
  Implements j l b ∨ ∃ xs, Sharing.Verified j xs l b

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

theorem published_row (ok : provide r .ordinary = .ok (some p)) (m : x ∈ p.supplied)
    (file : Merge.validateJob p.job b = true) :
    let t := Merge.tables p.job (Sharing.aliases p.job)
    ∃ i, readSymbol b 8 t.st t.strings i =
      .ok ⟨x.edge.name.bytes,shnAbs,16,p.job.other x.edge.name.bytes 16,x.target.value,0⟩ := by
  have assigned := (winner ok m).2.1
  have mem : assignedLabel p.job x.assignment ∈ Merge.rows p.job (Sharing.aliases p.job) :=
    List.mem_append_right _ (List.mem_map_of_mem assigned)
  obtain ⟨ready,present,_⟩ := Merge.checked_image file
  obtain ⟨i,_,read,_⟩ := Merge.symbol_row ready present mem
  exact ⟨i,read⟩

theorem visibility (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied) :
    p.job.other x.edge.name.bytes 16 =
      if p.job.options.concealed x.edge.name.bytes then 2
      else if ((select p.job.source.input).flatMap Object.visibility).contains (x.edge.name.bytes,1) then 1
      else if ((select p.job.source.input).flatMap Object.visibility).contains (x.edge.name.bytes,2) then 2 else 3 := by
  simp [Job.other,Job.visibility,(winner ok m).2.2.1]

private theorem assigned_bytes (ok : provide r v = .ok (some p))
    (d : Assignment) (id : 0 ∈ p.job.absoluteIds)
    (win : lookup p.job.source.input (key d.name.bytes) = some d.defn)
    (file : Loaded p.job l b) {a : Site} (site : a ∈ sites p.job.source (oracle p.job.source.input))
    (use : a.key = some (key d.name.bytes)) :
    let pos := (atId l a.owner).address + a.offset
    let base := match a.kind with
      | .pc8 | .pc16 | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    let val := if a.kind.isSize then 0 else d.value
    memory b pos a.kind.form.width =
      (Relr.octets a.kind.form.width (a.kind.form.bits ((val : Int) + a.addend - base))).map some := by
  have scope := (provided ok).1.2.2.2
  have zero : atId l 0 = ⟨0,0,0⟩ := by
    rcases file with plain | ⟨_,merged⟩
    · exact plain.1.2.1.1 0 id
    · exact merged.2.2.1.2.1.1 0 id
  have addr : target l d.defn = d.value := by
    change (atId l 0).address + d.value = _
    rw [zero]
    exact Nat.zero_add _
  have stored : let f := place l (oracle p.job.source.input) a
                memory b f.place f.width = f.write.bytes.map some := by
    rcases file with plain | ⟨_,merged⟩
    · exact (loaded plain scope site).2
    · exact (Sharing.loaded merged scope site).2
  rw [lookup_oracle] at win
  have length : d.defn.size = 0 := rfl
  cases h : a.kind <;>
    simpa [place,use,win,h,targetFor,LinkLayout.Kind.isSize,addr,length,Field.write,Field.width,
      Field.expression,Field.base,Relr.FileHistory.word,Relr.order] using stored

theorem relocated (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied)
    (file : Loaded p.job l b) {a : Site} (site : a ∈ sites p.job.source (oracle p.job.source.input))
    (use : a.key = some (key x.edge.name.bytes)) :
    let pos := (atId l a.owner).address + a.offset
    let base := match a.kind with
      | .pc8 | .pc16 | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    let val := if a.kind.isSize then 0 else x.target.value
    memory b pos a.kind.form.width =
      (Relr.octets a.kind.form.width (a.kind.form.bits ((val : Int) + a.addend - base))).map some := by
  obtain ⟨_,assigned,_,win⟩ := winner ok m
  exact assigned_bytes ok x.assignment (assignment_base assigned) win file site use

/-- Even if both ends are absent, every live relocation still uses
its own addend, place and width. A size field also receives zero. -/
theorem weak_relocated (ok : provide r v = .ok (some p)) {s : Edge} (m : s ∈ p.absent)
    (file : Loaded p.job l b) {a : Site} (site : a ∈ sites p.job.source (oracle p.job.source.input))
    (use : a.key = some (key s.name.bytes)) :
    let pos := (atId l a.owner).address + a.offset
    let base := match a.kind with
      | .pc8 | .pc16 | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    memory b pos a.kind.form.width =
      (Relr.octets a.kind.form.width (a.kind.form.bits (a.addend - base))).map some := by
  obtain ⟨_,_,id,win⟩ := weak_zero ok m
  simpa [dormant] using assigned_bytes ok (dormant s) id win file site use

end LinkReference.SectionBounds
