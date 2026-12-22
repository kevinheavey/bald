import LinkReferenceBoundaries
import LinkReferenceCommands

/-! Recover the ordinary resolution before synthesis and read each
generated value back from the linked file's actual program headers. -/
namespace LinkReference.Boundaries
open LinkResolve LinkPlan LinkLayout LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

variable {r : Request} {p : Plan} {out : ByteArray} {external : Option (List Program)}

/-- No linker-provided definition displaces an input winner or changes
the order or identity of the selected input files. -/
def Unresolved (r : Request) (j : Job) (s : Symbol) :=
  ∃ ms i parts absolute, r.members = .ok ms ∧
    decodeWith r.regular ms r.options .reference = .ok (i,parts,absolute) ∧
    (select j.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
    s ∈ available r i parts ∧ lookup i (key s.name.bytes) = none ∧
    ∃ ref ∈ (select i).flatMap Object.refs, ref.key = key s.name.bytes

theorem resolvedWith {loadMap} (ok : resolveWith r loadMap = .ok p) :
    ∃ ps, prepare (supply r p.supplied ps) = .ok p.job ∧
      ∀ s ∈ p.supplied, Unresolved r p.job s ∧
        value ps s.kind = value (loadMap p.job) s.kind := by
  unfold resolveWith at ok
  split at ok
  · rename_i j parsed
    cases ok
    exact ⟨[],by simpa [supply] using parsed,by simp⟩
  obtain ⟨ms,read,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨⟨i,parts,abs⟩,decoded,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  dsimp only at more
  split at more <;> try contradiction
  obtain ⟨trial,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨j,parsed,more⟩ := bind_read more
  obtain ⟨_,same,more⟩ := bind_read more
  obtain ⟨_,stable,last⟩ := bind_read more
  cases last
  refine ⟨_,parsed,?_⟩
  intro s mem
  have request := (List.mem_filter.mp mem).2
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at request
  exact ⟨⟨ms,i,parts,abs,read,decoded,of_decide_eq_true (checked same),
    (List.mem_filter.mp mem).1,request.2,request.1⟩,
    beq_iff_eq.mp (List.all_eq_true.mp (checked stable) s mem)⟩

theorem winnerWith {loadMap} (ok : resolveWith r loadMap = .ok p) {s : Symbol} (mem : s ∈ p.supplied) :
    Unresolved r p.job s ∧ lookup p.job.source.input (key s.name.bytes) =
      some (assignment (loadMap p.job) s).defn := by
  obtain ⟨ps,parsed,claims⟩ := resolvedWith ok
  obtain ⟨missing,same⟩ := claims s mem
  have assigned : assignment ps s ∈ (supply r p.supplied ps).options.definitions :=
    List.mem_append_right _ (List.mem_map_of_mem mem)
  have win := assignment_wins parsed assigned
  refine ⟨missing,?_⟩
  simpa only [assignment,same] using win

theorem resolved (ok : resolve r external = .ok p) :
    ∃ ps, prepare (supply r p.supplied ps) = .ok p.job ∧
      ∀ s ∈ p.supplied, Unresolved r p.job s ∧
        value ps s.kind = value (external.getD (programs p.job)) s.kind := resolvedWith ok

theorem winner (ok : resolve r external = .ok p) {s : Symbol} (mem : s ∈ p.supplied) :
    Unresolved r p.job s ∧ lookup p.job.source.input (key s.name.bytes) =
      some (assignment (external.getD (programs p.job)) s).defn := winnerWith ok mem

theorem published (ok : resolve r none = .ok p) (file : Executable p.job out)
    {s : Symbol} (mem : s ∈ p.supplied) :
    let t := outputTables p.job
    ∃ i sym, readInfoAs 8 2 out = .ok t.decoded ∧ t.decoded.symbols[i]? = some sym ∧
      t.firstGlobal ≤ i ∧ sym.name = s.name.bytes ∧ sym.sect = inputAbs ∧
      sym.value = value (loads out) s.kind ∧ sym.size = 0 := by
  obtain ⟨ps,parsed,claims⟩ := resolved ok
  have assigned : assignment ps s ∈ (supply r p.supplied ps).options.definitions :=
    List.mem_append_right _ (List.mem_map_of_mem mem)
  have label : assignedLabel p.job (assignment ps s) ∈ labels p.job := by
    rw [← options_eq parsed] at assigned
    exact List.mem_append_right _ (List.mem_map_of_mem assigned)
  have tail := (output_labels p.job).mpr label
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_tail tail)
  have row := (directory_correct parsed file).2.2.2.2.1 i _ slot
  refine ⟨i,_,readback parsed file,row.1,?_,rfl,rfl,?_,rfl⟩
  · exact Nat.le_of_not_gt (fun h => (by decide : (16:Nat) / 16 ≠ 0) ((global_boundary slot).mp h))
  rw [programTable file]
  exact (claims s mem).2

/-- For construction use the readback equality from programTable. For
an external audit the map already comes from the candidate. -/
theorem relocated (ok : resolve r external = .ok p) {l : Layout}
    (file : Implements p.job l out) (map : external.getD (programs p.job) = loads out)
    {s : Symbol} (mem : s ∈ p.supplied) {x : Site}
    (live : x ∈ sites p.job.source (oracle p.job.source.input)) (use : x.key = some (key s.name.bytes)) :
    let pos := (atId l x.owner).address + x.offset
    let base := match x.kind with
      | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    let v := if x.kind.isSize then 0 else value (loads out) s.kind
    memory out pos x.kind.form.width =
      (Relr.octets x.kind.form.width (x.kind.form.bits ((v : Int) + x.addend - base))).map some := by
  obtain ⟨ps,parsed,_⟩ := resolved ok
  have assigned : assignment ps s ∈ p.job.options.definitions := by
    rw [options_eq parsed]
    exact List.mem_append_right _ (List.mem_map_of_mem mem)
  have id : 0 ∈ p.job.absoluteIds := by
    rw [Job.absoluteIds,List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_map_of_mem assigned)
  have win := (winner ok mem).2
  rw [lookup_oracle,map] at win
  have addr : target l (assignment (loads out) s).defn = value (loads out) s.kind := by
    change (atId l 0).address + value (loads out) s.kind = _
    rw [file.1.2.1.1 0 id]
    exact Nat.zero_add _
  have length : (assignment (loads out) s).defn.size = 0 := rfl
  have stored := (loaded file (supported parsed) live).2
  cases h : x.kind <;>
    simpa [place,use,win,h,targetFor,LinkLayout.Kind.isSize,addr,length,Field.write,Field.width,
      Field.expression,Field.base,Relr.FileHistory.word,Relr.order] using stored

theorem linked (ok : link r = .ok out) :
    ∃ p, resolve r none = .ok p ∧ Executable p.job out := by
  obtain ⟨plan,parsed,more⟩ := bind_read ok
  split at more <;> try contradiction
  rename_i b built
  cases more
  exact ⟨plan,parsed,build_correct built⟩

theorem checked_image (ok : check r out) :
    ∃ p, resolve r none = .ok p ∧ Executable p.job out := by
  unfold check at ok
  split at ok <;> try contradiction
  exact ⟨_,by assumption,(validate_iff ..).mp ok⟩

theorem accepted {l stripped accept} (ok : auditWith accept r out stripped = .ok l) :
    ∃ p, resolve r (some (loads out)) = .ok p ∧ accept p.job l out = true := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨plan,parsed,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  obtain ⟨_,valid,done⟩ := bind_read last
  cases done
  exact ⟨plan,parsed,checked valid⟩

theorem audited {l stripped} (ok : audit r out stripped = .ok l) :
    ∃ p, resolve r (some (loads out)) = .ok p ∧ Implements p.job l out := by
  obtain ⟨plan,parsed,valid⟩ := accepted ok
  exact ⟨plan,parsed,(verifyAt_iff ..).mp valid⟩

end LinkReference.Boundaries
