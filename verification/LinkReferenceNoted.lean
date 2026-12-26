import LinkReferenceEquivalence
import LinkReferenceStages

/-! The object with the note for a build ID. The reference adds it behind the
inputs of the command, and checks that the request still ends with it. So it is a file
of the request that the reference selects, and none of the inputs. -/
namespace LinkReference.Equivalence
open Relr.Elf LinkObjects CoreLink Command

private theorem snapshot_bind {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {files : Files} {v : β}
    (ok : (x >>= f).run files = .ok v) : ∃ a, x.run files = .ok a ∧ (f a).run files = .ok v :=
  LinkEdit.bind_read ok

/-- What the checks say about a static request. -/
private theorem prepared_checks {files : Files} {j : Command.Job} {p : Planned} (run : (j.freestanding : Snapshot Planned).run files = .ok p)
    {r : Request} {mode} (image : p.image = .static (.image (.regular r mode))) :
    StaticLink.Target.noted j.finish (.image (.regular r mode)) = .ok () ∧ j.machine.all (· == 62) = true ∧
      (r.options.definitions.map (·.name.bytes)).Nodup := by
  have direct : ∀ {q : Planned}, (System.plan j >>= fun (x,stage,notes) => pure ⟨.system x,stage,notes⟩ : Snapshot Planned).run files = .ok q →
      q.image ≠ .static (.image (.regular r mode)) := fun h e => by
    obtain ⟨_,_,h⟩ := snapshot_bind h
    cases h
    cases e
  unfold Job.freestanding Job.prepare.system at run
  split at run
  · obtain ⟨own,_,run⟩ := snapshot_bind run
    split at run
    · exact (direct run image).elim
    obtain ⟨⟨t,stage,notes⟩,made,e⟩ := snapshot_bind run
    cases e
    cases image
    unfold StaticLink.prepare at made
    split at made
    · obtain ⟨⟨t,notes'⟩,joined,e⟩ := snapshot_bind made
      cases e
      unfold StaticLink.join at joined
      obtain ⟨_,_,joined⟩ := snapshot_bind joined
      obtain ⟨_,_,joined⟩ := snapshot_bind joined
      obtain ⟨_,_,e⟩ := snapshot_bind joined
      cases e
    · obtain ⟨p,_,made⟩ := snapshot_bind made
      obtain ⟨t,_,made⟩ := snapshot_bind made
      obtain ⟨u,checked,e⟩ := snapshot_bind made
      cases e
      unfold Disk.lift at checked
      split at checked
      · rename_i same
        cases first : StaticLink.Target.noted j.finish (.image (.regular r mode)) with
        | error e => rw [first] at same; cases same
        | ok u =>
          refine ⟨rfl,?_⟩
          rw [first] at same
          change (Relr.Elf.need (j.machine.all (· == 62)) _ >>= fun _ => Relr.Elf.need (decide _) _) = _ at same
          obtain ⟨_,machine,once⟩ := LinkEdit.bind_read same
          unfold Relr.Elf.need at machine once
          split at machine <;> cases machine
          split at once <;> cases once
          rename_i one two
          exact ⟨one,of_decide_eq_true two⟩
      · cases checked
  all_goals exact (direct run image).elim

/-- The last file of the request is the note, and no archive is left to search. -/
theorem noted {files : Files} {j : Command.Job} {p : Planned} (run : (j.freestanding : Snapshot Planned).run files = .ok p)
    {r : Request} {mode} (image : p.image = .static (.image (.regular r mode))) (plain : r.options.script = none)
    {id : LinkFinish.BuildId} (asked : j.finish.buildId = some id) :
    r.archives = [] ∧ ∃ front b, r.regular = front ++ [b] ∧ LinkFinish.noteReads b id.size = true := by
  have ok := (prepared_checks run image).1
  simp only [StaticLink.Target.noted,asked,plain] at ok
  unfold Relr.Elf.need at ok
  split at ok
  · rename_i h
    simp only [Option.isSome_none,Bool.false_or,Bool.and_eq_true,List.isEmpty_iff] at h
    refine ⟨h.1,?_⟩
    cases last : r.regular.getLast? with
    | none => rw [last] at h; cases h.2
    | some b =>
      obtain ⟨front,e⟩ := List.getLast?_eq_some_iff.mp last
      exact ⟨front,b,e,by simpa [last] using h.2⟩
  · cases ok

/-- The last --defsym of a name counts, so each name has one value. -/
theorem defined_once {files : Files} {j : Command.Job} {p : Planned} (run : (j.freestanding : Snapshot Planned).run files = .ok p)
    {r : Request} {mode} (image : p.image = .static (.image (.regular r mode))) : (r.options.definitions.map (·.name.bytes)).Nodup :=
  (prepared_checks run image).2.2

/-- The claims are about x86-64. -/
theorem native {files : Files} {j : Command.Job} {p : Planned} (run : (j.freestanding : Snapshot Planned).run files = .ok p)
    {r : Request} {mode} (image : p.image = .static (.image (.regular r mode))) : j.wanted = .x86 := by
  have only := (prepared_checks run image).2.1
  unfold Job.wanted
  cases m : j.machine with
  | none => rfl
  | some n =>
    rw [m] at only
    obtain rfl : n = 62 := by simpa using only
    decide +kernel

instance (d : Demand) : Sequence.Plain d.reading := by
  unfold Demand.reading
  split <;> infer_instance

/-- What `SameFiles.identity` needs. The note is the last file of the request, and the reference selects it. -/
theorem Asks.note {files : Files} {args : List String} {d : Demand} (asks : Asks files args d) :
    ∃ s, (interpret args : Snapshot State).run files = .ok s ∧ ∀ id, s.job.finish.buildId = some id →
      ∃ front b, LinkFinish.noteReads b id.size = true ∧ (∀ held, Contents d held → held = front ++ [b]) ∧
        ∀ ms opt i parts absolute, decodeWith d.request.regular ms opt d.reading = .ok (i,parts,absolute) →
          some front.length ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot := by
  obtain @⟨_,s,_,_,p,r,mode,_,_,parsed,_,_,_,_,run,image,plain,_⟩ := asks
  refine ⟨s,parsed,fun id asked => ?_⟩
  obtain ⟨none_,front,b,last,reads⟩ := noted run image plain asked
  refine ⟨front,b,reads,fun held h => ?_,fun ms opt i parts absolute decoded => ?_⟩
  · obtain ⟨ms,group,e⟩ := h
    dsimp only at group e
    rw [none_] at group
    cases group
    rw [e,last,List.append_nil]
  · have rows : ∃ regular, i.regular = opt.command :: regular ∧ ∃ o ∈ regular, o.fileSlot = some front.length := by
      have at_ : r.regular[front.length]? = some b := by rw [last]; simp
      obtain ⟨regular,e,rows,_⟩ := Sequence.sources_rows decoded
      have lt : front.length < regular.length := by
        rw [← rows.1]; exact (List.getElem?_eq_some_iff.mp at_).1
      have slot := (rows.2 _ b _ at_ (List.getElem?_eq_getElem lt)).slot
      exact ⟨regular,e,_,List.getElem_mem lt,by simpa using slot⟩
    obtain ⟨regular,e,o,mo,slot⟩ := rows
    refine List.mem_map.mpr ⟨o,?_,slot⟩
    exact ((LinkResolve.select_exact i _).mp rfl).run.keeps.1 o (by rw [e]; simp [mo])

#print axioms noted
#print axioms Asks.note

theorem Asks.once {files : Files} {args : List String} {d : Demand} (asks : Asks files args d) :
    (d.request.options.definitions.map (·.name.bytes)).Nodup := by
  obtain ⟨_,_,_,_,_,_,_,run,image,_⟩ := asks
  exact defined_once run image

#print axioms Asks.once
end LinkReference.Equivalence
