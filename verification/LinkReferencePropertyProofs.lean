import LinkReferencePropertyAudit
import LinkReferenceWinners
import LinkReferenceMergeProofs
import LinkReferencePool

/-! The bit contributed by a selected input is determined before GC.
A missing property can suppress a feature even when an object contributes
no retained bytes. An unextracted archive member never participates. -/
namespace LinkProperty
open LinkResolve

private theorem and_bits (os : List Object) (k bit acc : Nat) :
    (os.foldl (fun a o => a &&& word k o) acc).testBit bit = true ↔
      acc.testBit bit = true ∧ ∀ o ∈ os, (word k o).testBit bit = true := by
  induction os generalizing acc with
  | nil => simp
  | cons o os ih => simp [ih,Nat.testBit_and,and_assoc]

private theorem or_bits (os : List Object) (k bit acc : Nat) :
    (os.foldl (fun a o => a ||| word k o) acc).testBit bit = true ↔
      acc.testBit bit = true ∨ ∃ o ∈ os, (word k o).testBit bit = true := by
  induction os generalizing acc with
  | nil => simp
  | cons o os ih => simp [ih,Nat.testBit_or,or_assoc]

theorem feature (os : List Object) (bit : Nat) :
    (value feature1 os).testBit bit = true ↔
      os ≠ [] ∧ ∀ o ∈ os, (word feature1 o).testBit bit = true := by
  cases os <;> simp [value,and_bits]

theorem needed (os : List Object) (bit : Nat) {k : Nat} (kind : k = needed2 ∨ k = isaNeeded) :
    (value k os).testBit bit = true ↔ ∃ o ∈ os, (word k o).testBit bit = true := by
  rcases kind with rfl | rfl <;>
    simp [value,feature1,needed2,isaNeeded,used2,isaUsed,or_bits]

theorem used (os : List Object) (bit : Nat) {k : Nat} (kind : k = used2 ∨ k = isaUsed) :
    (value k os).testBit bit = true ↔
      (∀ o ∈ os, (o.properties.lookup k).isSome) ∧
      ∃ o ∈ os, (word k o).testBit bit = true := by
  have different : k ≠ feature1 := by rcases kind with rfl | rfl <;> decide
  have both : (k == used2 || k == isaUsed) = true := by simp [kind]
  rw [← List.all_eq_true]
  cases present : os.all (fun o => (o.properties.lookup k).isSome) <;>
    simp [value,different,both,or_bits,present]

theorem listed (i : Input) (k bits : Nat) :
    (k,bits) ∈ merged i ↔ k ∈ kinds ∧ value k (files i) = bits ∧ bits ≠ 0 := by
  rw [merged,List.mem_filterMap]
  constructor
  · rintro ⟨code,mem,eq⟩
    dsimp only at eq
    split at eq
    · contradiction
    cases eq
    exact ⟨mem,rfl,fun zero => by simp_all⟩
  rintro ⟨mem,rfl,nz⟩
  exact ⟨_,mem,by simp [nz]⟩

end LinkProperty

namespace LinkReference.PropertyAudit
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects Relr.Mapping

theorem selected {r : Request} {j : Job} (ok : prepare r = .ok j) {o : Object}
    (mem : o ∈ LinkProperty.files j.source.input) :
    ∃ ms idx b f strings, r.members = .ok ms ∧ o.fileSlot = some idx ∧
      (r.regular ++ ms)[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
      f.sections[sectionNames b]? = some strings ∧ LinkProperty.read b f strings = .ok o.properties := by
  obtain ⟨ms,read,inputs⟩ := input_declarations ok
  obtain ⟨chosen,physical⟩ := List.mem_filter.mp mem
  rcases inputs.member ((select_exact _ _).mp rfl) chosen with cmd | ⟨idx,b,f,pos,file,_,rows⟩
  · simp [LinkOptions.extra] at cmd
    subst o
    simp [LinkOptions.command] at physical
  obtain ⟨strings,slot,valid⟩ := rows.properties
  exact ⟨ms,idx,b,f,strings,read,rows.fileSlot,pos,file,slot,valid⟩

/-- The section and program tables refer to the same note extent. -/
theorem written {j : Job} {b : ByteArray} (file : Executable j b) (nonempty : j.propertyBytes.isEmpty = false) :
    let pos := noteStart j
    let n := j.propertyBytes.length
    (Program.linear ⟨4,pos,origin+pos,n,n⟩ 4 8 : Program) ∈ loads b ∧
    (Program.linear ⟨0x6474e553,pos,origin+pos,n,n⟩ 4 8 : Program) ∈ loads b ∧
    (⟨LinkProperty.name,false,2,origin+pos,pos,n,8,none,.input true,0⟩ : AllocSection) ∈ (outputTables j).allocated ∧
    ∀ i x, j.propertyBytes[i]? = some x → bytes b (pos+i) = x := by
  intro pos n
  rw [programTable file]
  refine ⟨List.mem_append_right _ ?_,List.mem_append_right _ ?_,List.mem_append_right _ ?_,?_⟩
  · simp [propertyPrograms,nonempty,pos,n]
  · simp [propertyPrograms,nonempty,pos,n]
  · simp [propertySections,nonempty,pos,n]
  exact fun _ _ atByte => literal_read (Present.append (Present.append file.1.2).1).2 atByte

/-- In the physical merge writer, every property byte survives emission. -/
theorem merge_bytes {j : Job} {xs : List Sharing.Alias} {b : ByteArray}
    (file : (Merge.image j xs).dir.Present b) {i x : Nat}
    (atByte : (Sharing.physical j xs).propertyBytes[i]? = some x) :
    bytes b (noteStart (Sharing.physical j xs) + i) = x :=
  literal_read (Present.append (Present.append file.2).1).2 atByte

theorem observed {rows : LinkProperty.Rows} {b : ByteArray} {s : Segment}
    (ok : program rows b = .ok (some s)) :
    ∃ p, (loads b).filter property = [p] ∧ p.segment = s ∧ Valid b p ∧
      LinkProperty.decode b s.offset s.filesz = .ok rows := by
  unfold program at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
  split at ok
  case h_2 => cases ok
  rename_i p same
  obtain ⟨_,valid,ok⟩ := bind_read ok
  obtain ⟨actual,read,ok⟩ := bind_read ok
  obtain ⟨_,eq,ok⟩ := bind_read ok
  cases ok
  exact ⟨p,same,rfl,of_decide_eq_true (checked valid),by rwa [← beq_iff_eq.mp (checked eq)]⟩

end LinkReference.PropertyAudit
