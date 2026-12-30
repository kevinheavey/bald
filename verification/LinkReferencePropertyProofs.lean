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

/-- The descriptor reader can walk the supported keys just once. -/
theorem ordered : kinds.Pairwise (· < ·) := by decide

private theorem maximum (os : List Object) (acc n : Nat) :
    os.foldl (fun a x => max a (word stackSize x)) acc ≤ n ↔
      acc ≤ n ∧ ∀ o ∈ os, word stackSize o ≤ n := by
  induction os generalizing acc with
  | nil => simp
  | cons o os ih => simp [ih,Nat.max_le,and_assoc]

theorem stack_limit (os : List Object) (n : Nat) :
    value stackSize os ≤ n ↔ ∀ o ∈ os, word stackSize o ≤ n := by
  simp [value,maximum]

/-- Shadow stacks on x86-64, and branch targets and signed returns on
AArch64, are declared only when every selected file supports them. -/
theorem feature (os : List Object) (bit : Nat) {k : Nat} (kind : k ∈ featureKinds) :
    (value k os).testBit bit = true ↔
      os ≠ [] ∧ ∀ o ∈ os, (word k o).testBit bit = true := by
  have size : k ≠ stackSize := (by decide : ∀ n ∈ featureKinds, n ≠ stackSize) k kind
  cases os <;> simp [value,size,kind,and_bits]

/-- Machines never share a processor-specific row, even where their
types have the same number in the file. -/
theorem machines_apart : ∀ k ∈ x86Kinds, k ∈ armKinds → k < 0xc0000000 := by decide

/-- No two types that a file can hold have the same number there. -/
theorem numbers_distinct (machine : Nat) :
    ((kindsFor machine).map (· % 2^32)).Pairwise (· < ·) := by
  unfold kindsFor
  split <;> decide

theorem needed (os : List Object) (bit : Nat) {k : Nat} (kind : k ∈ neededKinds) :
    (value k os).testBit bit = true ↔ ∃ o ∈ os, (word k o).testBit bit = true := by
  have independent : ∀ n ∈ neededKinds, n ≠ stackSize ∧ n ∉ featureKinds ∧ n ∉ usedKinds := by decide
  obtain ⟨size,feature,used⟩ := independent k kind
  simp [value,size,feature,used,or_bits]

theorem used (os : List Object) (bit : Nat) {k : Nat} (kind : k ∈ usedKinds) :
    (value k os).testBit bit = true ↔
      (∀ o ∈ os, (o.properties.lookup k).isSome) ∧
      ∃ o ∈ os, (word k o).testBit bit = true := by
  have independent : ∀ n ∈ usedKinds, n ≠ stackSize ∧ n ∉ featureKinds := by decide
  obtain ⟨size,feature⟩ := independent k kind
  rw [← List.all_eq_true]
  cases present : os.all (fun o => (o.properties.lookup k).isSome) <;>
    simp [value,size,feature,kind,or_bits,present]

/-- Notes within one file unite their words. An empty or absent note
therefore never removes a feature that another note of the file sets. -/
theorem united (xs : List Rows) (bit : Nat) {k : Nat} (word : k ≠ stackSize) :
    ((entry k xs).getD 0).testBit bit = true ↔
      ∃ rows ∈ xs, ((rows.lookup k).getD 0).testBit bit = true := by
  have go (acc : Option Nat) :
      ((xs.foldl (entry.step k) acc).getD 0).testBit bit = true ↔
        (acc.getD 0).testBit bit = true ∨
          ∃ rows ∈ xs, ((rows.lookup k).getD 0).testBit bit = true := by
    induction xs generalizing acc with
    | nil => simp
    | cons rows xs ih =>
      rw [List.foldl_cons,ih]
      cases h : rows.lookup k <;> simp [entry.step,h,word,Nat.testBit_or,or_assoc]
  simpa [entry] using go none

/-- The last stack request in a file replaces the earlier ones. -/
theorem last_stack (xs : List Rows) (rows : Rows) :
    entry stackSize (xs ++ [rows]) = (rows.lookup stackSize).or (entry stackSize xs) := by
  cases h : rows.lookup stackSize <;> simp [entry,entry.step,h]

/-- Several notes give one row per property, in descriptor order. -/
theorem joined {xs : List Rows} (many : xs.length ≠ 1) (k v : Nat) :
    (k,v) ∈ join xs ↔ k ∈ kinds ∧ entry k xs = some v := by
  have eq : join xs = kinds.filterMap fun k => (entry k xs).map (k,·) := by
    unfold join
    split
    · simp at many
    · rfl
  rw [eq,List.mem_filterMap]
  constructor
  · rintro ⟨c,mem,h⟩
    obtain ⟨w,hit,same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact ⟨mem,hit⟩
  · rintro ⟨mem,hit⟩
    exact ⟨k,mem,by simp [hit]⟩

theorem listed (i : Input) (k bits : Nat) :
    (k,bits) ∈ merged i ↔ k ∈ kinds ∧ value k (files i) = bits ∧ retain k (files i) bits := by
  rw [merged,List.mem_filterMap]
  constructor
  · rintro ⟨code,mem,eq⟩
    dsimp only at eq
    split at eq
    · cases eq
      exact ⟨mem,rfl,by assumption⟩
    contradiction
  rintro ⟨mem,rfl,keep⟩
  exact ⟨_,mem,by simp [keep]⟩

private theorem fold_missing (k : Nat) (f : Nat → Nat → Nat) (zero : f 0 0 = 0)
    {os : List Object} (missing : ∀ o ∈ os, o.properties.lookup k = none) :
    os.foldl (fun acc x => f acc (word k x)) 0 = 0 := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨absent,tail⟩ := List.forall_mem_cons.mp missing
    have head : word k o = 0 := by simp [word,absent]
    rw [List.foldl_cons,head,zero,ih tail]

/-- Presence-based descriptors can preserve a zero. A nonzero result
still guarantees an emitted row for every supported kind. -/
theorem keep_nonzero (k : Nat) (os : List Object) (nz : value k os ≠ 0) :
    retain k os (value k os) = true := by
  unfold retain
  split
  · rename_i special
    apply Classical.byContradiction
    intro absent
    have missing : ∀ o ∈ os, o.properties.lookup k = none := by
      intro o h
      cases hit : o.properties.lookup k with
      | none => rfl
      | some bits => exact False.elim (absent (List.any_eq_true.mpr ⟨o,h,by simp [hit]⟩))
    apply nz
    simp only [Bool.or_eq_true,beq_iff_eq] at special
    rcases special with rfl | rfl
    · exact fold_missing stackSize max rfl missing
    · exact fold_missing noCopy (· ||| ·) rfl missing
  · simp [nz]

theorem requested (i : Input) {k : Nat} (tag : k = stackSize ∨ k = noCopy) :
    (∃ bits, (k,bits) ∈ merged i) ↔ ∃ o ∈ files i, (o.properties.lookup k).isSome := by
  have mem : k ∈ kinds := by rcases tag with rfl | rfl <;> decide
  have special : (k == stackSize || k == noCopy) = true := by simp [tag]
  simp [listed,mem,retain,special]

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

theorem observed {rows : LinkProperty.Rows} {b : ByteArray} {s : Segment} {machine : Nat} {shared : Bool}
    (ok : program rows b machine shared = .ok (some s)) :
    ∃ p, (loads b).filter property = [p] ∧ p.segment = s ∧ Valid b p shared ∧
      LinkProperty.decode b s.offset s.filesz machine = .ok rows := by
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
