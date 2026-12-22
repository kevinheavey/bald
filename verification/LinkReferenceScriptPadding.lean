import LinkReferenceScriptStartup
import LinkReferenceCanonical

/-! The ordinary field writer cannot change a hole in a declared LOAD.
This includes file padding inside an output, inter-output padding and
the memory-only tail, even when a script chooses the addresses. -/
namespace LinkReference
open LinkObjects LinkPlan LinkLayout Relr Relr.Elf Relr.Mapping

/-- Between the header and the directory a byte outside startup
instructions, explicit fills and input fields retains its initial zero. -/
theorem Runtime.Image.unwritten {x : Runtime.Image} {b : ByteArray} {p : Nat}
    (encoded : x.encode = some b)
    (plain : ∀ c ∈ x.dir.fill, c.stop ≤ p ∨ p < c.pos)
    (lo : x.dir.body ≤ p) (hi : p < x.dir.limit)
    (hole : ∀ f ∈ plan x.source x.placement (oracle x.source.input),
      f.file + f.width ≤ p ∨ p+1 ≤ f.file) : bytes b p = 0 := by
  by_cases safe : x.dir.Protected (plan x.source x.placement (oracle x.source.input)) <;>
    simp [Runtime.Image.encode,lookup_oracle,safe,guard,failure,Option.bind_eq_some_iff] at encoded
  obtain ⟨base,packed,wrote⟩ := encoded
  have clear := frame wrote p 1 hole
  have one (f : Store.File) : Store.read f p 1 = [f p] := by simp [Store.read]
  rw [one,one] at clear
  rw [(List.cons.inj clear).1]
  apply Canonical.pack_gap packed
  intro c cell
  rcases List.mem_append.mp cell with head | rest
  · exact .inl (Nat.le_trans (safe.1 _ head) lo)
  rcases List.mem_append.mp rest with fill | tail
  · exact plain c fill
  exact .inr (Nat.le_trans hi (safe.2.1 _ tail))

namespace ScriptPhdr
variable {s : Spec} {j : Job} {b : ByteArray} {machine flags a f : Nat}

def Gap (s : Spec) (j : Job) (a : Nat) :=
  (∀ p ∈ j.parts, p.zeroFill = false →
    let first := (atId (placement s j) p.block.id).address
    a < first ∨ first + p.size ≤ a) ∧ OutsideStartup s j a ∧
  ∀ o ∈ rows s j, ∀ x ∈ o.placed.group.fills, a < x.addr ∨ x.addr+x.size ≤ a

/-- A relocation or literal that touched this offset would map an
initialized input byte to the same virtual address as the gap. -/
theorem outside_fields (scope : Contained j) (ok : Mapping j (placement s j) b machine)
    (hole : Gap s j a) (off : offsetOf (segments b) a = some f) :
    ∀ x ∈ plan j.source (placement s j) (oracle j.source.input),
      x.file+x.width ≤ f ∨ f+1 ≤ x.file := by
  intro x mem
  obtain ⟨site,live,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,part,id,backed,bound⟩ := scope site live
  simp only [place,Field.width,← id]
  apply Classical.byContradiction
  intro bad
  let base := atId (placement s j) p.block.id
  have inside : f-base.file < p.size := by unfold base; omega
  have stored := input_stored ok part _ inside
  rw [ite_eq_right (Bool.eq_false_iff.mp backed)] at stored
  have hit : offsetOf (segments b) (base.address+(f-base.file)) = some (base.file+(f-base.file)) := stored.1
  rw [Nat.add_sub_of_le (show base.file ≤ f by unfold base; omega)] at hit
  have same := offsetOf_injective (mapped ok) off hit
  have gap : a < base.address ∨ base.address+p.size ≤ a := hole.1 p part backed
  omega

theorem encoded (ok : link s j machine flags = .ok b) :
    (image s j (table s (packed s j)) machine flags).encode = some b := by
  unfold link at ok
  obtain ⟨x,ready,ok⟩ := bind_read ok
  obtain ⟨_,rfl⟩ := prepared ready
  split at ok
  · rename_i out wrote
    obtain ⟨_,_,ok⟩ := bind_read ok
    cases ok
    exact wrote
  contradiction

theorem padding_byte (scope : Contained j) (ok : link s j machine flags = .ok b)
    (hole : Gap s j a) (off : offsetOf (segments b) a = some f)
    (lo : start s ≤ f) (hi : f < (tables s j).start) : bytes b f = 0 := by
  refine Runtime.Image.unwritten (encoded ok) ?_ lo hi
    (outside_fields scope (implements (link_checked ok)).1.1 hole off)
  intro c m
  rcases ScriptFill.member.mp m with code | fill
  · exact outside_instructions (link_checked ok) hole.2.1 off code.2
  obtain ⟨o,row,x,gap,⟨disk,lower,upper⟩,i,lt,rfl⟩ := ScriptFill.source fill
  have outputMem : output s o ∈ packed s j := List.mem_map_of_mem (f := output s) row
  have byte := loaded_output (link_checked ok) outputMem (k := x.addr-o.placed.addr+i) (by change _ < o.placed.stop-o.placed.addr; omega)
  have zero : (output s o).output.nobits = false := disk
  rw [ite_eq_right (Bool.eq_false_iff.mp zero)] at byte
  have stored : offsetOf (segments b) (x.addr+i) = some (o.file+(x.addr-o.placed.addr)+i) := by
    simpa only [output,span,← Nat.add_assoc,Nat.add_sub_of_le lower] using byte.1
  have outside := hole.2.2 o row x gap
  simp only [Cell.stop]
  by_cases same : f = o.file+(x.addr-o.placed.addr)+i
  · rw [same] at off
    have := offsetOf_injective (mapped (implements (link_checked ok)).1.1) off stored
    omega
  omega

/-- Cover every gap in a declared LOAD, including gaps between output
sections. A file-backed address must lie in the payload, so the ELF
headers themselves are never mistaken for padding. -/
theorem zero_load_gap (scope : Contained j) (ok : link s j machine flags = .ok b)
    {h : Program} (mem : h ∈ loads b) (live : resident a h.segment)
    (hole : Gap s j a) (payload : ∀ p, offsetOf (segments b) a = some p →
      start s ≤ p ∧ p < (tables s j).start) :
    loadedByte (segments b) (bytes b) a = some 0 := by
  have safe := mapped (implements (link_checked ok)).1.1
  have seg : h.segment ∈ segments b := List.mem_map_of_mem mem
  obtain ⟨load,lo,hi⟩ := of_decide_eq_true live
  rcases Nat.lt_or_ge a (h.segment.vaddr+h.segment.filesz) with disk | tail
  · have range : mapRange (segments b) b.size a 1 = some (translate h.segment a) :=
      (certified_iff safe).mpr ⟨_,seg,load,lo,disk,disk,rfl⟩
    obtain ⟨off,_⟩ := mapRange_sound range
    obtain ⟨lower,upper⟩ := payload _ off
    have clear := padding_byte scope ok hole off lower upper
    simpa only [Nat.add_zero,clear] using (loaded_range safe range (bytes b) 0 (by decide)).2
  exact (bss safe seg load tail hi _).2

open Packing (Run Region OutputSection)

/-- The last declared run bounds every preceding file extent, even if
later alignment is stricter or the last runs are entirely NOBITS. -/
theorem allocated_before (s : Spec) {n f : Nat} {rs : List Run} {r : Region}
    (mem : r ∈ allocateDeclared n f rs) :
    r.fileStop ≤ endOf s (allocateDeclared n f rs) := by
  induction rs generalizing n f r with
  | nil => contradiction
  | cons run rs ih =>
    rw [allocateDeclared] at mem ⊢
    let t := adjusted ⟨run,n,f⟩
    let tail := allocateDeclared (t.resume rs).1 (t.resume rs).2 rs
    change r ∈ t::tail at mem
    change r.fileStop ≤ endOf s (t::tail)
    by_cases empty : tail = []
    · rw [empty] at mem ⊢
      obtain rfl := List.mem_singleton.mp mem
      exact (up_spec _).1
    have same : endOf s (t::tail) = endOf s tail := by
      unfold endOf
      rw [List.getLast?_cons_of_ne_nil empty]
    rw [same]
    rcases List.mem_cons.mp mem with rfl | inside
    · obtain ⟨u,live⟩ := List.exists_mem_of_ne_nil tail empty
      have le : t.fileStop ≤ u.file := Nat.le_trans (t.advances rs).2 (allocated_after live)
      exact Nat.le_trans le (Nat.le_trans (Nat.le_add_right ..) (ih live))
    exact ih inside

theorem payload_bounds {o : OutputSection} (mem : o ∈ rows s j)
    {k : Nat} (inside : k < o.placed.stop-o.placed.addr) (disk : ¬o.placed.group.zero) :
    start s ≤ o.file+k ∧ o.file+k < (tables s j).start := by
  obtain ⟨r,allocated,row⟩ := List.mem_flatMap.mp mem
  obtain ⟨t,live,rfl⟩ := List.mem_map.mp row
  obtain ⟨low,_,high⟩ := Region.spans live
  change ¬t.group.zero at disk
  rw [ite_eq_right disk] at high
  have lo : start s ≤ r.file := allocated_after allocated
  have hi : r.fileStop ≤ (tables s j).start := allocated_before s allocated
  change k < t.stop-t.addr at inside
  simp only [OutputSection.file,OutputSection.offset,ite_eq_right disk]
  unfold Region.fileStop at hi
  omega

/-- Header alignment can leave file bytes outside every LOAD. They
precede every initialized output and therefore every possible field.
The live entry contribution bounds the symbol table from below. -/
theorem zero_prefix (scope : Supported j) (ok : link s j machine flags = .ok b)
    (lo : start s ≤ f)
    (before : ∀ o ∈ rows s j, o.placed.group.zero = false → f < o.file) :
    bytes b f = 0 := by
  have checked := link_checked ok
  have hi : f < (tables s j).start := by
    obtain ⟨p,part,_,_,init,entry⟩ := scope.2.2.1
    obtain ⟨z,_,_,row,_,_,_,within,_⟩ := packed_input checked part
    have active := List.mem_of_getElem? row
    have disk : z.output.placed.group.zero = false := within.kind.trans init
    have pos : 0 < z.output.placed.stop-z.output.placed.addr := by
      have left := within.lo
      have right := within.hi
      dsimp only [output,span] at left right
      omega
    exact Nat.lt_trans (before _ active disk) (payload_bounds active pos (Bool.eq_false_iff.mp disk)).2
  refine Runtime.Image.unwritten (encoded ok) ?_ lo hi ?_
  · intro c m
    rcases ScriptFill.member.mp m with code | fill
    · obtain ⟨_,o,part,disk,first,_,_⟩ := instruction_span code.2
      exact .inr (Nat.lt_of_lt_of_le (before _ part disk) first)
    · obtain ⟨o,row,x,_,inside,i,_,rfl⟩ := ScriptFill.source fill
      have := before o row inside.1
      right
      dsimp only
      omega
  intro field live
  obtain ⟨site,used,rfl⟩ := List.mem_map.mp live
  obtain ⟨p,part,id,init,fit⟩ := scope.2.2.2.2.2 site used
  obtain ⟨z,_,_,row,_,_,base,within,_⟩ := packed_input checked part
  have edge : f < z.output.file := before _ (List.mem_of_getElem? row) (within.kind.trans init)
  have width : 0 < site.kind.form.width := by cases site.kind.form <;> decide
  have file := within.file init
  rw [coordinate,ite_eq_right (show p.size ≠ 0 by omega)] at file
  right
  change f+1 ≤ (atId (placement s j) site.owner).file+site.offset
  rw [← id,base,file]
  exact Nat.le_trans edge (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

/-- In an emitted declared output, leading, interior and trailing bytes
outside initialized contributions are zero at their virtual addresses. -/
theorem zero_gap (scope : Contained j) (ok : link s j machine flags = .ok b)
    {o : OutputSection} (mem : o ∈ rows s j) {k : Nat} (inside : k < o.placed.stop-o.placed.addr)
    (hole : Gap s j (o.placed.addr+k)) :
    loadedByte (segments b) (bytes b) (o.placed.addr+k) = some 0 := by
  have member : output s o ∈ packed s j := List.mem_map_of_mem (f := output s) mem
  have result := loaded_output (link_checked ok) member (k := k) inside
  split at result
  · exact result.2
  · rename_i disk
    obtain ⟨lo,hi⟩ := payload_bounds mem inside disk
    exact result.2.trans (congrArg some (padding_byte scope ok hole result.1 lo hi))

end ScriptPhdr
end LinkReference
