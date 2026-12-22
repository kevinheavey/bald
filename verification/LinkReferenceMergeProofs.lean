import LinkReferenceMerge
import LinkReferenceSharingProofs

/-! The directory and loaders use the physical contributions. The
field claims refer to the original input, including omitted copies. -/
namespace LinkReference.Merge
open LinkObjects LinkPlan LinkResolve Relr.Elf Sharing
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {j : Job} {r : Request} {b : ByteArray} {xs : List Alias}

/-- With no aliases the writer uses the core layout and directory,
including all section indices and symbol rows. This also covers scripts. -/
theorem separate_layout (j : Job) : placement j [] = layout j ∧ (image j []).dir = directory j := by
  let k : Job := {j with source := {j.source with blocks := j.parts.map Part.block, gc := false}}
  have plain : physical j [] = k := by
    have all : j.parts.filter (fun _ => true) = j.parts := List.filter_eq_self.mpr fun _ _ => rfl
    simp [k,Sharing.physical,all]
  have plan : Packing.proposed k = Packing.proposed j := by
    cases h : j.options.script <;> simp only [k,Packing.proposed,h]
    rfl
  have groups : (Packing.design (physical j [])).groups = (Packing.design j).groups := by
    rw [plain]
    unfold Packing.design
    rw [plan]
    cases Packing.proposed j <;> rfl
  have bytes : (physical j []).propertyBytes = j.propertyBytes := by rw [plain]; rfl
  have attrs : (physical j []).options = j.options := by rw [plain]
  have start : noteStart (physical j []) = noteStart j := by
    simp only [noteStart,phCount,noteCount,batches,groups,Job.extraHeaders,Job.propertyCount,bytes,attrs]
  have body : beginAt (physical j []) = beginAt j := by simp only [beginAt,headerEnd,start,bytes]
  have base : headerBase (physical j []) = headerBase j := by
    unfold headerBase
    rw [bytes,body,plain]
  have slotsEq : slots (physical j []) = slots j := by
    simp only [slots,outputs,regions,base,body,batches,groups]
  have same : placement j [] = layout j := by
    simp only [placement,List.map_nil,List.append_nil,layout,slotsEq]
    rw [plain]
    rfl
  have syms : rows j [] = labels j := by
    simp only [rows,labels,sectionLabels,slotsEq,List.filter_nil,List.flatMap_nil,List.append_nil]
  have table : tables j [] = outputTables j := by
    simp only [tables,syms,outputTables,globalRows,localRows,allocatedRows,outputs,regions,
      base,body,batches,fileEnd,groups,start,bytes,attrs]
  refine ⟨same,?_⟩
  simp only [image,table,same,directory,programs,sectionNotes,outputs,regions,fileEnd,base,body,batches,groups,start,bytes,attrs,slotsEq,beq_self_eq_true,Bool.true_and]
  rfl

/-- The external zero-entry exception does not change the producer.
Every alias has a host with the same merge flags and entry width. -/
theorem matching_host (ready : Ready j xs) {a : Alias} (m : a ∈ xs) :
    ∃ s ∈ slots (physical j xs), s.part.block.id = a.host.block.id ∧
      a.part.flags = s.part.flags ∧ a.part.stride = s.part.stride := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hosts⟩ := ready
  obtain ⟨s,slot,id,ok,_⟩ := hosts a m
  simp only [compatible,related,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨s,slot,id,ok.2,ok.1.2⟩

theorem programs_read (file : (image j xs).dir.Present b) :
    loads b = programs (physical j xs) :=
  read_programs (osabi := (tables j xs).osabi) (machine := 62) (flags := 0) (entryPoint := target (placement j xs) j.start) (off := (tables j xs).shoff)
    (count := (tables j xs).count) fun c m => file.2 c (List.mem_append_left _ (List.mem_append_left _ m))

theorem verified (ready : Ready j xs) (file : (image j xs).dir.Present b)
    (valid : ValidAt (image j xs).source (image j xs).placement b) :
    Verified j xs (placement j xs) b := by
  obtain ⟨faithful,housed,placed,static,ordered,space,positive,limit,small,addresses,_⟩ := ready
  have ph := programs_read file
  refine ⟨faithful,by rw [ph];exact housed,?_,valid⟩
  let c := physical j xs
  let l := placement j xs
  let t := tables j xs
  have head {x : Cell}
      (m : x ∈ elfHeader t.osabi (target l j.start) (programs c).length t.shoff (t.count)) :=
    file.2 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
  have ident : number b 0 8 = elfIdent t.osabi :=
    head (x := ⟨0,8,elfIdent t.osabi⟩) (by simp [elfHeader])
  have off : number b 32 8 = 64 := head (x := ⟨32,8,64⟩) (by simp [elfHeader])
  have count : number b 56 2 = (programs c).length :=
    head (x := ⟨56,2,(programs c).length⟩) (by simp [elfHeader])
  have headerSize : number b 52 2 = 64 := head (x := ⟨52,2,64⟩) (by simp [elfHeader])
  have stride : number b 54 2 = 56 := head (x := ⟨54,2,56⟩) (by simp [elfHeader])
  have size : Packing.ScriptLayout.tableSize b = 64 + 56*(programs c).length := by
    rw [Packing.ScriptLayout.tableSize,headerSize,stride,count]
  unfold Mapping Header
  rw [ph,ident,off,count,file.1,size]
  refine ⟨⟨elfIdent_magic _,head (x := ⟨16,2,2⟩) (by simp [elfHeader]),
    head (x := ⟨18,2,62⟩) (by simp [elfHeader]),
    head (x := ⟨20,4,1⟩) (by simp [elfHeader]),
    head (x := ⟨24,8,target l j.start⟩) (by simp [elfHeader]),
    headerSize,stride,Nat.le_refl _,space,positive,limit,small,addresses⟩,
    placed,static,ordered.imp (fun h => Or.inl h),?_⟩
  exact fun p m => housed p (List.mem_filter.mp m).1

theorem write_correct (ok : write j = .ok b) : validateJob j b = true := by
  obtain ⟨_,ready,more⟩ := bind_read ok
  split at more
  · rename_i out encoded
    cases more
    simp only [validateJob,checked ready,Runtime.Image.roundTrip encoded,Bool.and_self]
  · contradiction

theorem checked_image (ok : validateJob j b = true) :
    let xs := aliases j
    Ready j xs ∧ (image j xs).dir.Present b ∧ loads b = loadMap j ∧
      Verified j xs (placement j xs) b := by
  simp only [validateJob,Runtime.Image.check,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff] at ok
  exact ⟨ok.1,ok.2.1,programs_read ok.2.1,verified ok.1 ok.2.1 ok.2.2⟩

/-- Fall-through alignment bytes are part of the checked image. The
same result holds for a fresh link by `write_correct`. -/
theorem startup_byte (ok : validateJob j b = true) (automatic : j.options.script = none)
    {a t : Slot} (adjacent : (a,t) ∈ (slots (physical j (aliases j))).zip (slots (physical j (aliases j))).tail)
    (group : a.index = t.index) (code : startup a.part.name a.part.flags)
    (name : a.part.name = t.part.name) {p : Nat} (lo : a.fileStop ≤ p) (hi : p < t.file) :
    number b p 1 = 0x90 := by
  have present := (checked_image ok).2.1
  apply present.read_fill ⟨p,1,0x90⟩
  change (⟨p,1,0x90⟩ : Cell) ∈ (if j.options.script.isNone then
    Startup.padding (slots (physical j (aliases j))) else [])
  rw [automatic,Option.isNone_none,ite_eq_left rfl]
  exact Startup.padding_iff.mpr ⟨a,t,adjacent,group,code,name,lo,hi,rfl,rfl⟩

theorem boundary {p : Boundaries.Plan} (resolved : Boundaries.resolveWith r loadMap = .ok p)
    (file : (image p.job (aliases p.job)).dir.Present b)
    {s : Boundaries.Symbol} (mem : s ∈ p.supplied) :
    Boundaries.Unresolved r p.job s ∧ lookup p.job.source.input (key s.name.bytes) =
      some (Boundaries.assignment (loads b) s).defn := by
  rw [programs_read file]
  exact Boundaries.winnerWith resolved mem

end LinkReference.Merge
