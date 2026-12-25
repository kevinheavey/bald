import FrameInputs
import LinkReferenceLocal
import LinkReferenceTargets

/-! `UnwindClaim.covers`: each FDE that the reference takes from the inputs describes a part of the program. It is
in one live, executable section, which contains its whole range. -/
open LinkObjects LinkPlan LinkResolve LinkReference Relr.Elf Relr.Elf.Objects
open LinkReference.Frames (Record)
namespace FrameCovers
set_option maxRecDepth 4096

/-- A part keeps the number, size, flags and kind of its input section. -/
def From (inputs : List ByteArray) (p : LinkObjects.Part) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (s : Section), inputs[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧ s ∈ f.sections.toList ∧
    p.block.id = s.index + LinkIndex.stride * idx ∧ p.size = s.size ∧ p.flags = s.flags ∧ p.zeroFill = (s.kind == 8)

theorem part_from {idx : Nat} {b : ByteArray} {mode : ReadMode} {f : FileInfo} {md : Metadata} {s : Section} {p : LinkObjects.Part} {sizes : List SizeSite}
    (ok : readPart idx b mode f md s = .ok (some (p,sizes))) :
    p.block.id = s.index + LinkIndex.stride * idx ∧ p.size = s.size ∧ p.flags = s.flags ∧ p.zeroFill = (s.kind == 8) := by
  unfold readPart partFrom at ok
  split at ok
  · simp [pure,Except.pure] at ok
  obtain ⟨_,_,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨sites,extra⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,_⟩ := h
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem unit_from {mode : ReadMode} (static : Targets.Static mode) {idx : Nat} {b : ByteArray} {u : UnitFile} (ok : unitFile idx b mode = .ok u) :
    ∀ p ∈ u.parts, ∃ f s, readInfoAs 8 1 b = .ok f ∧ s ∈ f.sections.toList ∧
      p.block.id = s.index + LinkIndex.stride * idx ∧ p.size = s.size ∧ p.flags = s.flags ∧ p.zeroFill = (s.kind == 8) := by
  obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
  obtain ⟨_,_,h⟩ := bind_read rest
  change Except.ok (ε := String) unit = _ at h
  cases h
  obtain ⟨f,parsed,rest⟩ := bind_read read
  obtain ⟨md,_,rest⟩ := bind_read rest
  obtain ⟨rows,mapped,h⟩ := bind_read rest
  have static : (mode == .picRuntime) = false := by rcases static with rfl | rfl <;> rfl
  simp only [static,Bool.false_eq_true,ite_false,
    pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  intro p mem
  obtain ⟨⟨p,extra⟩,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨s,hs,row⟩ := (read_map mapped _).mp (by simpa using m : some (p,extra) ∈ rows)
  exact ⟨f,s,parsed,hs,part_from row⟩

/-- Every part of the program is a common symbol or comes from an input section. -/
theorem parts_from {mode : ReadMode} (static : Targets.Static mode) {reg arc : List ByteArray} {gc : Bool} {opt : LinkOptions} {j : Job}
    (ok : parseWith reg arc gc opt mode = .ok j) : ∀ p ∈ j.parts, Allocated j p ∨ From (reg ++ arc) p := by
  obtain ⟨⟨i,parts,absolute⟩,read,rest⟩ := bind_read ok
  obtain ⟨units,loaded,more⟩ := bind_read read
  obtain ⟨live,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  have eq := assembled.2.1
  rw [assembled.1] at eq
  subst parts
  dsimp only [selectParts,LinkResolve.winners,keptBy] at rest
  split at rest <;> try contradiction
  obtain ⟨_,_,next⟩ := bind_read rest
  obtain ⟨_,_,extra⟩ := bind_read next
  obtain ⟨_,_,h⟩ := bind_read extra
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  intro p m
  rcases List.mem_append.mp (List.mem_filter.mp (List.mem_filter.mp m).1).1 with orig | common
  case inr =>
    obtain ⟨c,yes,rfl⟩ := List.mem_map.mp common
    exact .inl ⟨c,yes,rfl⟩
  right
  obtain ⟨q,origin,rfl⟩ := List.mem_map.mp orig
  obtain ⟨u,um,present⟩ := List.mem_flatMap.mp origin
  obtain ⟨⟨idx,b⟩,orig,parsed⟩ := (read_map mapped _).mp um
  obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
  have take : live idx = true := by
    cases h : live idx with
    | false => rw [empty h] at present; contradiction
    | true => rfl
  obtain ⟨f,s,file,hs,facts⟩ := unit_from static (full take) q present
  exact ⟨idx,b,f,s,List.mk_mem_indexed_iff_getElem?.mp orig,file,hs,facts⟩

/-- The section that a record of an input names, and the room that it has there. -/
theorem read_target {files : List ByteArray} {p : LinkObjects.Part} {rs : List Record} (ok : Frames.read files p = .ok rs) :
    ∀ r ∈ rs, ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) (text : Section), files[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
      f.sections[n]? = some text ∧ r.code = n + LinkIndex.stride * idx ∧ text.kind = 1 ∧ text.flags &&& 7 = 6 ∧
      0 < r.len ∧ r.addend + r.len ≤ text.size := by
  unfold Frames.read at ok
  obtain ⟨_,_,ok⟩ := FrameCells.ok_bind ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i b file
  obtain ⟨f,parsed,ok⟩ := FrameCells.ok_bind ok
  split at ok
  case h_2 => cases ok
  rename_i s _
  obtain ⟨_,valid,ok⟩ := FrameCells.ok_bind ok
  have valid := FrameInputs.need_ok valid
  simp only [Cfi.valid,Bool.and_eq_true] at valid
  intro r hr
  obtain ⟨pos,mem,made⟩ := FrameInputs.from_mapM ok r hr
  obtain ⟨n,sym,text,len,_,_,_,_,_,isLen,position,_,_,row,_,_,_,atText,kind,flags,some_,_,_,fit⟩ :=
    Frame.entry (Frame.chain.mp valid.2) mem
  rw [row] at made
  simp only [pure,Except.pure,Except.ok.injEq,position,Nat.add_sub_cancel] at made
  subst made
  have here : number b (s.start+n+12) 4 = len := isLen
  exact ⟨_,b,f,sym.sect,text,file,parsed,atText,rfl,kind,flags,by simp only [here]; exact some_,by simp only [here]; exact fit⟩

theorem slot {b : ByteArray} {f : FileInfo} {n : Nat} {s : Section} (read : readInfoAs 8 1 b = .ok f) (row : f.sections[n]? = some s) :
    s.index = n ∧ n < 0x100000000 := by
  have raw := tables read
  have limit := Nat.lt_trans (Array.getElem?_eq_some_iff.mp row).choose raw.2.1
  exact ⟨(raw.2.2.1 _ _ row).2.1.symm ▸ rfl,by omega⟩

/-- The input section with a part's number is the section that the part comes from. -/
theorem same_section {files : List ByteArray} {j : Job} {p : LinkObjects.Part} (from_ : Allocated j p ∨ From files p)
    {idx n : Nat} {b : ByteArray} {f : FileInfo} {text : Section} (file : files[idx]? = some b) (read : readInfoAs 8 1 b = .ok f)
    (row : f.sections[n]? = some text) (id : p.block.id = n + LinkIndex.stride * idx) (kind : text.kind = 1) (flags : text.flags &&& 7 = 6) :
    partPermissions p = 5 ∧ p.zeroFill = false ∧ p.size = text.size := by
  obtain ⟨_,small⟩ := slot read row
  rcases from_ with ⟨c,_,rfl⟩ | ⟨i,b',f',s,file',read',mem,id',size,flags',zero⟩
  · exfalso
    simp only [commonPart,Common.defn,LinkIndex.inputCommon] at id
    unfold LinkIndex.stride at id
    omega
  · obtain ⟨m,row'⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at row'
    obtain ⟨index,small'⟩ := slot read' row'
    rw [id',index] at id
    obtain ⟨files_,rfl⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega) (by unfold LinkIndex.stride; omega)).mp id
    subst files_
    rw [file] at file'
    cases file'
    rw [read] at read'
    cases read'
    rw [row] at row'
    cases row'
    refine ⟨?_,by rw [zero,kind]; rfl,size⟩
    have exec : text.flags &&& 4 = 4 := by
      have : (text.flags &&& 7) &&& 4 = 4 := by rw [flags]; rfl
      rwa [Nat.and_assoc] at this
    have still : text.flags &&& 1 = 0 := by
      have : (text.flags &&& 7) &&& 1 = 0 := by rw [flags]; rfl
      rwa [Nat.and_assoc] at this
    simp [partPermissions,flags',exec,still]

/-- An unwind record in the job's files that names a part of the job covers code in it. -/
theorem covered {mode : ReadMode} (static : Targets.Static mode) {reg arc : List ByteArray} {gc : Bool} {opt : LinkOptions} {j : Job}
    (parsed : parseWith reg arc gc opt mode = .ok j) {p q : LinkObjects.Part} (own : p ∈ j.parts) {rs : List Record}
    (read : Frames.read (reg ++ arc) q = .ok rs) {a : Record} (mem : a ∈ rs) (id : p.block.id = a.code) :
    partPermissions p = 5 ∧ p.zeroFill = false ∧ 0 < a.len ∧ a.addend + a.len ≤ p.size := by
  obtain ⟨idx,b,f,n,text,file,info,row,code,kind,flags,some_,fit⟩ := read_target read a mem
  obtain ⟨perm,file_,size⟩ := same_section (parts_from static parsed p own) file info row (id.trans code) kind flags
  exact ⟨perm,file_,some_,by rw [size]; exact fit⟩

/-- **Each unwind record covers a function of the program.** -/
theorem covers {r : Request} {x : Frames.Audit.Input} (ok : Frames.Audit.prepare r = .ok x) : Frames.Audit.InCode x := by
  unfold Frames.Audit.prepare at ok
  obtain ⟨⟨j,files⟩,input,ok⟩ := FrameCells.ok_bind ok
  unfold Runtime.input at input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨ms,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨j',parsed,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  obtain ⟨_,_,input⟩ := FrameCells.ok_bind input
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at input
  obtain ⟨rfl,rfl⟩ := input
  dsimp only at ok
  split at ok
  all_goals
    obtain ⟨reserved,_,ok⟩ := FrameCells.ok_bind ok
    obtain ⟨all,read,ok⟩ := FrameCells.ok_bind ok
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst ok
    intro a ha
    obtain ⟨raw,live⟩ := List.mem_filter.mp ha
    obtain ⟨p,hp,id⟩ := List.any_eq_true.mp live
    have id := beq_iff_eq.mp id
    obtain ⟨rs,hrs,har⟩ := List.mem_flatten.mp raw
    obtain ⟨q,_,done⟩ := FrameInputs.from_mapM read rs hrs
    have own : p ∈ j'.parts := by
      simp only [List.partition_eq_filter_filter] at hp
      exact List.mem_of_mem_filter (List.mem_of_mem_filter hp)
    exact ⟨p,hp,id,covered (.inr rfl) parsed own done har id⟩

#print axioms covered
#print axioms covers
end FrameCovers
