import LinkReferenceConstants
import LinkReferenceWinners
import LinkReferenceOutput

/-! The section reserved for an absolute symbol has address zero in
every accepted layout. Its value and size are independent of placement.
Only the place operand of a PC-relative field still follows the caller. -/
namespace LinkReference
open LinkResolve LinkObjects LinkLayout LinkPlan Relr.Elf.Objects
set_option maxRecDepth 4096

theorem absolute_target {r : Request} {j : Job} {l : Layout} {b : ByteArray}
    (ok : prepare r = .ok j) (file : Implements j l b)
    {a : Absolute} (m : a ∈ j.absolute) :
    (∃ ms, r.members = .ok ms ∧ ConstantRow (r.regular ++ ms) a) ∧
    lookup j.source.input a.defn.key = some a.defn ∧
    target l a.defn = a.symbol.value ∧ a.defn.size = a.symbol.size := by
  obtain ⟨ms,read,source⟩ := prepared_inputs ok
  obtain ⟨row,chosen⟩ := (parse_constants source a).mp m
  refine ⟨⟨ms,read,row⟩,chosen,?_⟩
  have id : a.defn.sectionId ∈ j.absoluteIds := by
    rw [Job.absoluteIds,List.mem_eraseDups]
    exact List.mem_append_right _ (List.mem_map_of_mem m)
  obtain ⟨_,_,_,_,_,_,_,_,_,defn⟩ := row
  rw [target,file.1.2.1.1 _ id,defn]
  exact ⟨Nat.zero_add _,rfl⟩

theorem absolute_bytes {r : Request} {j : Job} {l : Layout} {b : ByteArray}
    (ok : prepare r = .ok j) (file : Implements j l b)
    {a : Absolute} (m : a ∈ j.absolute) {x : Site}
    (live : x ∈ sites j.source (oracle j.source.input)) (key : x.key = some a.defn.key) :
    let pos := (atId l x.owner).address + x.offset
    let base := match x.kind with
      | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    let value := if x.kind.isSize then a.symbol.size else a.symbol.value
    memory b pos x.kind.form.width =
      (Relr.octets x.kind.form.width (x.kind.form.bits ((value : Int) + x.addend - base))).map some := by
  obtain ⟨_,winner,addr,length⟩ := absolute_target ok file m
  rw [lookup_oracle] at winner
  have stored := (loaded file (supported ok) live).2
  cases h : x.kind <;>
    simpa [place,key,winner,h,targetFor,Kind.isSize,addr,length,Field.write,Field.width,
      Field.expression,Field.base,Relr.FileHistory.word,Relr.order] using stored

theorem absolute_directory {r : Request} {j : Job} {b : ByteArray} (ok : prepare r = .ok j)
    (file : Executable j b) {a : Absolute} (mem : a ∈ j.absolute) (named : a.symbol.name ≠ []) :
    ∃ i, let t := outputTables j
      t.decoded.symbols[i]? = some a.symbol ∧
      readSymbol b 8 t.st t.strings i = .ok a.symbol := by
  obtain ⟨_,_,source⟩ := prepared_inputs ok
  obtain ⟨idx,src,f,i,slot,read,row,abs,valid,_⟩ := ((parse_constants source a).mp mem).1
  obtain ⟨_,_,_,_,rows⟩ := sources source
  obtain ⟨_,_,_,fileEq,_,decl⟩ := rows idx src slot
  rw [read] at fileEq
  cases fileEq
  have other := ((decl.2.2.2.2 i a.symbol row).2 (by simp [defines,abs,valid])).1
  let s := Symbol.mk a.symbol.name a.symbol.info shnAbs a.symbol.value a.symbol.size
  have label : s ∈ labels j :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨a,mem,by simp [named,s]⟩))
  have inTail := (output_labels j).mem_iff.mpr label
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_tail inTail)
  have raw := (directory_correct ok file).2.2.2.2.1 i _ atRow
  have result := (output_symbol ok file atRow).1
  have eq : s.decoded = a.symbol := by
    simp [Symbol.decoded,s,← abs,← other]
  rw [eq] at raw result
  exact ⟨i,raw.1,result⟩

end LinkReference
