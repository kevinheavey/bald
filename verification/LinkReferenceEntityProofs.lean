import LinkReferenceEntityLink
import LinkReferenceSectionImage

/-! After subdivision the old symbols still have their input winners.
The new keys name individual entries. Recover an original literal byte
and the value of a reference to an interior byte at the new layout. -/
namespace LinkReference.Entities
open LinkObjects LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects Relr.Mapping
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {j q : Job} {es : List Entry} {a : Site} {d : Defn} {e : Entry}
  {l : Layout} {out : ByteArray}

theorem expanded (ok : expand j = some q) :
    q = lower j (entries j) ∧ Safe j (entries j) := by
  dsimp only [expand] at ok
  split at ok <;> try contradiction
  rename_i h
  simp at h
  exact ⟨(Option.some.inj ok).symm,h.2⟩

theorem same_files (j : Job) (es : List Entry) :
    (select (lower j es).source.input).filterMap Object.fileSlot =
    (select j.source.input).filterMap Object.fileSlot := by
  change ((select j.source.input) ++ [_]).filterMap Object.fileSlot = _
  rw [List.filterMap_append]
  exact List.append_nil _

theorem winner (safe : Safe j es) (m : d ∈ (select j.source.input).flatMap Object.defs) :
    lookup (lower j es).source.input d.key = lookup j.source.input d.key := by
  rw [lookup_oracle,lookup_oracle]
  exact safe.2.2.2.1 d m

theorem selected (ok : find es a.owner a.offset = some e) :
    e ∈ es ∧ e.owner = a.owner ∧ e.span.start ≤ a.offset ∧ a.offset < e.span.stop := by
  have hit := List.find?_some ok
  simp only [Span.has,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  exact ⟨List.mem_of_find?_eq_some ok,hit⟩

theorem moved (safe : Safe j es) (m : a ∈ sites j.source (oracle j.source.input)) :
    move (oracle j.source.input) es a ∈
      sites (lower j es).source (oracle (lower j es).source.input) := by
  rw [safe.2.2.2.2.2]
  exact List.mem_map_of_mem m

theorem read (safe : Safe j es) (file : SectionBounds.Loaded (lower j es) l out)
    (m : a ∈ sites j.source (oracle j.source.input)) :
    let f := place l (oracle (lower j es).source.input) (move (oracle j.source.input) es a)
    memory out f.place f.width = f.write.bytes.map some := by
  rcases file with plain | ⟨_,merged⟩
  · exact (loaded plain safe.1 (moved safe m)).2
  · exact (Sharing.loaded merged safe.1 (moved safe m)).2

private theorem rebase {resolve : Resolve} (h : find es a.owner a.offset = some e) :
    move resolve es a = {a with owner := e.id, offset := a.offset-e.span.start} := by
  simp [move,h]

theorem literal_byte (safe : Safe j es) (file : SectionBounds.Loaded (lower j es) l out)
    {b : ByteArray} {s : Section} {id i} (inside : s.start+i < b.size)
    (m : literal b s id i ∈ sites j.source (oracle j.source.input)) (cut : divided es id) :
    ∃ e ∈ es, e.owner = id ∧ e.span.start ≤ i ∧ i < e.span.stop ∧
      loadedByte (segments out) (bytes out) ((atId l e.id).address + (i-e.span.start)) =
        some (bytes b (s.start+i)) := by
  have active := (safe.2.2.2.2.1 _ m).1
  obtain ⟨chunk,found⟩ := Option.isSome_iff_exists.mp (active.1 cut).2.2
  obtain ⟨mem,owner,lo,hi⟩ := selected found
  refine ⟨chunk,mem,owner,lo,hi,?_⟩
  have stored := read safe file m
  dsimp only at stored
  rw [rebase found] at stored
  let f := place l (oracle (lower j es).source.input)
    {(literal b s id i) with owner := chunk.id, offset := i-chunk.span.start}
  have one : f.write.bytes = [bytes b (s.start+i)] :=
    literalByte (j := lower j es) (l := l) b s id i inside
  change memory out ((atId l chunk.id).address + (i-chunk.span.start)) 1 = f.write.bytes.map some at stored
  rw [one] at stored
  simpa [memory] using stored

/-- Subdivision cannot separate two entries of a relocation-bearing table. -/
theorem relocated_whole {idx input f sec id rs} (safe : Safe j es)
    (rows : Rows idx input f sec id rs) (mem : a ∈ rs)
    (live : a ∈ sites j.source (oracle j.source.input)) : divided es id = false := by
  obtain ⟨_,_,record⟩ := rows.record mem
  apply Bool.eq_false_iff.mpr
  intro cut
  rw [← record.owner] at cut
  exact record.nonliteral (((safe.2.2.2.2.1 a live).1.1 cut).1)

theorem original {r : Request} (preparedJob : prepare r = .ok j)
    (safe : Safe j es) (file : SectionBounds.Loaded (lower j es) l out)
    {inputs p idx b f s} (src : Origin inputs p idx b f s) (mem : p ∈ j.parts)
    (stored : s.kind ≠ 8) (cut : divided es p.block.id) (i : Nat) (lt : i < s.size) :
    ∃ e ∈ es, e.owner = p.block.id ∧ UnitSpan p e.span ∧
      e.span.start ≤ i ∧ i < e.span.stop ∧
      loadedByte (segments out) (bytes out) ((atId l e.id).address + (i-e.span.start)) =
        some (bytes b (s.start+i)) := by
  have init : p.zeroFill = false := by
    have type := src.2.2.2.2.2.2.1
    cases h : p.zeroFill <;> simp_all
  obtain ⟨_,_,blocks,_,_⟩ := prepared preparedJob
  have live := List.mem_map_of_mem (f := Part.block) mem
  rw [blocks] at live
  obtain ⟨_,extent,rs,fill,rows⟩ := exact_rows src init
  have no : rs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a m
    have active : a ∈ sites j.source (oracle j.source.input) :=
      List.mem_flatMap.mpr ⟨p.block,live,by rw [fill]; exact List.mem_append_left _ m⟩
    exact Bool.false_ne_true ((relocated_whole safe rows m active).symm.trans cut)
  have site : literal b s p.block.id i ∈ sites j.source (oracle j.source.input) := by
    refine List.mem_flatMap.mpr ⟨p.block,live,?_⟩
    rw [fill,no,completeSites]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_range.mpr lt,by simp⟩))
  obtain ⟨chunk,member,id,inside⟩ := literal_byte safe file (by omega) site cut
  obtain ⟨q,part,same,unit⟩ := (safe.2.2.1 _ member).2
  have eq := part_unique preparedJob part mem (same.symm.trans id)
  exact ⟨chunk,member,id,eq ▸ unit,inside⟩

theorem target_entry (safe : Safe j es) (m : a ∈ sites j.source (oracle j.source.input))
    (win : a.key.bind (oracle j.source.input) = some d) (ordinary : a.kind.isSize = false)
    (cut : divided es d.sectionId) :
    ∃ e ∈ es, ∃ pos, destination es a d = some e ∧ offset a d = some pos ∧
      e.owner = d.sectionId ∧ e.span.start ≤ pos ∧ pos ≤ e.span.stop := by
  have active := (safe.2.2.2.2.1 a m).1.2
  simp only [win,Option.all_some,ordinary,cut,Bool.not_true,Bool.false_or] at active
  obtain ⟨chunk,found⟩ := Option.isSome_iff_exists.mp active
  have test := found
  simp [destination,ordinary,Option.bind_eq_some_iff] at test
  obtain ⟨_,pos,off,yes⟩ := test
  rcases yes with yes | ⟨_,yes⟩
  · have hit := List.find?_some yes
    simp only [Span.has,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
    exact ⟨chunk,List.mem_of_find?_eq_some yes,pos,found,off,hit.1,hit.2.1,Nat.le_of_lt hit.2.2⟩
  · have hit := List.find?_some yes
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    have mem := List.mem_of_find?_eq_some yes
    obtain ⟨_,_,_,_,_,order,_⟩ := (safe.2.2.1 _ mem).2
    exact ⟨chunk,mem,pos,found,off,hit.1,by omega,by omega⟩

private theorem shifted {n : Nat} (ok : offset a d = some n) :
    (n : Int) + (if d.kind = 3 then 0 else a.addend) = d.value + a.addend := by
  by_cases sectionSym : d.kind = 3
  · simp [offset,sectionSym,Option.bind_eq_some_iff,guard] at ok
    rw [ite_eq_left sectionSym]
    omega
  · simp [offset,sectionSym] at ok
    rw [ite_eq_right sectionSym,ok]

def expected (l : Layout) (a : Site) (d : Defn) (e : Entry) (pos : Nat) : Field :=
  let b := atId l a.owner
  let addr := (atId l e.id).address + (pos-e.span.start)
  ⟨a.kind,b.file+a.offset,b.address+a.offset,addr,if d.kind = 3 then 0 else a.addend⟩

/-- For STT_SECTION the address already includes the addend. A
non-section label keeps its addend relative to the moved symbol. -/
theorem relocated (safe : Safe j es) (file : SectionBounds.Loaded (lower j es) l out)
    (m : a ∈ sites j.source (oracle j.source.input))
    (win : a.key.bind (oracle j.source.input) = some d) (ordinary : a.kind.isSize = false)
    (cut : divided es d.sectionId) :
    ∃ e ∈ es, ∃ pos, offset a d = some pos ∧ e.owner = d.sectionId ∧
      e.span.start ≤ pos ∧ pos ≤ e.span.stop ∧
      let f := expected l a d e pos
      memory out f.place f.width = f.write.bytes.map some := by
  obtain ⟨chunk,member,pos,found,off,id,lo,hi⟩ := target_entry safe m win ordinary cut
  have plain : find es a.owner a.offset = none := by
    cases t : find es a.owner a.offset with
    | none => rfl
    | some e =>
      obtain ⟨inside,same,_⟩ := selected t
      have src : divided es a.owner := List.any_eq_true.mpr ⟨_,inside,beq_iff_eq.mpr same⟩
      have absent := ((safe.2.2.2.2.1 a m).1.1 src).2.1
      rw [absent] at win
      contradiction
  have use : move (oracle j.source.input) es a =
      {a with key := some chunk.key, addend := (d.value : Int) + a.addend - chunk.span.start} := by
    simp [move,plain,win,found]
  have stored := read safe file m
  have binding := (safe.2.2.1 chunk member).1
  have expr := shifted off
  refine ⟨chunk,member,pos,off,id,lo,hi,?_⟩
  have eq : ((atId l chunk.id).address : Int) + (d.value + a.addend - chunk.span.start) =
      ((atId l chunk.id).address + (pos-chunk.span.start : Nat) : Nat) +
        (if d.kind = 3 then 0 else a.addend) := by omega
  simp only [use,place,Option.bind_some,binding,Option.map_some,
    targetFor,ordinary,Bool.false_eq_true,↓reduceIte,target,Entry.defn,Nat.add_zero,
    Option.getD_some,expected,Field.write,Field.width,Field.expression,Field.base,eq] at stored ⊢
  exact stored

/-- Size-only uses, unresolved weak references and uses of ordinary
symbols retain the entire original field, including its addend. -/
theorem unchanged (safe : Safe j es) (file : SectionBounds.Loaded (lower j es) l out)
    (m : a ∈ sites j.source (oracle j.source.input)) (fixed : divided es a.owner = false)
    (outside : ∀ d, a.key.bind (oracle j.source.input) = some d →
      a.kind.isSize ∨ divided es d.sectionId = false) :
    let f := place l (oracle j.source.input) a
    memory out f.place f.width = f.write.bytes.map some := by
  have missing {id : Nat} (h : divided es id = false) (off : Nat) : find es id off = none := by
    simp only [divided,List.any_eq_false] at h
    exact List.find?_eq_none.mpr fun e inside cond => h e inside ((Bool.and_eq_true _ _).mp cond).1
  have stay : move (oracle j.source.input) es a = a := by
    cases use : a.key.bind (oracle j.source.input) with
    | none => simp [move,missing fixed,use]
    | some d =>
      have skip : destination es a d = none := by
        rcases outside d use with size | uncut
        · simp [destination,size,guard]
        · have past (n : Nat) :
              (es.find? fun e => e.owner == d.sectionId && e.span.stop == n) = none := by
            simp only [divided,List.any_eq_false] at uncut
            exact List.find?_eq_none.mpr fun e inside cond =>
              uncut e inside ((Bool.and_eq_true _ _).mp cond).1
          cases k : offset a d <;> cases size : a.kind.isSize <;>
            simp [destination,guard,size,k,missing uncut,past]
      simp [move,missing fixed,use,skip]
  have readback := read safe file m
  simpa only [stay,place,(safe.2.2.2.2.1 a m).2] using readback

end LinkReference.Entities
