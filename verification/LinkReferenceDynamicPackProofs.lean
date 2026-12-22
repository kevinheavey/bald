import LinkReferenceDynamicProofs

/-! From the original section table and file bytes to the loaded
contribution, including the padding before each aligned input. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Store Relr.Dynamic.Dir

variable {files : List ObjectFile} {parts : List LinkObjects.Part} {label : String}
  {start : Nat} {g : Group} {x : Packing.Piece}

theorem copiedFrom {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) {y : β} (m : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => rw [List.mapM_nil] at ok; cases ok; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨z,hz,ok⟩ := bound ok
    obtain ⟨rest,hr,ok⟩ := bound ok
    cases ok
    rcases List.mem_cons.mp m with rfl | tail
    · exact ⟨x,by simp,hz⟩
    obtain ⟨a,ha,hit⟩ := ih hr tail
    exact ⟨a,List.mem_cons_of_mem x ha,hit⟩

theorem copyBytes {w : Write} (ok : copy files x = .ok w) :
    w.offset = x.addr ∧ w.bytes.length = x.part.size ∧
    ∃ f s, files[x.part.block.id/LinkIndex.stride]? = some f ∧
      f.info.sections[x.part.block.id%LinkIndex.stride]? = some s ∧
      w.bytes = Relr.Store.read (bytes f.data) s.start s.size := by
  unfold copy at ok
  obtain ⟨data,h,ok⟩ := bound ok
  cases ok
  unfold source at h
  simp only at h
  split at h
  · next f file =>
      split at h
      · next s sec =>
          obtain ⟨_,size,h⟩ := bound h
          cases h
          simp [need] at size
          exact ⟨rfl,by simp [size],f,s,file,sec,rfl⟩
      · contradiction
  · contradiction

theorem installed (base : File) {slots : List Packing.Piece} {writes : List Write}
    (ok : slots.mapM (copy files) = .ok writes)
    (apart : slots.Pairwise fun a b => a.stop ≤ b.addr) (m : x ∈ slots) :
    ∃ w, copy files x = .ok w ∧
      Relr.Store.read (queue base writes) w.offset w.bytes.length = w.bytes := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp m
  rw [List.mapM_append] at ok
  obtain ⟨before,_,ok⟩ := bound ok
  obtain ⟨rest,hr,ok⟩ := bound ok
  cases ok
  rw [List.mapM_cons] at hr
  obtain ⟨w,hw,hr⟩ := bound hr
  obtain ⟨after,ha,hr⟩ := bound hr
  cases hr
  refine ⟨w,hw,read_last _ before after w ?_⟩
  intro other ho
  obtain ⟨z,hz,write⟩ := copiedFrom ha ho
  rw [(copyBytes hw).1,(copyBytes hw).2.1,(copyBytes write).1]
  exact .inr ((List.pairwise_cons.mp (List.pairwise_append.mp apart).2.1).1 z hz)

theorem packed (ok : pack files parts label start = .ok g) :
    g.slots.map Packing.Piece.part = parts.filter (fun p => family p == label) ∧
    g.slots.Pairwise (fun a b => a.stop ≤ b.addr) ∧
    ∀ y ∈ g.slots, start ≤ y.addr ∧ y.stop ≤ g.piece.content.length ∧
      y.addr % max 1 y.part.alignment = 0 ∧ g.piece.align % max 1 y.part.alignment = 0 ∧
      ∃ f s, files[y.part.block.id/LinkIndex.stride]? = some f ∧
        f.info.sections[y.part.block.id%LinkIndex.stride]? = some s ∧
        ∀ i < y.part.size, g.piece.content[y.addr+i]? = some (bytes f.data (s.start+i)) := by
  unfold pack filled at ok
  simp only at ok
  split at ok
  · next first rest h =>
      obtain ⟨ws,copied,ok⟩ := bound ok
      obtain ⟨_,compat,ok⟩ := bound ok
      cases ok
      simp [need] at compat
      refine ⟨Packing.preserved ..,Packing.disjoint ..,?_⟩
      intro y hy
      obtain ⟨lo,hi,aligned⟩ := Packing.aligned hy
      obtain ⟨w,hw,stored⟩ := installed (fun _ => 0) copied (Packing.disjoint ..) hy
      obtain ⟨atPos,len,f,s,file,sec,raw⟩ := copyBytes hw
      refine ⟨lo,by simpa using hi,aligned,compat y hy,f,s,file,sec,?_⟩
      intro i lt
      have inside : i < w.bytes.length := by omega
      have literal := congrArg (fun xs => xs[i]?) (stored.trans raw)
      rw [List.getElem?_eq_getElem (by simpa using inside),read_at,
        List.getElem?_eq_getElem (by simpa [← raw] using inside),read_at,atPos] at literal
      rw [List.getElem?_eq_getElem ?_,read_at,Nat.zero_add]
      · exact literal
      · simp only [read_length]; unfold Packing.Piece.stop at hi; omega
  · contradiction

/-- A byte outside all displacements and implicit addends comes from the original
object's own section at its own offset, even if another file used the
same section number. The memory address includes all preceding padding. -/
theorem loadedInput {j : Job} {b : ByteArray} (c : Certificate j b)
    (made : pack files parts label start = .ok g) (piece : g.piece ∈ j.pieces)
    (mem : x ∈ g.slots) :
    let base := addr (plan j).spots g.piece.label + x.addr
    base % max 1 x.part.alignment = 0 ∧
    ∃ f s, files[x.part.block.id/LinkIndex.stride]? = some f ∧
      f.info.sections[x.part.block.id%LinkIndex.stride]? = some s ∧
      ∀ i < x.part.size, (∀ w ∈ patches j (plan j).spots g.piece.label,
        x.addr+i < w.offset ∨ w.offset+w.bytes.length ≤ x.addr+i) →
      Relr.Mapping.loadedByte c.obj.dir.ss (bytes b) (base+i) =
        some (bytes f.data (s.start+i)) := by
  intro base
  obtain ⟨_,_,al,div,f,s,file,sec,atByte⟩ := (packed made).2.2 x mem
  obtain ⟨_,_,pos,sectionAligned,_⟩ := c.covered g.piece piece
  rw [pos] at sectionAligned
  have baseAligned := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div)
    (Nat.dvd_of_mod_eq_zero sectionAligned)
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add baseAligned (Nat.dvd_of_mod_eq_zero al)),
    f,s,file,sec,?_⟩
  intro i lt away
  unfold base
  rw [Nat.add_assoc]
  exact untouched c piece (atByte i lt) away

/-- A symbol's value changes by exactly its file's contribution offset.
The owning output section and size are retained through rebasing. -/
theorem symbolOffset {gs : List Group} {i : Nat} {s t : Objects.Symbol}
    (h : rebase gs i s = .ok t) :
    ∃ p x, locate gs (s.sect + LinkIndex.stride * i) = .ok (p,x) ∧ t.sect = p.sec.index ∧
      t.value = x.addr+s.value ∧ t.name = s.name ∧ t.size = s.size ∧
      t.value+t.size ≤ x.stop := by
  unfold rebase at h
  obtain ⟨⟨p,y⟩,loc,h⟩ := bound h
  obtain ⟨_,sz,h⟩ := bound h
  cases h
  simp [need] at sz
  exact ⟨p,y,loc,rfl,rfl,rfl,rfl,by
    simp only [Packing.Piece.stop,Nat.add_assoc]
    exact Nat.add_le_add_left sz.2.1 _⟩

end LinkReference.Dynamic.Batch
