import LinkReferenceDynamicLocalProofs
import LinkReferenceDynamicPackProofs
import DynLifecycle

/-! From priority order through the physical dynamic tags to callback
words after relocation. Finalization walks the same array backwards. -/
namespace LinkReference.Dynamic.Callbacks
open Relr.Dynamic Relr.Elf LinkObjects

variable {j : Job} {b : ByteArray} {o : Dso} {m : Map}
  {extra : List (Option Request)} {k : LinkArrays.Family} {p : Piece}

theorem ordered {files : List Batch.ObjectFile} {ps : List Part} {g : Batch.Group}
    (ok : Batch.pack files (prioritize ps) (label k) = .ok g) :
    let parts := g.slots.map Packing.Piece.part
    parts.Pairwise (fun a b => LinkArrays.order a.name ≤ LinkArrays.order b.name) ∧
    ∀ a b, [a,b].Sublist ps → Batch.family a = label k → Batch.family b = label k →
      LinkArrays.order a.name = LinkArrays.order b.name → [a,b].Sublist parts := by
  have trans (a b c : Part) : byPriority a b → byPriority b c → byPriority a c := by
    simp [byPriority]
    omega
  have total (a b : Part) : byPriority a b || byPriority b a := by
    simp [byPriority]
    omega
  intro parts
  unfold parts
  rw [(Batch.packed ok).1]
  constructor
  · simpa [prioritize,byPriority] using
      (List.pairwise_mergeSort trans total ps).filter (fun a => Batch.family a == label k)
  intro a b pair left right eq
  have kept := List.pair_sublist_mergeSort trans total
    (show byPriority a b by simp [byPriority,eq]) pair
  simpa [left,right,prioritize] using kept.filter (fun a => Batch.family a == label k)

def wordsAt (j : Job) (m : Map) (mem : Relr.Store.File) (k : LinkArrays.Family) :=
  let size := ((find j k).map (·.sec.size)).getD 0
  (List.range (size/8)).map fun i => peek 8 mem (addr m (label k)+8*i)

private theorem readArray (pub : Published j m o) {a n : Nat}
    (entry : (k,a,n) ∈ directory) (mem : Relr.Store.File) :
    Lifecycle.array o mem a n = .ok (wordsAt j m mem k) := by
  obtain ⟨base,size,mapped⟩ := pub.2.2 _ entry
  simp only at base size mapped
  unfold Lifecycle.array wordsAt
  rw [base,size]
  cases h : find j k with
  | none => rfl
  | some p =>
    have valid := mapped p (by simp [h])
    simp [valid.2.1,valid.2.2.1]

/-- This applies to ordinary PIEs, DSOs and glibc startup, with any
relocated memory supplied by their respective loader certificates. -/
theorem callbacks (pub : PublishesAt j o m extra) (mem : Relr.Store.File) :
    let read := wordsAt j m mem
    let direct := fun t => (routine j m t).toList.map (o.src.bias + ·)
    Lifecycle.callbacks o mem =
      .ok ⟨read .preinit,direct 12 ++ read .init,(read .fini).reverse ++ direct 13⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tags,_⟩ := pub
  have pre := readArray (k := .preinit) (a := 32) (n := 33) tags (by decide) mem
  have init := readArray (k := .init) (a := 25) (n := 27) tags (by decide) mem
  have fini := readArray (k := .fini) (a := 26) (n := 28) tags (by decide) mem
  simp [Lifecycle.callbacks,pre,init,fini,Lifecycle.direct,tags.1,tags.2.1]
  rfl

private theorem word {i offset : Nat} (mem : Relr.Store.File) (found : find j k = some p)
    (index : offset = 8*i) (room : offset+8 ≤ p.sec.size) :
    (wordsAt j m mem k)[i]? = some (peek 8 mem (addr m (label k)+offset)) := by
  simp only [wordsAt,found,Option.map_some,Option.getD_some]
  rw [List.getElem?_map,List.getElem?_range (by omega)]
  simp [index]

theorem localCallback (c : Certificate j b) (found : find j k = some p)
    {r : LocalPointer} (mem : r ∈ j.fixups.locals) (src : r.source = label k)
    {i : Nat} (index : r.offset = 8*i) (room : r.offset+8 ≤ p.sec.size)
    (calls : List Request) (bias : Nat) {schedule : List Op}
    (order : List.Perm schedule (c.obj.rs.map Request.lower)) :
    let m := (plan j).spots
    let relocated := relocate (scopeOf c.group.objects) c.obj.mem c.obj.rs bias schedule
    (wordsAt j m (c.group.after c.obj calls).mem k)[i]? = some (r.value m % 2^64) ∧
    (wordsAt j m relocated k)[i]? = some ((bias+r.value m) % 2^64) := by
  obtain ⟨_,current,rebased⟩ := localPointer c mem calls bias
  intro m relocated
  rw [word _ found index room,word _ found index room,← src]
  exact ⟨congrArg some current,congrArg some (rebased _ order).2⟩

theorem symbolicCallback (c : Certificate j b) (found : find j k = some p)
    {r : Reference} {n : Nat} (row : j.pointers[n]? = some r) (src : r.source = label k)
    {i : Nat} (index : r.offset = 8*i) (room : r.offset+8 ≤ p.sec.size)
    (calls : List Request) :
    ∃ s v, c.obj.symbols[r.sym]? = some s ∧
      ResolvedWith false (scopeOf c.group.objects) s v ∧
      (wordsAt j (plan j).spots (c.group.after c.obj calls).mem k)[i]? =
        some ((v+r.addend) % 2^64) := by
  obtain ⟨s,v,sym,_,bound,loaded⟩ := pointer c row calls
  refine ⟨s,v,sym,bound,?_⟩
  rw [word _ found index room,← src,loaded]

/-- No initializer or finalizer can be a hole. For every in-bounds
index the value read from memory comes either from a local text
address or from symbol resolution in the actual dependency order. -/
theorem everyCallback (c : Certificate j b) (found : find j k = some p)
    {i : Nat} (lt : i < p.sec.size/8) (calls : List Request) :
    let m := (plan j).spots
    let slot := (wordsAt j m (c.group.after c.obj calls).mem k)[i]?
    (∃ r ∈ j.fixups.locals, r.label = ".text" ∧ slot = some (r.value m % 2^64)) ∨
    ∃ r ∈ j.pointers, ∃ s v, c.obj.symbols[r.sym]? = some s ∧
      ResolvedWith false (scopeOf c.group.objects) s v ∧ slot = some (v % 2^64) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tags,_⟩ := c.published
  have h : ∃ a n, (k,a,n) ∈ directory := by cases k <;> simp [directory]
  obtain ⟨a,n,entry⟩ := h
  have covered := (tags.2.2 _ entry).2.2
  simp only [found,Option.toList_some,List.mem_singleton,forall_eq] at covered
  have present := covered.2.2.2 i (List.mem_range.mpr lt)
  intro m slot
  rcases present with ⟨r,mem,src,off,code⟩ | ⟨r,mem,src,off,zero⟩
  · have loaded := localCallback c found mem src off (by omega) calls 0 (List.Perm.refl _)
    exact .inl ⟨r,mem,code,loaded.1⟩
  obtain ⟨n,row⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s,v,sym,bound,loaded⟩ := symbolicCallback c found row src off (by omega) calls
  exact .inr ⟨r,mem,s,v,sym,bound,by simpa [zero] using loaded⟩

end LinkReference.Dynamic.Callbacks
