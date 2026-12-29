import PeLinkAudit
import PeLinkRelocProofs

/-! What follows for a running program from a link that passed the audit.
`Runs` says what memory holds once Windows has loaded the image at any
address and bound its imports. The other theorems read it as code does: a
call reaches its function, a pointer holds an address, and an import slot
holds the function that the DLL exports. -/
namespace PeLink.Link
open CoreLink CoreLink.Patch Relr

/-! ## Bytes of the file -/

theorem bytes_get (b : ByteArray) (p : Nat) : Elf.bytes b p = (b.data[p]?.map (·.toNat)).getD 0 := by
  unfold Elf.bytes
  by_cases h : p < b.size
  · simp [h,ByteArray.get]
  · simp [h]

private theorem bytes_past {b : ByteArray} {p : Nat} (h : b.size ≤ p) : Elf.bytes b p = 0 := by
  unfold Elf.bytes
  exact dite_eq_right (by omega)

private theorem bytes_extract (b : ByteArray) (p n j : Nat) (h : j < n) :
    Elf.bytes (b.extract p (p+n)) j = Elf.bytes b (p+j) := by
  rw [bytes_get,bytes_get,ByteArray.data_extract,Array.getElem?_extract]
  by_cases s : p+j < b.data.size
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega),Array.getElem?_eq_none (Nat.le_of_not_lt s)]

private theorem zeros_byte {b : ByteArray} {p q k : Nat} (h : Zeros b p q) (low : p ≤ k) (high : k < q) :
    Elf.bytes b k = 0 := by
  by_cases s : k < b.size
  · have e := bytes_extract b p (q-p) (k-p) (by omega)
    rw [show p+(q-p) = q by omega,show p+(k-p) = k by omega] at e
    rw [← e,bytes_get]
    cases c : (b.extract p q).data[k-p]? with
    | none => rfl
    | some y =>
      have all := Array.all_eq_true_iff_forall_mem.mp h y (Array.mem_of_getElem? c)
      simp only [beq_iff_eq] at all
      simp [all]
  · exact bytes_past (by omega)

/-! ## Sections of the image -/

private theorem pairwise_or {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    x = y ∨ R x y ∨ R y x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact .inr (.inl (h i j hi hj lt))
  · exact .inl rfl
  · exact .inr (.inr (h j i hj hi gt))

/-- Each byte of a range that one section holds is found there. -/
private theorem region_byte {b : ByteArray} {v : View} (h : Sound b v) {a n i : Nat} {r : Region}
    (e : (v.mapped b).region a n = some r) (lt : i < n) :
    (v.mapped b).region (a+i) 1 = some r ∧ r.address ≤ a ∧ a+n ≤ r.address+r.size := by
  have mem : r ∈ v.regions.toList := List.mem_of_find?_eq_some e
  have ok := List.find?_some e
  simp only [decide_eq_true_eq] at ok
  refine ⟨?_,ok⟩
  cases c : (v.mapped b).region (a+i) 1 with
  | none =>
    have := List.find?_eq_none.mp c r mem
    simp only [decide_eq_true_eq] at this
    omega
  | some s =>
    have hs : s ∈ v.regions.toList := List.mem_of_find?_eq_some c
    have inside := List.find?_some c
    simp only [decide_eq_true_eq] at inside
    rcases pairwise_or (sections_apart h).1 mem hs with rfl | lt | lt
    · rfl
    · omega
    · omega

/-- A part's place in memory shows what the file stores for it, and then zeros. -/
private theorem held_byte {x : Plan} {b : ByteArray} {v : View} {p : Part} {r : Region} (h : Sound b v)
    (held : HeldIn x b v p r) {j : Nat} (lt : j < p.section_.size) :
    (v.mapped b).byte (p.address+j) = if j < p.section_.data.size then
      Elf.bytes b (r.offset+(p.address-r.address)+j) else 0 := by
  obtain ⟨one,low,high⟩ := region_byte h held.region lt
  simp only [Mapped.byte,one,Option.bind_some,Region.position]
  have file : (v.mapped b).file = b := rfl
  have stored := held.stored
  by_cases s : p.address+j < r.address+r.stored
  · rw [ite_eq_left (by omega)]
    simp only [file]
    rw [show r.offset+(p.address+j-r.address) = r.offset+(p.address-r.address)+j by omega]
    split
    · rfl
    · exact zeros_byte held.zeros (by omega) (by omega)
  · rw [ite_eq_right (by omega)]
    show 0 = _
    split
    · omega
    · rfl

/-! ## Fields -/

theorem mapM_mem {f : α → Result β} : ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys →
    (∀ y ∈ ys, ∃ a ∈ l, f a = .ok y) ∧ ∀ a ∈ l, ∃ y ∈ ys, f a = .ok y
  | [], ys, h => by cases h; simp
  | a::l, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨zs,hz,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨back,forth⟩ := mapM_mem hz
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨a,List.mem_cons_self,hy⟩
      · obtain ⟨c,hc,e⟩ := back z hz
        exact ⟨c,List.mem_cons_of_mem _ hc,e⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨y,List.mem_cons_self,hy⟩
      · obtain ⟨z,hz,e⟩ := forth c hc
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem label_ok {name : String} {r : Result α} {a : α} (h : label name r = .ok a) : r = .ok a := by
  cases r <;> simp_all [label,Except.mapError]

/-- Fields come from the relocations of the input, and none is missed. -/
theorem fields_exact {x : Plan} {p : Part} {fs : List Plan.Field} (h : x.fields p = .ok fs) :
    (∀ f ∈ fs, ∃ q ∈ p.section_.fixups.toList, x.resolve p q = .ok (some f)) ∧
      ∀ q ∈ p.section_.fixups.toList, x.resolve p q = .ok none ∨ ∃ f ∈ fs, x.resolve p q = .ok (some f) := by
  obtain ⟨all,ok,h⟩ := bind_ok.mp h
  cases h
  obtain ⟨back,forth⟩ := mapM_mem ok
  constructor
  · intro f hf
    simp only [List.mem_filterMap,id_eq,exists_eq_right] at hf
    obtain ⟨q,hq,e⟩ := back _ hf
    exact ⟨q,hq,label_ok e⟩
  · intro q hq
    obtain ⟨y,hy,e⟩ := forth q hq
    cases y with
    | none => exact .inl (label_ok e)
    | some f => exact .inr ⟨f,List.mem_filterMap.mpr ⟨_,hy,rfl⟩,label_ok e⟩

/-- Only the distance of a call that never runs has another rule than its relocation says. -/
theorem rule_same {x : Plan} {p : Part} {q : Fixup} {k : Reloc.Rule} (h : k ≠ ⟨.relative 4,.bytes 4 .signed⟩ ∨ x.idle p q = false) :
    x.rule p q k = k := by
  unfold Plan.rule
  rw [ite_eq_right]
  rintro ⟨same,idle⟩
  rcases h with h | h
  · exact h same
  · rw [idle] at h; cases h

theorem rule_width {x : Plan} {p : Part} {q : Fixup} {k : Reloc.Rule} : (x.rule p q k).field.width = k.field.width := by
  unfold Plan.rule
  split
  · rename_i h; rw [h.1]; rfl
  · rfl

/-- The distance of a call that never runs only has another fit. -/
theorem rule_fit {x : Plan} {p : Part} {q : Fixup} {n : Nat} {o : Reloc.Fit} :
    ∃ o', x.rule p q ⟨.relative n,.bytes 4 o⟩ = ⟨.relative n,.bytes 4 o'⟩ := by
  unfold Plan.rule
  split
  · rename_i h
    obtain ⟨rfl,_⟩ : n = 4 ∧ o = .signed := by simpa using h.1
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- A field holds what its relocation's rule computes. -/
theorem resolve_exact {x : Plan} {p : Part} {q : Fixup} {f : Plan.Field} (h : x.resolve p q = .ok (some f)) :
    ∃ r t old, Reloc.entry x.dialect x.job.target q.kind = .rule r ∧ x.target p q = .ok (some t) ∧
      f.offset = q.offset ∧ f.width = r.field.width ∧ f.offset+f.width ≤ p.section_.data.size ∧
      old = Elf.number p.section_.data f.offset f.width ∧
      (x.rule p q r).apply ⟨x.job.base,p.address+q.offset⟩ t q.addend old = .ok f.value ∧
      p.rebase r t = .ok f.rebase := by
  unfold Plan.resolve at h
  split at h
  · cases h
  · cases h
  · rename_i r he
    obtain ⟨t,ht,h⟩ := bind_ok.mp h
    cases t with
    | none => simp only at h; split at h <;> cases h
    | some t =>
      obtain ⟨old,ho,h⟩ := bind_ok.mp h
      unfold CoreLink.field at ho
      split at ho
      · rename_i fits
        cases ho
        obtain ⟨value,hv,h⟩ := bind_ok.mp h
        obtain ⟨base,hb,h⟩ := bind_ok.mp h
        cases h
        exact ⟨r,t,_,he,ht,rfl,rfl,fits,rfl,hv,hb⟩
      · cases ho

/-! ## The file as mapped -/

variable {x : Plan} {b : ByteArray} {v : View} {r : Runtime}

theorem read_congr {f g : Nat → Nat} {a c n : Nat} (h : ∀ i < n, f (a+i) = g (c+i)) :
    Store.read f a n = Store.read g c n := by
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

/-- The fields of a part whose contents are in the file, with what the audit found. -/
theorem fields_held (h : Facts x b v r) {p : Part} (hp : p ∈ x.parts.toList) :
    ∃ fs, x.fields p = .ok fs ∧ (fs.map (·.span)).Pairwise Apart ∧
      ∀ f ∈ fs, f.offset+f.width ≤ p.section_.size ∧ (f.rebase.isSome = true → x.job.fixed = true ∨ f.width = x.job.target.width) := by
  have both : ∀ {d : ByteArray}, Relocated x p d → ∃ fs, x.fields p = .ok fs ∧ (fs.map (·.span)).Pairwise Apart ∧
      ∀ f ∈ fs, f.offset+f.width ≤ p.section_.size ∧ (f.rebase.isSome = true → x.job.fixed = true ∨ f.width = x.job.target.width) := by
    intro d ok
    obtain ⟨size,fs,e,_,values,far,wide⟩ := ok
    have := (h.sized p hp).1
    exact ⟨fs,e,far,fun f hf => ⟨by have := (values f hf).1; omega,wide f hf⟩⟩
  cases u : x.isTable p with
  | true => obtain ⟨d,_,ok⟩ := h.tables p hp u; exact both ok
  | false =>
    by_cases z : p.section_.size = 0
    · have none : p.section_.fixups.toList = [] := by simpa using (h.sized p hp).2 z
      exact ⟨[],by simp [Plan.fields,none,pure,Except.pure,Bind.bind,Except.bind],by simp,by simp⟩
    · obtain ⟨_,ok⟩ := h.held p hp z u
      exact both ok.contents

/-- Outside relocated fields, memory holds the bytes of the input. Bytes
past the stored contents count as zero there. -/
theorem byte_exact (h : Facts x b v r) {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {j : Nat} (lt : j < p.section_.size)
    (out : ∀ f ∈ fs, j < f.offset ∨ f.offset+f.width ≤ j) :
    (v.mapped b).byte (p.address+j) = Elf.bytes p.section_.data j := by
  obtain ⟨s,ok⟩ := h.held p hp (by omega) own
  rw [held_byte h.sound ok lt]
  split
  · rename_i inside
    obtain ⟨_,gs,e',same,_⟩ := ok.contents
    cases e.symm.trans e'
    have out' : ∀ t ∈ fs.map (·.span), j < t.1 ∨ t.1+t.2 ≤ j := by
      intro t ht
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      exact out f hf
    rw [← bytes_extract b _ _ _ inside,bytes_get,bytes_get,← wipe_outside _ _ _ out',same,wipe_outside _ _ _ out']
  · exact (bytes_past (by omega)).symm

/-- A relocated field holds the value that its relocation asks for. -/
theorem field_exact (h : Facts x b v r) {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {f : Plan.Field} (hf : f ∈ fs) :
    (v.mapped b).number (p.address+f.offset) f.width = f.value := by
  have full : p.section_.size ≠ 0 := by
    intro z
    obtain ⟨q,hq,_⟩ := (fields_exact e).1 f hf
    have none : p.section_.fixups.toList = [] := by simpa using (h.sized p hp).2 z
    rw [none] at hq
    cases hq
  obtain ⟨s,ok⟩ := h.held p hp full own
  obtain ⟨size,gs,e',_,values,_⟩ := ok.contents
  cases e.symm.trans e'
  obtain ⟨fits,value⟩ := values f hf
  have := (h.sized p hp).1
  rw [← value]
  refine congrArg Relr.value ?_
  refine read_congr fun i hi => ?_
  rw [Nat.add_assoc,held_byte h.sound ok (by omega),ite_eq_left (by omega),bytes_extract _ _ _ _ (by omega)]

/-! ## The loaded program -/

theorem width_known (h : Facts x b v r) : v.machine.width = x.job.target.width := by rw [h.headed.machine]

theorem parts_apart (h : Facts x b v r) {p q : Part} (hp : p ∈ x.parts.toList) (hq : q ∈ x.parts.toList) :
    p = q ∨ p.address+p.section_.size ≤ q.address ∨ q.address+q.section_.size ≤ p.address :=
  pairwise_or (List.pairwise_map.mp (Layout.separate_apart h.apart).2) hp hq

/-- The loader writes in import tables and in pointers that need the base. -/
private theorem writes_known (h : Facts x b v r) {a : Nat} (ha : a ∈ v.startupWrites) :
    (∃ q ∈ x.parts.toList, q.isSlots = true ∧ q.address ≤ a ∧ a+x.job.target.width ≤ q.stop) ∨
      x.job.fixed = false ∧ ∃ q ∈ x.parts.toList, ∃ fs f, x.fields q = .ok fs ∧ f ∈ fs ∧ f.rebase.isSome = true ∧
        a = q.address+f.offset := by
  rcases List.mem_append.mp ha with ha | ha
  · right
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have rebased := h.rebased
    cases hf : x.job.fixed with
    | true => simp only [hf,ite_true] at rebased; rw [rebased] at hc; cases hc
    | false =>
      simp only [hf,Bool.false_eq_true,ite_false] at rebased
      obtain ⟨all,ok,e⟩ := bind_ok.mp rebased
      simp only [pure,Except.pure,Except.ok.injEq] at e
      rw [← e,List.mem_mergeSort,List.mem_flatten] at hc
      obtain ⟨ys,hy,hc⟩ := hc
      obtain ⟨q,hq,e⟩ := (mapM_mem ok).1 ys hy
      refine ⟨rfl,q,hq,?_⟩
      split at e
      · cases e; cases hc
      · obtain ⟨fs,hfs,e⟩ := bind_ok.mp e
        cases e
        obtain ⟨f,hf,e⟩ := List.mem_filterMap.mp hc
        obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp e
        exact ⟨fs,f,hfs,hf,by simp [hk],rfl⟩
  · have := h.slotted a ha
    rw [width_known h] at this
    exact .inl this

private theorem away (h : Facts x b v r) {p : Part} (hp : p ∈ x.parts.toList) (still : p.isSlots = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {j n : Nat} (fits : j+n ≤ p.section_.size)
    (out : x.job.fixed = false → ∀ f ∈ fs, f.rebase.isSome = true → Apart (f.offset,f.width) (j,n)) :
    ∀ a ∈ v.startupWrites, Apart (a,v.machine.width) (p.address+j,n) := by
  intro a ha
  rw [width_known h]
  simp only [Apart] at out ⊢
  rcases writes_known h ha with ⟨q,hq,slots,low,high⟩ | ⟨moves,q,hq,gs,g,eg,hg,re,rfl⟩
  · simp only [Part.stop] at high
    rcases parts_apart h hp hq with rfl | far
    · rw [still] at slots; cases slots
    · omega
  · obtain ⟨gs',eg',_,each⟩ := fields_held h hq
    cases eg.symm.trans eg'
    obtain ⟨le,wide⟩ := each g hg
    have wide := (wide re).resolve_left (by simp [moves])
    rcases parts_apart h hp hq with rfl | far
    · cases e.symm.trans eg
      have := out moves g hg re
      omega
    · omega

/-- What memory holds once the program is loaded at `at_`. `found` gives the
address of each import. Every part of the image is an input section, but
exception rows and import tables have their own theorems. -/
structure Runs (x : Plan) (mem : Nat → Nat) (at_ : Nat) (found : String → ImportName → Nat) : Prop where
  /-- Outside its relocated fields a section holds the bytes of the input. -/
  bytes : ∀ p ∈ x.parts.toList, x.isTable p = false → p.isSlots = false → ∀ fs, x.fields p = .ok fs →
    ∀ j < p.section_.size, (∀ f ∈ fs, j < f.offset ∨ f.offset+f.width ≤ j) →
      mem (p.address+j) = Elf.bytes p.section_.data j
  /-- A field that does not depend on the base holds its value. -/
  values : ∀ p ∈ x.parts.toList, x.isTable p = false → p.isSlots = false → ∀ fs, x.fields p = .ok fs →
    ∀ f ∈ fs, f.rebase = none → value (Store.read mem (p.address+f.offset) f.width) = f.value
  /-- One that does moves with the image. -/
  pointers : ∀ p ∈ x.parts.toList, x.isTable p = false → p.isSlots = false → ∀ fs, x.fields p = .ok fs →
    ∀ f ∈ fs, f.rebase.isSome = true →
      (value (Store.read mem (p.address+f.offset) f.width)+x.job.base)%256^f.width = (f.value+at_)%256^f.width
  /-- The slot of each import record holds the address of what it names,
  unless its DLL is delayed. -/
  imports : ∀ i ∈ x.records.toList, x.job.delays i.source.library = false → ∃ a, x.index[(i.file,slotSection)]? = some a ∧
    value (Store.read mem a x.job.target.width) = found i.source.library i.source.source%256^x.job.target.width

/-- Whatever passes the audit runs as `Runs` says, at any address that the
image allows. -/
theorem runs (h : Facts x b v r) (at_ : Nat) (found : String → ImportName → Nat)
    (allowed : x.job.fixed = true → at_ = x.job.base) : Runs x (v.loaded b at_ found) at_ found := by
  constructor
  · intro p hp own still fs e j lt out
    have quiet := untouched (b := b) at_ found (away h hp still e (j := j) (n := 1) (by omega) fun _ f hf _ => by
      have := out f hf
      simp only [Apart]; omega)
    have one : ∀ g : Nat → Nat, value (Store.read g (p.address+j) 1) = g (p.address+j) := by
      intro g; simp [Store.read,value]
    rw [one,Mapped.number,one] at quiet
    exact quiet.trans (byte_exact h hp own e lt out)
  · intro p hp own still fs e f hf plain
    obtain ⟨gs,eg,far,each⟩ := fields_held h hp
    cases e.symm.trans eg
    refine (untouched at_ found (away h hp still e (each f hf).1 fun _ g hg re => ?_)).trans (field_exact h hp own e hf)
    rcases pairwise_or (List.pairwise_map.mp far) hf hg with rfl | a | a
    · rw [plain] at re; cases re
    · exact a.symm
    · exact a
  · intro p hp own still fs e f hf re
    obtain ⟨gs,eg,far,each⟩ := fields_held h hp
    cases e.symm.trans eg
    obtain ⟨fits,wide⟩ := each f hf
    cases hx : x.job.fixed with
    | true =>
      rw [untouched at_ found (away h hp still e fits fun no => by rw [hx] at no; cases no),field_exact h hp own e hf,
        allowed hx]
    | false =>
      have wide := (wide re).resolve_left (by simp [hx])
      obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp re
      have rebased := h.rebased
      simp only [hx,Bool.false_eq_true,ite_false] at rebased
      obtain ⟨all,ok,eq⟩ := bind_ok.mp rebased
      simp only [pure,Except.pure,Except.ok.injEq] at eq
      obtain ⟨ys,hy,ey⟩ := (mapM_mem ok).2 p hp
      have loads : p.section_.discardable = false := by
        obtain ⟨q,_,eq⟩ := (fields_exact e).1 f hf
        obtain ⟨_,_,_,_,_,_,_,_,_,_,base⟩ := resolve_exact eq
        unfold Part.rebase at base
        split at base
        · rw [← Except.ok.inj base] at hk; cases hk
        · simp_all
      simp only [loads,Bool.false_eq_true,ite_false,e,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ey
      have mem : (p.address+f.offset,k) ∈ v.relocations.toList := by
        rw [← eq,List.mem_mergeSort,List.mem_flatten]
        exact ⟨ys,hy,ey ▸ List.mem_filterMap.mpr ⟨f,hf,by simp [hk]⟩⟩
      have := rebase_exact h.sound at_ found mem
      rw [width_known h,h.headed.base] at this
      have value := field_exact h hp own e hf
      rw [wide] at value ⊢
      rw [value] at this
      exact this
  · intro i hi now
    have ok := h.imported i hi
    unfold Link.imports at ok
    rw [now] at ok
    obtain ⟨a,ha,ok⟩ : ∃ a, x.index[(i.file,slotSection)]? = some a ∧ (v.imports.toList.any fun m =>
        m.library == i.source.library && m.delayed == false && m.slots.toList.contains (a,i.source.source)) = true := by
      cases c : x.index[(i.file,slotSection)]? with
      | none => rw [c] at ok; cases ok
      | some a => rw [c] at ok; exact ⟨a,rfl,ok⟩
    obtain ⟨m,hm,ok⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨library,now⟩,slot⟩ := ok
    refine ⟨_,ha,?_⟩
    have := import_exact h.sound at_ found hm now slot
    rw [width_known h,library] at this
    exact this

/-- An import record of a delayed DLL has its slot in the delayed import
directory. At first the slot holds the address of the linker's code that loads the DLL. -/
theorem delay_exact (h : Facts x b v r) (at_ : Nat) (found : String → ImportName → Nat)
    (allowed : x.job.fixed = true → at_ = x.job.base) {i : Record} (hi : i ∈ x.records.toList)
    (late : x.job.delays i.source.library = true) :
    ∃ a, x.index[(i.file,slotSection)]? = some a ∧
      (∃ m ∈ v.imports.toList, m.library = i.source.library ∧ m.delayed = true ∧ (a,i.source.source) ∈ m.slots.toList) ∧
      ∃ stub, (v.mapped b).Allows (·.execute) stub 1 ∧
        value (Store.read (v.loaded b at_ found) a x.job.target.width)%256^x.job.target.width =
          (at_+stub)%256^x.job.target.width := by
  have ok := h.imported i hi
  unfold Link.imports at ok
  cases c : x.index[(i.file,slotSection)]? with
  | none => rw [c] at ok; cases ok
  | some a =>
    rw [c,late,Option.any_some] at ok
    obtain ⟨m,hm,ok⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨library,later⟩,slot⟩ := ok
    have := delayed_exact h.sound at_ found (by rw [h.headed.fixed,h.headed.base]; exact allowed) hm later slot
    rw [width_known h] at this
    exact ⟨a,rfl,⟨m,hm,library,later,slot⟩,this⟩

/-! ## What the code finds there -/

/-- Each relocation of a loaded section made a field, unless its type means nothing. -/
theorem relocated {p : Part} {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup}
    (hq : q ∈ p.section_.fixups.toList) {k : Reloc.Rule} (hk : Reloc.entry x.dialect x.job.target q.kind = .rule k)
    {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    ∃ f ∈ fs, f.offset = q.offset ∧ f.width = k.field.width ∧ p.rebase k t = .ok f.rebase ∧
      (x.rule p q k).apply ⟨x.job.base,p.address+q.offset⟩ t q.addend (Elf.number p.section_.data q.offset k.field.width) = .ok f.value := by
  rcases (fields_exact e).2 q hq with none | ⟨f,hf,ok⟩
  · unfold Plan.resolve at none
    simp only [hk,ht,Bind.bind,Except.bind] at none
    split at none
    · cases none
    · split at none
      · cases none
      · split at none <;> cases none
  · obtain ⟨k',t',old,hk',ht',offset,width,_,rfl,value,base⟩ := resolve_exact ok
    cases hk.symm.trans hk'
    cases ht.symm.trans ht'
    exact ⟨f,hf,offset,width,base,by rw [offset,width] at value; exact value⟩

/-- A call, jump or address relative to the instruction reaches S + A, unless it is a call that never runs.
`n` is the distance from the field to where the processor counts from. -/
theorem relative_exact {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false) (still : p.isSlots = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup} (hq : q ∈ p.section_.fixups.toList) {n : Nat}
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.relative n,.bytes 4 .signed⟩) (runs : x.idle p q = false)
    {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    ((at_+(p.address+q.offset)+n : Nat) : Int)+Reloc.extend 32 (value (Store.read mem (p.address+q.offset) 4)) =
      at_+t.rva+(Reloc.extend 32 (Elf.number p.section_.data q.offset 4)+q.addend) := by
  obtain ⟨f,hf,offset,width,base,ok⟩ := relocated e hq hk ht
  have fixed : f.rebase = none := by
    unfold Part.rebase at base
    split at base
    · exact (Except.ok.inj base).symm
    · exact (Except.ok.inj base).symm
  have value := h.values p hp own still fs e f hf fixed
  rw [offset,width] at value
  rw [rule_same (.inr runs)] at ok
  have reach := Reloc.relative_reaches ok
  have w : (Reloc.Field.bytes 4 .signed).width = 4 := rfl
  rw [w] at value reach
  rw [value]
  simp only at reach
  omega

/-- The same modulo 4 GiB, as addresses are on i386. This is also true of calls that never run. -/
theorem relative_wraps {o : Reloc.Fit} {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false) (still : p.isSlots = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup} (hq : q ∈ p.section_.fixups.toList) {n : Nat}
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.relative n,.bytes 4 o⟩)
    {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    (((at_+(p.address+q.offset)+n+value (Store.read mem (p.address+q.offset) 4) : Nat) : Int)-
      (at_+t.rva+(Reloc.extend 32 (Elf.number p.section_.data q.offset 4)+q.addend)))%2^32 = 0 := by
  obtain ⟨f,hf,offset,width,base,ok⟩ := relocated e hq hk ht
  obtain ⟨_,same⟩ := rule_fit (x := x) (p := p) (q := q) (n := n) (o := o)
  rw [same] at ok
  have fixed : f.rebase = none := by
    unfold Part.rebase at base
    split at base
    · exact (Except.ok.inj base).symm
    · exact (Except.ok.inj base).symm
  have value := h.values p hp own still fs e f hf fixed
  have w : (Reloc.Field.bytes 4 o).width = 4 := rfl
  rw [offset,width,w] at value
  obtain ⟨u,hu,⟨hr,_⟩,_⟩ := Reloc.Rule.apply_value ok (.inl (by simp))
  simp only [Reloc.Rule.value,Reloc.Formula.compute,Reloc.Field.read,Except.ok.injEq,w,show 8*4 = 32 from rfl] at hu
  simp only [Reloc.low] at hr
  rw [value]
  omega

/-- A field that is relative to the place or to a page does not depend on the base. -/
theorem steady_exact {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false) (still : p.isSlots = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup} (hq : q ∈ p.section_.fixups.toList) {k : Reloc.Rule}
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule k) (relative : k.formula ≠ .address)
    (plain : k ≠ ⟨.relative 4,.bytes 4 .signed⟩)
    {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    k.apply ⟨x.job.base,p.address+q.offset⟩ t q.addend (Elf.number p.section_.data q.offset k.field.width) =
      .ok (value (Store.read mem (p.address+q.offset) k.field.width)) := by
  obtain ⟨f,hf,offset,width,base,ok⟩ := relocated e hq hk ht
  have fixed : f.rebase = none := by
    unfold Part.rebase at base
    split at base
    · exact (Except.ok.inj base).symm
    · unfold Reloc.Rule.rebase at base
      rw [ite_eq_left (.inl relative)] at base
      exact (Except.ok.inj base).symm
  have value := h.values p hp own still fs e f hf fixed
  rw [offset,width] at value
  rw [value,← rule_same (x := x) (p := p) (q := q) (.inl plain),rule_width]; exact ok

/-- An ARM64 branch reaches S + A. -/
theorem branch_exact {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false) (still : p.isSlots = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup} (hq : q ∈ p.section_.fixups.toList) {k : Reloc.Field}
    (kind : k = .branch26 ∨ k = .branch19 ∨ k = .branch14)
    (hk : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.relative 0,k⟩)
    {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    ((at_+(p.address+q.offset) : Nat) : Int)+k.read (value (Store.read mem (p.address+q.offset) 4)) =
      at_+t.rva+(k.read (Elf.number p.section_.data q.offset 4)+q.addend) := by
  have ok := steady_exact h hp own still e hq hk (by simp) (by simp) ht
  have w : k.width = 4 := by rcases kind with rfl | rfl | rfl <;> rfl
  have reach := Reloc.branch_reaches kind ok
  rw [w] at reach
  simp only at reach
  omega

/-- ADRP with an ADD, a load or a store that refer to the same place form
its address, S + A. -/
theorem page_exact (h : Facts x b v r) {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat}
    (runs : Runs x mem at_ found) (whole : at_%4096 = 0)
    {p s : Part} (hp : p ∈ x.parts.toList) (hs : s ∈ x.parts.toList)
    (ownP : x.isTable p = false) (stillP : p.isSlots = false) (ownS : x.isTable s = false) (stillS : s.isSlots = false)
    {fs gs : List Plan.Field} (ep : x.fields p = .ok fs) (es : x.fields s = .ok gs)
    {q u : Fixup} (hq : q ∈ p.section_.fixups.toList) (hu : u ∈ s.section_.fixups.toList) {k : Reloc.Field}
    (kind : k = .add ∨ k = .access)
    (kq : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.page,.adr⟩)
    (ku : Reloc.entry x.dialect x.job.target u.kind = .rule ⟨.pageOffset,k⟩)
    {t : Reloc.Target} (tq : x.target p q = .ok (some t)) (tu : x.target s u = .ok (some t)) (moves : t.absolute = false)
    (same : Reloc.Field.read .adr (Elf.number p.section_.data q.offset 4)+q.addend =
      k.read (Elf.number s.section_.data u.offset 4)+u.addend) :
    ((at_+(p.address+q.offset) : Nat) : Int)/4096*4096+
        Reloc.Field.read .adr (value (Store.read mem (p.address+q.offset) 4))*4096+
        k.read (value (Store.read mem (s.address+u.offset) 4)) =
      at_+t.rva+(k.read (Elf.number s.section_.data u.offset 4)+u.addend) := by
  have high := steady_exact runs hp ownP stillP ep hq kq (by simp) (by simp) tq
  have part := steady_exact runs hs ownS stillS es hu ku (by simp) (by simp) tu
  have w : k.width = 4 := by rcases kind with rfl | rfl <;> rfl
  have base : x.job.base%4096 = 0 := by
    have := h.sound.placed.base.1
    rw [h.headed.base] at this
    omega
  rw [w] at part
  have pair := Reloc.page_pair kind base moves same high part
  simp only at pair
  have : (Reloc.Field.adr).width = 4 := rfl
  rw [this] at pair
  omega

/-- A pointer to a place in the image holds its address there: S + A at
the base that the image got. -/
theorem pointer_exact {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat} (h : Runs x mem at_ found)
    {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false) (still : p.isSlots = false)
    (loads : p.section_.discardable = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {q : Fixup} (hq : q ∈ p.section_.fixups.toList)
    {w : Nat} (hw : w = x.job.target.width) (hk : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.address,.bytes w .wrap⟩)
    {t : Reloc.Target} (ht : x.target p q = .ok (some t)) (moves : t.absolute = false) :
    ((value (Store.read mem (p.address+q.offset) w) : Int)-(at_+t.rva+
      (Reloc.extend (8*w) (Elf.number p.section_.data q.offset w)+q.addend)))%((2^(8*w) : Nat) : Int) = 0 := by
  have cases_ : w = 4 ∨ w = 8 := by rw [hw]; cases x.job.target <;> simp [Machine.width]
  obtain ⟨f,hf,offset,width,base,ok⟩ := relocated e hq hk ht
  rw [rule_same (.inl (by simp))] at ok
  have some_ : f.rebase.isSome = true := by
    rcases cases_ with rfl | rfl <;>
      (simp only [Part.rebase,loads,Reloc.Rule.rebase,moves] at base; rw [← Except.ok.inj base]; rfl)
  have value := h.pointers p hp own still fs e f hf some_
  have size : (Reloc.Field.bytes w .wrap).width = w := rfl
  rw [offset,width,size] at value
  obtain ⟨u,hu,⟨hr,_⟩,_⟩ := Reloc.Rule.apply_value ok (.inl (by simp))
  simp only [Reloc.Rule.value,Reloc.Formula.compute,Reloc.Field.read,Except.ok.injEq,size] at hu
  simp only [Reloc.low] at hr
  rcases cases_ with rfl | rfl <;> omega

/-- What a relocation refers to: a place in a section of the image, a plain
number, or zero for a weak name that nothing defines. -/
theorem target_exact (h : Facts x b v r) {p : Part} {q : Fixup} {t : Reloc.Target} (ht : x.target p q = .ok (some t)) :
    match x.resolved.definition p.piece.1 q.target with
    | none => t.absolute = true ∧ x.job.base+t.rva = 0
    | some d => ∃ o s, x.resolved.files[d.1]? = some (.object o) ∧ o.symbols[d.2]? = some s ∧
        ((s.location = .absolute ∧ t.absolute = true ∧ x.job.base+t.rva = s.value) ∨
          ∃ n, ∃ to ∈ x.parts.toList, s.location = .inside n ∧ to.piece = (d.1,n) ∧ t.absolute = false ∧
            t.rva = to.address+s.value) := by
  unfold Plan.target at ht
  split at ht
  · rename_i none; rw [none]; cases ht; exact ⟨rfl,by simp only; omega⟩
  · rename_i d some_; rw [some_]
    unfold Plan.locate at ht
    split at ht
    · rename_i o ho
      split at ht
      · cases ht
      · rename_i s hs
        refine ⟨o,s,ho,hs,?_⟩
        split at ht
        · rename_i l; cases ht; exact .inl ⟨l,rfl,by simp only; omega⟩
        · rename_i n l
          split at ht
          · cases ht
          · rename_i a ha
            cases ht
            obtain ⟨to,hto,piece,address⟩ := h.indexed _ _ ha
            exact .inr ⟨n,to,hto,l,piece,rfl,by simp [address]⟩
        · cases ht
    · cases ht

/-! ## Exports -/

/-- The address of a name is where the image has the section of the chosen definition. -/
theorem named_exact (h : Facts x b v r) {name : String} {a : Nat} (e : x.named name = some a) :
    ∃ d o s n, ∃ p ∈ x.parts.toList, x.resolved.named name = some d ∧ x.resolved.files[d.1]? = some (.object o) ∧
      o.symbols[d.2]? = some s ∧ s.location = .inside n ∧ p.piece = (d.1,n) ∧ a = p.address+s.value := by
  obtain ⟨⟨f,n,k⟩,hs,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨c,hc,e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  obtain ⟨⟨f',row⟩,hd,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨l,hl,hs⟩ := Option.bind_eq_some_iff.mp hs
  cases l with
  | «import» => cases hs
  | object o =>
    obtain ⟨s,ho,hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hp : s.location with
    | inside m =>
      rw [hp] at hs
      cases hs
      obtain ⟨p,hp',piece,address⟩ := h.indexed _ _ hc
      exact ⟨_,o,s,_,p,hp',hd,hl,ho,hp,piece,by rw [address]⟩
    | _ => rw [hp] at hs; cases hs

/-- `GetProcAddress` finds each name that is exported, at an entry for the
symbol that was asked for: its address, or the export of another DLL. With
`named_exact`, that is where the image has the symbol's definition. -/
theorem offer_exact (h : Facts x b v r) {e : Offered} (he : e ∈ x.job.exports.toList) (has : e.nameless = false) :
    ∃ targets names row place t, nameRow (names.map (·.1)) e.name names.length 0 names.length = some row ∧
      names[row]? = some (e.name,place) ∧ targets[place]? = some (some t) ∧
      Exported (v.mapped b) (v.directory 0) x.job.title v.exports.toList targets names ∧
      e.ordinal.getD 0 = (v.mapped b).number ((v.directory 0).1+16) 4+place ∧
      match e.forward with
      | some s => t = .forward s
      | none => ∃ a, x.named e.symbol = some a ∧ t = .address a := by
  have some_ : x.job.exports.isEmpty = false := by
    cases c : x.job.exports.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp c] at he; cases he
  have offers := h.exports
  simp only [Offers,some_,Bool.false_eq_true,ite_false] at offers
  obtain ⟨y,hy,ok⟩ := (mapM_mem offers.2).2 e he
  have sound := h.sound.exports
  simp only [Exports,offers.1] at sound
  obtain ⟨_,targets,names,table⟩ := sound
  obtain ⟨t,ht,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨row,place,search,at_,target,ordinal⟩ := export_exact table hy (s := e.name) (by simp [has])
  refine ⟨targets,names,row,place,t,search,at_,target,table,ordinal,?_⟩
  unfold Plan.aim at ht
  split at ht <;> rename_i hf
  · rw [hf]; exact (Except.ok.inj ht).symm
  · rw [hf]
    split at ht <;> rename_i hn
    · exact ⟨_,hn,(Except.ok.inj ht).symm⟩
    · cases ht

/-! ## Layout and tables -/

/-- Every section that belongs in the image has a place there. -/
theorem kept_exact (h : Facts x b v r) {y : Piece × Section} (hy : y ∈ livePieces x.job x.resolved) :
    ∃ p ∈ x.parts.toList, p.piece = y.1 ∧ sectionOf x.resolved y.1 = some p.section_ := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (h.kept y hy)
  obtain ⟨p,hp,piece,_⟩ := h.indexed _ _ ha
  exact ⟨p,hp,piece,piece ▸ (h.own p hp).1⟩

private theorem sorted_trans {j : Job} {p q s : Part} (a : Sorted j p q) (c : Sorted j q s) : Sorted j p s := by
  unfold Sorted at *
  rcases a with a | ⟨a,l⟩ <;> rcases c with c | ⟨c,m⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨a.trans c,Std.le_trans l m⟩

/-- Within an output section, an input section with a smaller `orderName`, which
mostly is its name, comes first. The C runtime finds its lists of functions by this, as `.CRT$XCA`,
`.CRT$XCU` and `.CRT$XCZ` end up in this order. -/
theorem order_exact (h : Facts x b v r) {p q : Part} (hp : p ∈ x.parts.toList) (hq : q ∈ x.parts.toList)
    (same : outputName x.job p.section_.name = outputName x.job q.section_.name)
    (less : orderName x.job p.section_ < orderName x.job q.section_) : p.address+p.section_.size ≤ q.address := by
  have group : p.group = q.group := by
    have a := h.names.2 p hp
    have c := h.names.2 q hq
    rw [same] at a
    obtain ⟨i,ha⟩ := Array.getElem?_eq_some_iff.mp a
    obtain ⟨j,hc⟩ := Array.getElem?_eq_some_iff.mp c
    have distinct := List.pairwise_iff_getElem.mp h.names.1
    rcases Nat.lt_trichotomy p.group q.group with lt | same | lt
    · exact absurd (ha.trans hc.symm) (distinct _ _ (by simpa using i) (by simpa using j) lt)
    · exact same
    · exact absurd (hc.trans ha.symm) (distinct _ _ (by simpa using j) (by simpa using i) lt)
  have both := List.pairwise_and_iff.mpr ⟨Ascending.pairwise (before := Sorted x.job) sorted_trans h.sorted,
    List.pairwise_map.mp (Layout.separate_apart h.apart).2⟩
  rcases pairwise_or both hp hq with rfl | ⟨_,a⟩ | ⟨a,_⟩
  · exact absurd less (Std.lt_irrefl (α := String))
  · exact a
  · rcases a with a | ⟨_,a⟩
    · omega
    · exact absurd less (Std.not_lt.mpr a)

/-- The unwinder finds the row that the inputs give for an address, and
its record is sound. -/
theorem unwind_exact (h : Facts x b v r) {rows : List Unwind} (e : x.rows = .ok rows) {u : Unwind} (hu : u ∈ rows)
    {pc : Nat} (low : u.start ≤ pc) (high : pc < u.stop) :
    lookup r.functions pc = some u ∧ ∃ frame, (v.memory b).frame u = .ok frame ∧
      Described (v.memory b) r.functions u frame := by
  have mem : u ∈ r.functions := by
    rw [← h.unwind]
    have := Except.ok.inj (e.symm.trans h.rows)
    exact Array.mem_toList_iff.mp (this ▸ hu)
  exact ⟨(lookup_exact h.runtime.frames.order).mpr ⟨mem,low,high⟩,h.runtime.frames.described u mem⟩

/-- If the load configuration of an i386 program names handlers, Windows
calls a function as one exactly if the inputs register it. -/
theorem handlers_exact (h : Facts x b v r) {hs : List Nat} (e : x.handlers = .ok hs) (some_ : hs ≠ [])
    {c : Config} (hc : r.config = some c) (names : c.handlers ≠ #[]) (f : Nat) :
    listed c.handlers f = true ↔ f ∈ hs := by
  obtain ⟨_,e',ok⟩ := h.handlers
  cases e.symm.trans e'
  have same := ((ok.resolve_left some_) c hc).resolve_left names
  rw [← same,Array.mem_toList_iff]
  cases d : (v.memory b).directory 10 with
  | none => rw [h.runtime.noConfig d] at hc; cases hc
  | some q =>
    obtain ⟨c',hc',facts⟩ := h.runtime.config q.1 q.2 d
    cases hc.symm.trans hc'
    exact (facts.accepts f).1

end PeLink.Link
