import MachoLinkImage
import MachoLinkImageTrieProofs

/-! What an accepted image means for a running program. `Loader` stands for
dyld: it picks the load address and says where other images' names are.
The results hold for every choice it can make. -/
namespace MachoLink
open CoreLink

/-- Memory by the addresses in the file, before the slide. -/
abbrev Memory := Nat → UInt8

/-- A little-endian number of `n` bytes in memory. -/
def Memory.read (m : Memory) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m a).toNat+256*Memory.read m (a+1) n

def Memory.store (m : Memory) (a value : Nat) : Memory := fun x =>
  if a ≤ x ∧ x < a+8 then UInt8.ofNat (value/256^(x-a)) else m x

/-- The segments as the kernel maps them, before dyld has done anything. -/
def View.mapped (b : ByteArray) (v : View) : Memory := fun a =>
  match v.position a 1 with
  | some p => b.get! p
  | none => 0

structure Loader where
  slide : Nat
  /-- The run-time address of a name, if some image has it. -/
  find : Origin → String → Option Nat
  /-- Pointer authentication of a value for the slot at an address. -/
  sign : Auth → Nat → Nat → Nat

/-- What dyld stores for a pointer. A name that is optional and missing
becomes null. A stage after the first leaves missing names alone. -/
def Loader.value (l : Loader) (p : Pointer) : Option Nat :=
  let signed := fun n => match p.auth with | some a => l.sign a p.address n | none => n
  match p.word with
  | .rebase t => some (signed (t+l.slide+2^56*p.high))
  | .bind o name addend _ => match l.find o name with
    | some a => some (signed (((a : Int)+addend)%2^64).toNat)
    | none => if p.stage.rank = 0 then some 0 else none

def Loader.put (l : Loader) (m : Memory) (p : Pointer) : Memory :=
  match l.value p with
  | some n => m.store p.address n
  | none => m

def Loader.fill (l : Loader) (m : Memory) (ps : List Pointer) : Memory := ps.foldl l.put m

def View.stage (v : View) (n : Nat) : List Pointer := v.pointers.toList.filter (·.stage.rank == n)

/-- Memory once the program runs and has made some calls through lazy
pointers. They can come in any order, and more than once. -/
def Loader.memory (l : Loader) (b : ByteArray) (v : View) (calls : List Pointer) : Memory :=
  l.fill (l.fill (l.fill (v.mapped b) (v.stage 0)) (v.stage 1)) calls

private theorem pow_split (n : Nat) (v : Nat) : (v%256)+256*(v/256%256^n) = v%256^(n+1) := by
  rw [Nat.pow_succ',Nat.mod_mul]

private theorem read_congr {m k : Memory} : ∀ {n a}, (∀ x, a ≤ x → x < a+n → m x = k x) → m.read a n = k.read a n
  | 0, _, _ => rfl
  | n+1, a, h => by
    simp only [Memory.read]
    rw [h a (by omega) (by omega),read_congr (n := n) fun x _ _ => h x (by omega) (by omega)]

private theorem read_part {m : Memory} {a v : Nat} : ∀ {n i}, i+n ≤ 8 →
    (m.store a v).read (a+i) n = v/256^i%256^n
  | 0, _, _ => by simp [Memory.read,Nat.mod_one]
  | n+1, i, h => by
    have rest := read_part (m := m) (a := a) (v := v) (n := n) (i := i+1) (by omega)
    simp only [Memory.read]
    rw [show a+i+1 = a+(i+1) by omega,rest]
    have here : (m.store a v (a+i)).toNat = v/256^i%256 := by
      simp only [Memory.store]
      rw [ite_eq_left ⟨by omega,by omega⟩,show a+i-a = i by omega]
      simp [UInt8.toNat_ofNat']
    rw [here,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    exact pow_split n _

theorem read_store (m : Memory) (a v : Nat) : (m.store a v).read a 8 = v%2^64 := by
  have := read_part (m := m) (a := a) (v := v) (n := 8) (i := 0) (by omega)
  simpa using this

/-- Pointers that are the same or have no byte in common. -/
def Apart8 (p q : Pointer) : Prop := p = q ∨ p.address+8 ≤ q.address ∨ q.address+8 ≤ p.address

theorem fill_outside {l : Loader} {ps : List Pointer} : ∀ {m : Memory} {x : Nat},
    (∀ p ∈ ps, l.value p ≠ none → x < p.address ∨ p.address+8 ≤ x) → l.fill m ps x = m x := by
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro m x h
    have rest := ih (m := l.put m p) (x := x) fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine rest.trans ?_
    unfold Loader.put
    cases e : l.value p with
    | none => rfl
    | some n =>
      have := h p List.mem_cons_self (by simp [e])
      simp only [Memory.store]
      rw [ite_eq_right (by omega)]

/-- However the pointers are ordered, each one ends up with its value. -/
theorem fill_inside {l : Loader} {ps : List Pointer} : ∀ {m : Memory} {p : Pointer} {n : Nat},
    (∀ q ∈ ps, Apart8 p q) → l.value p = some n → p ∈ ps → (l.fill m ps).read p.address 8 = n%2^64 := by
  induction ps with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons q ps ih =>
    intro m p n apart value mem
    by_cases later : p ∈ ps
    · exact ih (m := l.put m q)
        (fun r hr => apart r (List.mem_cons_of_mem _ hr)) value later
    · obtain rfl : p = q := (List.mem_cons.mp mem).resolve_right later
      have : (l.fill m (p :: ps)).read p.address 8 = (m.store p.address n).read p.address 8 := by
        apply read_congr
        intro x _ _
        have : m.store p.address n = l.put m p := by simp only [Loader.put,value]
        rw [this]
        show l.fill (l.put m p) ps x = _
        apply fill_outside
        intro r hr _
        rcases apart r (List.mem_cons_of_mem _ hr) with rfl | h
        · exact absurd hr later
        · omega
      rw [this,read_store]

private theorem clear_mem {ps : List Pointer} (h : ps.Pairwise Pointer.Clear) :
    ∀ p ∈ ps, ∀ q ∈ ps, p = q ∨ p.Clear q := by
  induction ps with
  | nil => simp
  | cons r ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact .inl rfl
    · exact .inr (head q hq')
    · exact .inr (Pointer.clear_symm (head p hp'))
    · exact ih tail p hp' q hq'

section
variable {b : ByteArray} {v : View} (h : Facts b v) (l : Loader)
include h

/-- Two different pointers share an address only at different stages. -/
theorem stages_apart {p q : Pointer} (hp : p ∈ v.pointers.toList) (hq : q ∈ v.pointers.toList)
    (same : p.stage.rank = q.stage.rank) : Apart8 p q := by
  rcases clear_mem h.once p hp q hq with e | e
  · exact .inl e
  · unfold Pointer.Clear at e
    unfold Apart8
    omega

/-- The calls so far go through lazy pointers of the image. -/
def Calls (v : View) (calls : List Pointer) : Prop := ∀ c ∈ calls, c ∈ v.pointers.toList ∧ c.stage.rank = 2

/-- **Each pointer holds the value that dyld must give it**, wherever the
image is loaded, unless a later stage gives the same place another one. -/
theorem pointer_exact {calls : List Pointer} (made : Calls v calls) {p : Pointer} {n : Nat}
    (mem : p ∈ v.pointers.toList) (value : l.value p = some n) (ran : p.stage.rank = 2 → p ∈ calls)
    (final : ∀ q ∈ v.pointers.toList, q.address = p.address → p.stage.rank < q.stage.rank →
      l.value q = none ∨ q.stage.rank = 2 ∧ q ∉ calls) :
    (l.memory b v calls).read p.address 8 = n%2^64 := by
  -- A later stage does not touch the pointer.
  have untouched : ∀ {ps : List Pointer} {m : Memory},
      (∀ q ∈ ps, q ∈ v.pointers.toList ∧ p.stage.rank < q.stage.rank ∧ (q.stage.rank = 2 → q ∈ calls)) →
      (l.fill m ps).read p.address 8 = m.read p.address 8 := by
    intro ps m all
    apply read_congr
    intro x _ _
    apply fill_outside
    intro q hq some_
    obtain ⟨hq,rank,called⟩ := all q hq
    rcases clear_mem h.once p mem q hq with rfl | e
    · omega
    · unfold Pointer.Clear at e
      by_cases same : q.address = p.address
      · rcases final q hq same rank with none | ⟨two,no⟩
        · exact absurd none some_
        · exact absurd (called two) no
      · omega
  have member : ∀ {k : Nat} {q : Pointer}, q ∈ v.stage k ↔ q ∈ v.pointers.toList ∧ q.stage.rank = k := by
    intro k q; simp [View.stage]
  have written : ∀ {k : Nat} {ps : List Pointer} {m : Memory}, p.stage.rank = k →
      (∀ q ∈ ps, q ∈ v.pointers.toList ∧ q.stage.rank = k) → p ∈ ps →
      (l.fill m ps).read p.address 8 = n%2^64 := fun rank all hp =>
    fill_inside (fun q hq => stages_apart h mem (all q hq).1 (by rw [rank,(all q hq).2])) value hp
  have call := fun q (hq : q ∈ calls) (low : p.stage.rank < 2) =>
    (⟨(made q hq).1,by rw [(made q hq).2]; exact low,fun _ => hq⟩ :
      q ∈ v.pointers.toList ∧ p.stage.rank < q.stage.rank ∧ (q.stage.rank = 2 → q ∈ calls))
  unfold Loader.memory
  have three : p.stage.rank = 0 ∨ p.stage.rank = 1 ∨ p.stage.rank = 2 := by
    cases p.stage <;> simp [Stage.rank]
  rcases three with rank | rank | rank
  · rw [untouched fun q hq => call q hq (by omega),untouched fun q hq => ?_]
    · exact written rank (fun q hq => member.mp hq) (member.mpr ⟨mem,rank⟩)
    · have := member.mp hq
      exact ⟨this.1,by omega,by omega⟩
  · rw [untouched fun q hq => call q hq (by omega)]
    exact written rank (fun q hq => member.mp hq) (member.mpr ⟨mem,rank⟩)
  · exact written rank made (ran rank)

omit h in
/-- **Every other byte stays as the file has it.** -/
theorem byte_exact {calls : List Pointer} (made : Calls v calls) {x : Nat}
    (out : ∀ p ∈ v.pointers.toList, x < p.address ∨ p.address+8 ≤ x) : l.memory b v calls x = v.mapped b x := by
  unfold Loader.memory
  have stage : ∀ k, ∀ p ∈ v.stage k, p ∈ v.pointers.toList := fun k p hp => (List.mem_filter.mp hp).1
  rw [fill_outside fun p hp _ => out p (made p hp).1,fill_outside fun p hp _ => out p (stage 1 p hp),
    fill_outside fun p hp _ => out p (stage 0 p hp)]

/-- An address belongs to one segment. -/
theorem segment_unique {s t : Segment} (hs : s ∈ v.segments.toList) (ht : t ∈ v.segments.toList) {a : Nat}
    (is : s.region.address ≤ a ∧ a < s.region.address+s.region.size)
    (it : t.region.address ≤ a ∧ a < t.region.address+t.region.size) : s = t := by
  have all := h.memory
  generalize v.segments.toList = l at all hs ht
  induction l with
  | nil => simp at hs
  | cons r l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp all
    rcases List.mem_cons.mp hs with rfl | hs' <;> rcases List.mem_cons.mp ht with rfl | ht'
    · rfl
    · have := head t ht'; unfold Apart at this; omega
    · have := head s hs'; unfold Apart at this; omega
    · exact ih tail hs' ht'

/-- What a segment says about one of its addresses is what the image says. -/
theorem position_exact {s : Segment} (hs : s ∈ v.segments.toList) {a : Nat}
    (is : s.region.address ≤ a ∧ a < s.region.address+s.region.size) :
    v.position a 1 = s.region.position a 1 := by
  unfold View.position
  cases e : v.segments.toList.findSome? fun s => s.region.position a 1 with
  | none => exact (List.findSome?_eq_none_iff.mp e s hs).symm
  | some p =>
    obtain ⟨t,ht,found⟩ := List.exists_of_findSome?_eq_some e
    have it : t.region.address ≤ a ∧ a < t.region.address+t.region.size := by
      unfold Region.position at found
      split at found
      · omega
      · simp at found
    rw [segment_unique h hs ht is it,found]

/-- A section with stored contents is in memory as the file has it. -/
theorem section_exact {i : OutputSection} (hi : i ∈ v.sections.toList) (stored : i.zero = false) {k : Nat}
    (hk : k < i.size) : v.mapped b (i.address+k) = b.get! (i.offset+k) := by
  obtain ⟨_,s,hs,_,within,rest⟩ := h.placed i hi
  rw [ite_eq_right (by simp [stored])] at rest
  rcases rest with none | ⟨at_,_⟩
  · omega
  · unfold Within at within
    unfold View.mapped
    rw [position_exact h hs (by omega)]
    unfold Region.position at at_ ⊢
    split at at_
    · simp only [Option.some.injEq] at at_
      rw [ite_eq_left (by omega)]
      simp only
      congr 1
      omega
    · simp at at_

/-- A zero-filled section is zero, even where the file stores its page. -/
theorem zero_exact {i : OutputSection} (hi : i ∈ v.sections.toList) (zero : i.zero = true) {k : Nat}
    (hk : k < i.size) : v.mapped b (i.address+k) = 0 := by
  obtain ⟨_,s,hs,_,within,rest⟩ := h.placed i hi
  rw [ite_eq_left zero] at rest
  obtain ⟨_,zeros⟩ := rest
  unfold Within at within
  unfold View.mapped
  rw [position_exact h hs (by omega)]
  unfold Region.position
  split
  · rename_i p e
    simp only [Option.ite_none_right_eq_some,Option.some.injEq] at e
    obtain ⟨inside,rfl⟩ := e
    simp only [MachoLink.zeros,List.all_eq_true,beq_iff_eq] at zeros
    exact zeros _ (List.mem_range'_1.mpr (by omega))
  · rfl

end

/-- Different names have different spellings. -/
theorem letters_exact {m n : List UInt8} (h : Image.letters m = Image.letters n) : m = n := by
  have small (l : List UInt8) : ∀ c ∈ l.map UInt8.toNat, c < 256 := by
    simp only [List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt
  have same := congrArg CoreLink.letters h
  rw [Image.letters,Image.letters,CoreLink.letters_exact (small m),CoreLink.letters_exact (small n)] at same
  exact (List.map_inj_right fun _ _ => UInt8.toNat_inj.mp).mp same

/-- Where the load commands say that the export trie is. -/
def Image.trie (b : ByteArray) : Result (Option Table) := (·.sources.exports) <$> Image.header b

/-- **dyld finds a name in the image if and only if the view exports it**,
and it finds what the view says. -/
theorem lookup_exact {b : ByteArray} {v : View} {t : Table} (read : Image.read b = .ok v)
    (trie : Image.trie b = .ok (some t)) (name : List UInt8) (e : Image.Terminal) :
    ⟨Image.letters name,e.target,e.weak⟩ ∈ v.exports ↔ Image.lookup b v.base t name = some e := by
  unfold Image.read Image.trie at *
  cases head : Image.header b with
  | error => simp [head,label,Except.mapError,bind,Except.bind] at read
  | ok d =>
    simp only [head,Functor.map,Except.map,Except.ok.injEq] at trie
    simp only [head,label,Except.mapError,bind,Except.bind,Image.tables,trie,Image.optional] at read
    split at read
    · simp at read
    · rename_i all found
      have found : Image.exports b d.view.base t = .ok all := by
        cases e : Image.exports b d.view.base t <;> simp_all
      have base : v.base = d.view.base ∧ v.exports = Image.listed all := by
        repeat' split at read
        all_goals first
          | contradiction
          | (simp only [pure,Except.pure,Except.ok.injEq] at read; subst read; exact ⟨rfl,rfl⟩)
      rw [base.1,base.2,← Image.exports_exact found]
      simp only [Image.listed,List.mem_toArray,List.mem_map]
      constructor
      · rintro ⟨⟨n,f⟩,mem,same⟩
        simp only [Export.mk.injEq] at same
        obtain ⟨one,two,three⟩ := same
        obtain rfl := letters_exact one
        obtain rfl : f = e := by cases f; cases e; simp_all
        exact mem
      · intro mem
        exact ⟨_,mem,rfl⟩

end MachoLink
