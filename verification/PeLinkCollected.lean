import PeLinkMeaning
import CoreLinkLoop
import CoreLinkFill

/-! What the claim reads as the resources of one object, `Link.resourcesIn`, in terms of the bytes of its sections. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink Std PeLink.Link Relr

namespace Collected

/-- The sections with resources, and their numbers, in the order in which they make one directory. -/
def parts (o : ObjectFile) : List (Section × Nat) :=
  (o.sections.toList.zipIdx.filter fun p => (p.1.name == ".rsrc" || p.1.name.startsWith ".rsrc$") && p.1.size != 0).mergeSort fun p q =>
    decide (p.1.name < q.1.name) || p.1.name == q.1.name && decide (p.2 ≤ q.2)

/-- The bytes of a section in memory, before relocations. -/
def filled (s : Section) : ByteArray := s.data ++ (⟨Array.replicate (s.size-s.data.size) 0⟩ : ByteArray)

/-- Whether byte `i` is in the field of a relocation. -/
def Under (q : Fixup) (i : Nat) : Prop := q.offset ≤ i ∧ i < q.offset+4

/-- What the reader owes: a section has no more bytes than its size, and its relocations are for separate fields inside it. -/
structure Usual (s : Section) : Prop where
  size : s.data.size ≤ s.size
  inside : ∀ q ∈ s.fixups.toList, q.offset+4 ≤ s.size
  apart : s.fixups.toList.Pairwise fun q r => q.offset+4 ≤ r.offset ∨ r.offset+4 ≤ q.offset

/-- What the field of `q` becomes, if the sections start at `starts`. -/
def Leads (l : Link) (o : ObjectFile) (starts : HashMap Nat Nat) (s : Section) (d : ByteArray) (q : Fixup) : Prop :=
  l.rule? q = .ok none ∨ ∃ (t : Symbol) (k a : Nat), o.symbols[q.target]? = some t ∧ t.location = .inside k ∧ starts[k]? = some a ∧
    Elf.number d q.offset 4 = ((a+t.value+Elf.number (filled s) q.offset 4 : Int)+q.addend)%2^32

/-- The bytes `d` of section `s` once the relocations `qs` are done. -/
structure Done (l : Link) (o : ObjectFile) (starts : HashMap Nat Nat) (s : Section) (qs : List Fixup) (d : ByteArray) : Prop where
  size : d.size = s.size
  still : ∀ i, (∀ q ∈ qs, ¬Under q i) → d.data[i]? = (filled s).data[i]?
  fields : ∀ q ∈ qs, Leads l o starts s d q

theorem filled_size {s : Section} (h : s.data.size ≤ s.size) : (filled s).size = s.size := by
  unfold filled
  rw [ByteArray.size_append]
  show s.data.size+(Array.replicate (s.size-s.data.size) (0:UInt8)).size = _
  rw [Array.size_replicate]; omega

theorem filled_byte {s : Section} {x : Nat} (lt : x < s.data.size) : Elf.bytes (filled s) x = (s.data.data[x]'lt).toNat := by
  have big : x < (filled s).size := by unfold filled; rw [ByteArray.size_append]; omega
  have e : (filled s).data[x]? = some (s.data.data[x]'lt) := by
    unfold filled
    rw [ByteArray.data_append,Array.getElem?_append_left lt]; exact Array.getElem?_eq_getElem lt
  unfold Elf.bytes
  simp only [big,dite_true]
  rw [Array.getElem?_eq_getElem (show x < (filled s).data.size from big)] at e
  exact congrArg UInt8.toNat (Option.some.inj e)

/-- Bytes put into the middle of others. -/
theorem spliced {b d : ByteArray} {p : Nat} (fits : p+d.size ≤ b.size) :
    (b.extract 0 p ++ d ++ b.extract (p+d.size) b.size).size = b.size ∧
    ∀ i, (b.extract 0 p ++ d ++ b.extract (p+d.size) b.size).data[i]? = if p ≤ i ∧ i < p+d.size then d.data[i-p]? else b.data[i]? := by
  have head : (b.extract 0 p).size = p := by simp only [ByteArray.size_extract]; omega
  refine ⟨by simp only [ByteArray.size_append,ByteArray.size_extract]; omega,fun i => ?_⟩
  have sa : (b.data.extract 0 p).size = p := by rw [← ByteArray.data_extract]; exact head
  have sd : d.data.size = d.size := rfl
  have sb : b.data.size = b.size := rfl
  simp only [ByteArray.data_append,ByteArray.data_extract,Array.getElem?_append,Array.size_append,sa,sd]
  by_cases low : i < p
  · rw [ite_eq_left (by omega),ite_eq_left low,ite_eq_right (by omega),Array.getElem?_extract,ite_eq_left (by omega)]
    simp
  · by_cases mid : i < p+d.size
    · rw [ite_eq_left mid,ite_eq_right low,ite_eq_left (by omega)]
    · rw [ite_eq_right mid,ite_eq_right (by omega),Array.getElem?_extract]
      by_cases h : i < b.size
      · rw [ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right (by omega)]; exact (Array.getElem?_eq_none (by omega)).symm

theorem four (v : Nat) : le 4 v = ⟨#[v.toUInt8,(v/256).toUInt8,(v/256/256).toUInt8,(v/256/256/256).toUInt8]⟩ := by
  simp [le,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
  rfl

theorem four_size (v : Nat) : (le 4 v).size = 4 := by rw [four]; rfl

/-- The number that four bytes hold which stand at `p`. -/
theorem four_number {b : ByteArray} {p v : Nat} (h : ∀ i, p ≤ i → i < p+4 → b.data[i]? = (le 4 v).data[i-p]?) : Elf.number b p 4 = v%2^32 := by
  have all : ∀ {n p : Nat} {v : Nat}, (∀ i < n, Elf.bytes b (p+i) = v/256^i%256) → Elf.number b p n = v%256^n := by
    intro n
    induction n with
    | zero => intro p v _; simp [Elf.number,Store.read,Relr.value,Nat.mod_one]
    | succ n ih =>
      intro p v h
      have step : Elf.number b p (n+1) = Elf.bytes b p+256*Elf.number b (p+1) n := by
        simp [Elf.number,Store.read,List.range_succ_eq_map,Relr.value,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
      have first := h 0 (by omega)
      rw [step,ih (p := p+1) (v := v/256) (fun i lt => by
        rw [Nat.add_assoc,Nat.add_comm 1 i,h (i+1) (by omega),Nat.pow_succ,Nat.mul_comm,Nat.div_div_eq_div_mul])]
      simp only [Nat.add_zero,Nat.pow_zero,Nat.div_one] at first
      rw [first,Nat.pow_succ,Nat.mul_comm (256^n),Nat.mod_mul]
  refine all fun i lt => ?_
  have at_ := h (p+i) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left,four] at at_
  have byte : ∀ c : UInt8, b.data[p+i]? = some c → Elf.bytes b (p+i) = c.toNat := by
    intro c hc
    obtain ⟨lt,e⟩ := Array.getElem?_eq_some_iff.mp hc
    unfold Elf.bytes
    have : p+i < b.size := lt
    simp only [this,dite_true]
    rw [← e]; rfl
  match i, lt with
  | 0, _ => rw [byte _ at_]; simp
  | 1, _ => rw [byte _ at_]; simp
  | 2, _ => rw [byte _ at_]; simp [Nat.div_div_eq_div_mul]
  | 3, _ => rw [byte _ at_]; simp [Nat.div_div_eq_div_mul]

/-- **The first loop**: each section gets a place of its own. -/
theorem places {ps : List (Section × Nat)} {out : HashMap Nat Nat × Nat}
    (run : forIn (m := Result) ps ((∅,0) : HashMap Nat Nat × Nat) (fun x r =>
      pure (.yield (r.fst.insert x.snd (up 8 r.snd),up 8 r.snd+x.fst.size))) = .ok out) (apart : (ps.map (·.2)).Nodup) :
    (∀ p ∈ ps, ∃ a, out.fst[p.2]? = some a ∧ a+p.1.size ≤ out.snd) ∧
    ps.Pairwise (fun p q => ∀ a b, out.fst[p.2]? = some a → out.fst[q.2]? = some b → a+p.1.size ≤ b) ∧
    (∀ k a, out.fst[k]? = some a → ∃ p ∈ ps, p.2 = k) ∧ (ps = [] → out.snd = 0) ∧ ∀ p ∈ ps.head?, out.fst[p.2]? = some 0 := by
  refine loop_ok (P := fun pre out => (∀ p ∈ pre, ∃ a, out.fst[p.2]? = some a ∧ a+p.1.size ≤ out.snd) ∧
    pre.Pairwise (fun p q => ∀ a b, out.fst[p.2]? = some a → out.fst[q.2]? = some b → a+p.1.size ≤ b) ∧
    (∀ k a, out.fst[k]? = some a → ∃ p ∈ pre, p.2 = k) ∧ (pre = [] → out.snd = 0) ∧ ∀ p ∈ pre.head?, out.fst[p.2]? = some 0) run ⟨by simp,.nil,by simp,fun _ => rfl,by simp⟩ ?_
  rintro pre x post ⟨starts,size⟩ s eq ⟨each,order,only,none_,first⟩ turn
  cases turn
  refine ⟨_,rfl,?_⟩
  have fresh : ∀ p ∈ pre, p.2 ≠ x.2 := by
    rw [eq,List.map_append,List.map_cons,List.nodup_append] at apart
    exact fun p mem => apart.2.2 _ (List.mem_map_of_mem mem) _ (List.mem_cons_self ..)
  have grows : size ≤ up 8 size := by unfold up; omega
  have old : ∀ p ∈ pre, (starts.insert x.2 (up 8 size))[p.2]? = starts[p.2]? := fun p mem => by
    rw [HashMap.getElem?_insert]; simp [Ne.symm (fresh p mem)]
  have new : (starts.insert x.2 (up 8 size))[x.2]? = some (up 8 size) := by simp
  dsimp only at each order only none_ first ⊢
  refine ⟨fun p mem => ?_,?_,fun k a h => ?_,by simp,fun p mem => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a,ha,le⟩ := each p mem
      exact ⟨a,(old p mem).trans ha,by omega⟩
    · rw [List.mem_singleton] at mem; subst mem
      exact ⟨_,new,Nat.le_refl _⟩
  · refine List.pairwise_append.mpr ⟨order.imp_of_mem fun mp mq h a b ha hb => ?_,List.pairwise_singleton ..,fun p mp q mq a b ha hb => ?_⟩
    · rw [old _ mp] at ha; rw [old _ mq] at hb; exact h a b ha hb
    · rw [List.mem_singleton] at mq; subst mq
      rw [old _ mp] at ha; rw [new] at hb; cases hb
      obtain ⟨a',ha',le⟩ := each p mp
      rw [ha] at ha'; cases ha'; omega
  · by_cases e : x.2 = k
    · exact ⟨x,by simp,e⟩
    · rw [HashMap.getElem?_insert] at h
      simp only [beq_iff_eq,e,ite_false] at h
      obtain ⟨p,mem,e⟩ := only k a h
      exact ⟨p,List.mem_append_left _ mem,e⟩
  · cases pre with
    | nil =>
      obtain rfl : x = p := by simpa using mem
      rw [new,none_ rfl]; rfl
    | cons y pre =>
      obtain rfl : y = p := by simpa using mem
      rw [old _ (List.mem_cons_self ..)]
      exact first _ rfl

/-- One turn of the inner loop: relocation `q` in the bytes `d`. -/
theorem relocated {l : Link} {o : ObjectFile} {starts : HashMap Nat Nat} {s : Section} (usual : Usual s) {pre post : List Fixup} {q : Fixup} {d : ByteArray} {v : Nat}
    (eq : s.fixups.toList = pre ++ q :: post) (h : Done l o starts s pre d) (new : ∀ {c : ByteArray}, Elf.number c q.offset 4 = v%2^32 → Leads l o starts s c q) :
    Done l o starts s (pre ++ [q]) (d.extract 0 q.offset ++ le 4 v ++ d.extract (q.offset+4) d.size) := by
  have room : q.offset+4 ≤ d.size := by rw [h.size]; exact usual.inside q (by simp [eq])
  have sp := spliced (b := d) (d := le 4 v) (p := q.offset) (by rw [four_size]; exact room)
  rw [four_size] at sp
  obtain ⟨size,bytes⟩ := sp
  refine ⟨size.trans h.size,fun i out => ?_,fun r mem => ?_⟩
  · rw [bytes i,ite_eq_right (show ¬(q.offset ≤ i ∧ i < q.offset+4) from out q (by simp))]
    exact h.still i fun q mem => out q (by simp [mem])
  · rcases List.mem_append.mp mem with mem | mem
    · have far : r.offset+4 ≤ q.offset ∨ q.offset+4 ≤ r.offset := by
        have := usual.apart
        rw [eq] at this
        exact (List.pairwise_append.mp this).2.2 r mem q (by simp)
      refine (h.fields r mem).imp id fun ⟨t,k,a,ht,loc,at_,is⟩ => ⟨t,k,a,ht,loc,at_,?_⟩
      rw [← is]
      refine congrArg _ (Patch.number_same fun i low high => ?_)
      rw [bytes i,ite_eq_right (by omega)]
    · rw [List.mem_singleton] at mem; subst mem
      refine new (four_number fun i low high => ?_)
      rw [bytes i,ite_eq_left ⟨low,high⟩]

/-- Section `p` stands at its place in the bytes `b`, relocated. -/
def Stands (l : Link) (o : ObjectFile) (starts : HashMap Nat Nat) (b : ByteArray) (p : Section × Nat) : Prop :=
  ∃ d, Done l o starts p.1 p.1.fixups.toList d ∧ ∀ a, starts[p.2]? = some a → ∀ i < p.1.size, b.data[a+i]? = d.data[i]?

/-- What the claim reads the resources of an object from. -/
structure Memory (l : Link) (o : ObjectFile) (starts : HashMap Nat Nat) (m : PeLink.Memory) : Prop where
  whole : m.regions = #[⟨"",0,m.size,0,m.size,true,false,false⟩]
  size : m.bytes.size = m.size
  each : ∀ p ∈ parts o, ∃ a, starts[p.2]? = some a ∧ a+p.1.size ≤ m.size
  stands : ∀ p ∈ parts o, Stands l o starts m.bytes p
  only : ∀ (k a : Nat), starts[k]? = some a → ∃ p ∈ parts o, p.2 = k
  /-- The tree is in the first section. -/
  first : ∀ p ∈ (parts o).head?, starts[p.2]? = some 0

theorem parts_apart (o : ObjectFile) : ((parts o).map (·.2)).Nodup := by
  have : ((o.sections.toList.zipIdx).map (·.2)).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
  exact ((List.mergeSort_perm ..).map _).nodup_iff.mpr (this.sublist (List.filter_sublist.map _))

/-- **What the claim reads** is the sections at places of their own, with their relocations done. -/
theorem collected {l : Link} {o : ObjectFile} {rs : List Stocked} (run : l.resourcesIn o = .ok rs) (usual : ∀ p ∈ parts o, Usual p.1) :
    rs = [] ∧ parts o = [] ∨ ∃ starts m t, Memory l o starts m ∧ m.checkResourcesAt 0 m.size = .ok t ∧ m.stock t = .ok rs := by
  unfold Link.resourcesIn at run
  simp only [] at run
  change (if (parts o).isEmpty = true then _ else _) = _ at run
  split at run
  · rename_i none_
    cases run
    exact .inl ⟨rfl,List.isEmpty_iff.mp none_⟩
  right
  obtain ⟨⟨starts,size⟩,one,run⟩ := bind_ok.mp run
  obtain ⟨each,order,only,_,first⟩ := places one (parts_apart o)
  obtain ⟨bytes,two,run⟩ := bind_ok.mp run
  obtain ⟨t,check,run⟩ := bind_ok.mp run
  dsimp only at each order only first two
  have main : bytes.size = size ∧ ∀ p ∈ parts o, Stands l o starts bytes p := by
    refine loop_ok (P := fun pre b => b.size = size ∧ ∀ p ∈ pre, Stands l o starts b p) two ⟨?_,by simp⟩ ?_
    · rw [ByteArray.size_append]
      show 0+(Array.replicate (size-0) (0:UInt8)).size = _
      rw [Array.size_replicate]; omega
    rintro pre x post b s eq ⟨sized,done_⟩ turn
    have mx : x ∈ parts o := by show x ∈ _; rw [show parts o = _ from eq]; simp
    have ux := usual x mx
    obtain ⟨d,inner,turn⟩ := bind_ok.mp turn
    cases turn
    refine ⟨_,rfl,?_⟩
    rw [← Array.forIn_toList] at inner
    have dn : Done l o starts x.1 x.1.fixups.toList d := by
      refine loop_ok (P := Done l o starts x.1) inner ⟨filled_size ux.size,fun _ _ => rfl,by simp⟩ ?_
      intro before q after d s eq h turn
      obtain ⟨rule,hr,turn⟩ := bind_ok.mp turn
      cases rule with
      | none =>
        cases turn
        refine ⟨_,rfl,h.size,fun i out => h.still i fun q mem => out q (by simp [mem]),fun r mem => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact h.fields r mem
        · rw [List.mem_singleton] at mem; subst mem; exact .inl hr
      | some rule =>
        obtain ⟨_,_,turn⟩ := bind_ok.mp turn
        split at turn
        · rename_i t ht
          split at turn
          · rename_i to_ hto
            cases turn
            refine ⟨_,rfl,relocated ux eq h fun {c} hc => ?_⟩
            split at hto
            · rename_i k loc
              refine .inr ⟨t,k,to_,ht,loc,hto,?_⟩
              have same : Elf.number d q.offset 4 = Elf.number (filled x.1) q.offset 4 := by
                refine Patch.number_same fun i low high => h.still i fun r mem under => ?_
                have := ux.apart
                rw [eq] at this
                have := (List.pairwise_append.mp this).2.2 r mem q (by simp)
                unfold Under at under
                omega
              rw [hc,← same]
              omega
            · cases hto
          · cases turn
        · cases turn
    obtain ⟨a,ha,room⟩ := each x mx
    have start : starts.getD x.2 0 = a := by rw [HashMap.getD_eq_getD_getElem?,ha]; rfl
    rw [start]
    have sp := spliced (b := b) (d := d) (p := a) (by rw [dn.size,sized]; exact room)
    rw [dn.size,sized] at sp
    refine ⟨sp.1,fun p mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨d',dn',at_⟩ := done_ p mem
      refine ⟨d',dn',fun a' ha' i lt => ?_⟩
      have before : a'+p.1.size ≤ a := by
        have this : (parts o).Pairwise fun p q => ∀ a b, starts[p.2]? = some a → starts[q.2]? = some b → a+p.1.size ≤ b := order
        rw [show parts o = _ from eq] at this
        exact (List.pairwise_append.mp this).2.2 p mem x (by simp) a' a ha' ha
      rw [sp.2,ite_eq_right (by omega)]
      exact at_ a' ha' i lt
    · rw [List.mem_singleton] at mem; subst mem
      refine ⟨d,dn,fun a' ha' i lt => ?_⟩
      rw [ha] at ha'; cases ha'
      rw [sp.2,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact ⟨starts,⟨bytes,l.options.machine,0,size,#[⟨"",0,size,0,size,true,false,false⟩],#[],false,{}⟩,t,⟨rfl,main.1,each,main.2,only,first⟩,check,run⟩

/-- The memory is one region with the bytes. -/
theorem Memory.number {l : Link} {o : ObjectFile} {starts : HashMap Nat Nat} {m : PeLink.Memory} (h : Memory l o starts m) :
    ∀ {n a : Nat}, a+n ≤ m.size → m.number a n = .ok (Elf.number m.bytes a n) := by
  have byte : ∀ {a : Nat}, a < m.size → m.byte a = some (Elf.bytes m.bytes a) := by
    intro a lt
    have region : m.region? a 1 = some ⟨"",0,m.size,0,m.size,true,false,false⟩ := by
      unfold PeLink.Memory.region?
      rw [h.whole]
      simp; omega
    unfold PeLink.Memory.byte Elf.bytes
    have lt' : a < m.bytes.size := by rw [h.size]; exact lt
    rw [region]
    simp only [Option.map_some,Nat.sub_zero,Nat.zero_add,lt,ite_true,lt',dite_true]
    congr 2
    exact getElem!_pos m.bytes.data a lt'
  have all : ∀ {n a : Nat}, a+n ≤ m.size → m.number? a n = some (Elf.number m.bytes a n) := by
    intro n
    induction n with
    | zero => intro a _; simp [PeLink.Memory.number?,Elf.number,Store.read,Relr.value]
    | succ n ih =>
      intro a room
      have step : Elf.number m.bytes a (n+1) = Elf.bytes m.bytes a+256*Elf.number m.bytes (a+1) n := by
        simp [Elf.number,Store.read,List.range_succ_eq_map,Relr.value,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
      simp [PeLink.Memory.number?,byte (show a < m.size by omega),ih (a := a+1) (by omega),step]
  intro n a room
  unfold PeLink.Memory.number
  rw [all room]

/-- **The field of a relocation** has the address of what it leads to: the place of the section that has the symbol, and the offset there. -/
theorem Memory.field {l : Link} {o : ObjectFile} {starts : HashMap Nat Nat} {m : PeLink.Memory} (h : Memory l o starts m) {p : Section × Nat} (mem : p ∈ parts o)
    (usual : Usual p.1) {q : Fixup} (hq : q ∈ p.1.fixups.toList) (acts : l.rule? q ≠ .ok none) :
    ∃ (a b k : Nat) (t : Symbol), starts[p.2]? = some a ∧ o.symbols[q.target]? = some t ∧ t.location = .inside k ∧ starts[k]? = some b ∧
      m.number (a+q.offset) 4 = .ok (((b+t.value+Elf.number (filled p.1) q.offset 4 : Int)+q.addend)%2^32).toNat := by
  obtain ⟨a,ha,room⟩ := h.each p mem
  obtain ⟨d,dn,at_⟩ := h.stands p mem
  have inside := usual.inside q hq
  rcases dn.fields q hq with no | ⟨t,k,b,ht,loc,hb,is⟩
  · exact absurd no acts
  refine ⟨a,b,k,t,ha,ht,loc,hb,?_⟩
  rw [h.number (by omega),← is]
  congr 1
  have moved : ∀ {n x : Nat}, x+n ≤ p.1.size → Elf.number m.bytes (a+x) n = Elf.number d x n := by
    intro n x room'
    unfold Elf.number Store.read
    congr 1
    refine List.map_congr_left fun i mem => ?_
    have := List.mem_range.mp mem
    have e := at_ a ha (x+i) (by omega)
    unfold Elf.bytes
    have ld : x+i < d.size := by rw [dn.size]; omega
    have lm : a+x+i < m.bytes.size := by rw [h.size]; omega
    simp only [ld,lm,dite_true]
    rw [← Nat.add_assoc,Array.getElem?_eq_getElem (show a+x+i < m.bytes.data.size from lm),Array.getElem?_eq_getElem (show x+i < d.data.size from ld)] at e
    exact congrArg UInt8.toNat (Option.some.inj e)
  rw [moved inside]; simp

/-- **Bytes that no relocation changes** are those of the section. -/
theorem Memory.taken {l : Link} {o : ObjectFile} {starts : HashMap Nat Nat} {m : PeLink.Memory} (h : Memory l o starts m) {p : Section × Nat} (mem : p ∈ parts o) {b x n : Nat}
    (hb : starts[p.2]? = some b) (room : x+n ≤ p.1.size) (free : ∀ q ∈ p.1.fixups.toList, ∀ i < n, ¬Under q (x+i)) (usual : Usual p.1) :
    (List.range n).mapM (fun i => m.number (b+x+i) 1) = .ok ((List.range n).map fun i => Elf.bytes (filled p.1) (x+i)) := by
  obtain ⟨a,ha,inside⟩ := h.each p mem
  rw [hb] at ha; cases ha
  obtain ⟨d,dn,at_⟩ := h.stands p mem
  have one : ∀ i ∈ List.range n, m.number (b+x+i) 1 = .ok (Elf.bytes (filled p.1) (x+i)) := by
    intro i hi
    have hi := List.mem_range.mp hi
    rw [h.number (by omega)]
    have e := (at_ b hb (x+i) (by omega)).trans (dn.still (x+i) fun q mem => free q mem i hi)
    have lf : x+i < (filled p.1).size := by rw [filled_size usual.size]; omega
    have lm : b+x+i < m.bytes.size := by rw [h.size]; omega
    rw [← Nat.add_assoc,Array.getElem?_eq_getElem (show b+x+i < m.bytes.data.size from lm),Array.getElem?_eq_getElem (show x+i < (filled p.1).data.size from lf)] at e
    simp only [Elf.number,Store.read,List.range_one,List.map_cons,List.map_nil,Relr.value,Nat.add_zero,Nat.mul_zero]
    unfold Elf.bytes
    simp only [lf,lm,dite_true]
    exact congrArg (Except.ok ·.toNat) (Option.some.inj e)
  generalize List.range n = is at one
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.mapM_cons,one i (by simp),ih fun j mem => one j (by simp [mem])]; rfl

/-- **The data of a resource** are the bytes of the section with the symbol that its entry leads to. `q` is the relocation of that entry, in the tree `p`,
and `s` is the section. -/
theorem Memory.data {l : Link} {o : ObjectFile} {starts : HashMap Nat Nat} {m : PeLink.Memory} (h : Memory l o starts m) (small : m.size < 2^32) {p : Section × Nat}
    (tree : p ∈ (parts o).head?) (usual : Usual p.1) {q : Fixup} (hq : q ∈ p.1.fixups.toList) (acts : l.rule? q ≠ .ok none) (plain : q.addend = 0)
    {t : Symbol} {s : Section} {k : Nat} (ht : o.symbols[q.target]? = some t) (loc : t.location = .inside k) (mem : (s,k) ∈ parts o) (usual' : Usual s) {address n : Nat}
    (leads : m.number q.offset 4 = .ok address) (room : t.value+Elf.number (filled p.1) q.offset 4+n ≤ s.size)
    (free : ∀ r ∈ s.fixups.toList, ∀ i < n, ¬Under r (t.value+Elf.number (filled p.1) q.offset 4+i)) :
    (List.range n).mapM (fun i => m.number (address+i) 1) =
      .ok ((List.range n).map fun i => Elf.bytes (filled s) (t.value+Elf.number (filled p.1) q.offset 4+i)) := by
  have hp := List.mem_of_mem_head? tree
  obtain ⟨a,b,k',t',ha,ht',loc',hb,is⟩ := h.field hp usual hq acts
  rw [h.first p tree] at ha; cases ha
  rw [ht] at ht'; cases ht'
  rw [loc] at loc'; cases loc'
  rw [Nat.zero_add,leads] at is
  obtain ⟨_,hb',inside⟩ := h.each _ mem
  rw [hb] at hb'; cases hb'
  dsimp only at inside
  have is : address = b+(t.value+Elf.number (filled p.1) q.offset 4) := by
    have := Except.ok.inj is
    rw [plain] at this
    omega
  subst is
  exact h.taken mem hb room free usual'

#print axioms collected
#print axioms Memory.data
#print axioms Memory.field
#print axioms Memory.taken
end Collected
end PeLink.Meaning
