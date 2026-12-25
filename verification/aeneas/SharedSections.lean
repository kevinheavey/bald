import BinDelivers
import NumberedRows
import LinkReferencePartSites

/-! Who shares an output section. GNU ld and Bald count the flags of inputs that the reference leaves out, such as the
empty sections of an assembler. `Separate` says that these add no permission, and that no section is writable and
executable. So `Delivered` follows without another assumption. -/
open LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open LinkReference.Equivalence (Contents Contribution Contributes Separate)
namespace BaldStage
variable {σ : Type} [bald_output_apply_types.Foreign σ] {x : Settings} {d : Demand} {raw : List ByteArray} {m : Match}
  {opt : LinkOptions} {i j : Input} {ps : List Part}

/-- The part is this section of an input. -/
structure SectionOf (x : Contribution) (p : Part) : Prop where
  called : x.name = p.name
  flags : x.header.flags = p.flags
  size : x.header.size = p.size
  zero : (x.header.kind == 8) = p.zeroFill

/-- Both inputs select the same files. -/
theorem contributes_same (one : SameFiles x d raw m i) (two : SameFiles x d raw m j) {files : List ByteArray} {c : Contribution}
    (h : Contributes files i c) : Contributes files j c := by
  obtain ⟨k,b,f,t,at_,rest⟩ := h
  exact ⟨k,b,f,t,(two.selected k).mpr ((one.selected k).mp at_),rest⟩

theorem separate_same (one : SameFiles x d raw m i) (two : SameFiles x d raw m j) {files : List ByteArray} {gc : Bool}
    (h : Separate gc files i) : Separate gc files j where
  access a b ha hb := h.access a b (contributes_same two one ha) (contributes_same two one hb)
  threads a b ha hb := h.threads a b (contributes_same two one ha) (contributes_same two one hb)
  commons a ha := h.commons a (contributes_same two one ha)
  spare a b ha hb := h.spare a b (contributes_same two one ha) (contributes_same two one hb)
  routines a ha := h.routines a (contributes_same two one ha)
  traces a ha := h.traces a (contributes_same two one ha)
  arrays a ha := h.arrays a (contributes_same two one ha)

/-- The condition of the claim holds for the inputs with any choice of names. -/
theorem Understood.separate {s : Stages σ} {files args xs p} (u : Understood s files args d xs raw m p)
    (same : SameFiles p.settings d raw m i) : ∃ fs, Contents d fs ∧ Separate d.request.gc fs i := by
  obtain ⟨j,ps,decoded⟩ := u.readable
  have there := u.extracted j ps decoded
  obtain ⟨ms,a,members,read⟩ := decoded.read
  refine ⟨_,⟨ms,members,rfl⟩,separate_same there same ?_⟩
  cases u.asks with
  | intro _ _ _ _ _ _ _ _ _ _ _ _ conds => exact (conds ms j ps a members read).2.1

private theorem table_facts {idx b mode f md} (ok : metadata idx b mode f = .ok md) :
    f.sections[Relr.Elf.Objects.sectionNames b]? = some md.strings ∧ md.object.fileSlot = some idx := by
  unfold metadata at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  simp only [Bool.false_eq_true,ite_false] at ok
  obtain ⟨n,table,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  unfold catalogue declarationTable at table
  split at table
  case h_2 => cases table
  rename_i strings found
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  obtain ⟨_,_,table⟩ := bind_read table
  cases table
  exact ⟨found,rfl⟩

/-- A part of a file has the flags, the size and the name of its section. -/
private theorem part_named {idx b mode f md s p} (known : Targets.Static mode) (ok : readPart idx b mode f md s = .ok (some (p,[]))) :
    s.flags &&& 2 ≠ 0 ∧ p.block.object = md.object ∧ p.flags = s.flags ∧ p.size = s.size ∧ (s.kind == 8) = p.zeroFill ∧
      ((p.note = true → LinkNote.family p.name = true) ∧ p.flags &&& 0x80000000 = 0) ∧
      Relr.Elf.Objects.nameAt b md.strings (Relr.Elf.number b (Relr.Elf.number b 40 8 + s.index*64) 4) = .ok p.name := by
  unfold readPart partFrom at ok
  split at ok
  · simp [pure,Except.pure] at ok
  rename_i no
  obtain ⟨spelt,named,next⟩ := bind_read ok
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,fine,more⟩ := bind_read next
  obtain ⟨_,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,_⟩ := h
  simp only [Bool.or_eq_true,beq_iff_eq,not_or] at no
  refine ⟨no.1.1,rfl,rfl,rfl,rfl,⟨fun yes => ?_,?_⟩,named⟩
  rotate_left
  · have shown := no.1.2
    rcases known with rfl | rfl <;>
    · simp only [excluded,Bool.and_eq_true,Bool.or_eq_true,not_and,not_or] at shown
      simpa using (shown rfl).1
  have seven : s.kind = 7 := by simpa using yes
  by_contra no
  have other : LinkNote.family spelt = false := by simpa using no
  have := checked fine
  simp [seven,other,LinkArrays.valid,LinkArrays.isArray,Cfi.x86Unwind] at this

/-- **A selected part is a section of a selected file, or a COMMON symbol.** -/
theorem Decoded.known (decoded : Decoded d opt i ps) {gc : Bool} {start : Defn} {p : Part} (mp : p ∈ alive gc opt i ps start) :
    (p.flags &&& 5 = 1 ∧ Named.usual p.name = 1 ∧ p.name ∈ [".bss",".lbss"].map LinkReserved.ascii ∧ p.block.object.fileSlot = none ∧ p.flags &&& 0x400 = 0) ∨
      ((p.note = true → LinkNote.family p.name = true) ∧ p.flags &&& 0x80000000 = 0 ∧ p.block.object.fileSlot ≠ none) ∧ ∀ files, Contents d files → ∃ x, Contributes files i x ∧ SectionOf x p := by
  obtain ⟨ms,a,members,read⟩ := decoded.read
  obtain ⟨units,loaded,more⟩ := bind_read read
  obtain ⟨live,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  obtain ⟨input,eq,_⟩ := assembled
  subst eq
  unfold alive keptBy at mp
  obtain ⟨inner,chosen⟩ := List.mem_filter.mp (List.mem_filter.mp mp).1
  have chosen : p.block.object ∈ select i := (of_decide_eq_true chosen).1
  rcases List.mem_append.mp inner with orig | common
  · right
    obtain ⟨q,origin,rfl⟩ := List.mem_map.mp orig
    obtain ⟨u,um,present⟩ := List.mem_flatMap.mp origin
    obtain ⟨⟨idx,b⟩,file,parsed⟩ := (read_map mapped _).mp um
    obtain ⟨_,_,_,_,_,_,full,empty⟩ := input_facts parsed
    have take : live idx = true := by
      cases h : live idx with
      | false => rw [empty h] at present; contradiction
      | true => rfl
    have ok := full take
    obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
    obtain ⟨_,single,h⟩ := bind_read rest
    change Except.ok (ε := String) unit = _ at h
    cases h
    obtain ⟨f,whole,rest⟩ := bind_read read
    obtain ⟨md,table,rest⟩ := bind_read rest
    obtain ⟨rows,mapped',h⟩ := bind_read rest
    have same : (d.reading == .picRuntime) = false := by rcases reading_static d with h | h <;> rw [h] <;> rfl
    simp only [same,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have empty := checked single
    simp at empty
    obtain ⟨⟨q,extra⟩,mq,rfl⟩ := List.mem_map.mp present
    have no : extra = [] := empty q extra (by simpa using mq)
    subst extra
    obtain ⟨s,here,one⟩ := (read_map mapped' _).mp (by simpa using mq : some (q,[]) ∈ rows)
    obtain ⟨loads,object,flags,size,zero,noted,spelt⟩ := part_named (reading_static d) one
    refine ⟨⟨noted.1,noted.2,by
      change q.block.object.fileSlot ≠ none
      rw [object,(table_facts table).2]; simp⟩,?_⟩
    intro files contents
    obtain ⟨ms',members',rfl⟩ := contents
    cases members.symm.trans members'
    refine ⟨⟨s,q.name,Relr.Elf.number b (Relr.Elf.number b 40 8 + 64*s.index + 48) 8⟩,
      ⟨idx,b,f,md.strings,?_,?_,whole,Array.mem_toList_iff.mp here,loads,(table_facts table).1,?_,rfl⟩,rfl,flags.symm,size.symm,zero⟩
    · refine List.mem_map.mpr ⟨_,chosen,?_⟩
      change q.block.object.fileSlot = _
      rw [object]
      exact (table_facts table).2
    · obtain ⟨n,lt,e⟩ := List.mem_iff_getElem.mp file
      rw [List.getElem_indexed] at e
      cases e
      exact List.getElem?_eq_getElem _
    · rw [Nat.mul_comm 64]; exact spelt
  · left
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp common
    have all : ∀ l : Bool, (if l then 0x10000003 else 3) &&& 5 = 1 ∧ Named.usual ((if l then ".lbss" else ".bss").toList.map Char.toNat) = 1 ∧
        (if l then ".lbss" else ".bss").toList.map Char.toNat ∈ [".bss",".lbss"].map LinkReserved.ascii ∧
        (if l then 0x10000003 else 3) &&& 0x400 = 0 := by decide +kernel
    exact ⟨(all c.large).1,(all c.large).2.1,(all c.large).2.2.1,rfl,(all c.large).2.2.2⟩
end BaldStage

namespace BinDelivers
open Aeneas Aeneas.Std
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open StoreInput StoreLink StoreGnu
open BaldStage hiding Demand

/-- All names with the same output section have the same usual permissions. -/
theorem usual_output (n : List Nat) : Named.usual (Named.outputName n) = Named.usual n := by
  unfold Named.outputName Named.usual
  cases found : Named.collector n with
  | none => simp [found]
  | some r =>
    have mr : r ∈ Named.collected := List.mem_of_find?_eq_some found
    have all : ∀ r ∈ Named.collected, ((Named.collector (LinkReserved.ascii r.name)).map Named.Collected.flags).getD 0 = r.flags := by decide +kernel
    simpa using all r mr

theorem usual_same {a b : List Nat} (h : Named.outputName a = Named.outputName b) : Named.usual a = Named.usual b := by
  rw [← usual_output a,h,usual_output]

/-- The reference gives an output section one of these permissions in addition to those of its inputs, or none. -/
theorem usual_one (n : List Nat) : Named.usual n = 0 ∨ Named.usual n = 1 ∨ Named.usual n = 4 := by
  unfold Named.usual
  cases found : Named.collector n with
  | none => simp
  | some r =>
    have mr : r ∈ Named.collected := List.mem_of_find?_eq_some found
    have all : ∀ r ∈ Named.collected, r.flags = 0 ∨ r.flags = 1 ∨ r.flags = 4 := by decide +kernel
    simpa using all r mr

/-- The section would not be writable and executable because of this input. -/
def Fair (p : Part) : Prop := ¬((p.flags ||| Named.usual p.name).testBit 0 = true ∧ (p.flags ||| Named.usual p.name).testBit 2 = true)

theorem low_bits (n : Nat) : (n &&& 5).testBit 0 = n.testBit 0 ∧ (n &&& 5).testBit 2 = n.testBit 2 := by
  simp only [Nat.testBit_and]
  exact ⟨by rw [show Nat.testBit 5 0 = true from by decide,Bool.and_true],by rw [show Nat.testBit 5 2 = true from by decide,Bool.and_true]⟩

theorem masked (n k : Nat) : n &&& 2^k ≠ 0 ↔ n.testBit k = true := by
  rw [Nat.and_two_pow]
  have := Nat.two_pow_pos k
  cases n.testBit k <;> simp

theorem fair_of_separate {gc : Bool} {files : List ByteArray} {i : LinkResolve.Input} (h : Separate gc files i) {x : Contribution} {p : Part}
    (hx : Contributes files i x) (like : SectionOf x p) : Fair p := by
  intro ⟨w,e⟩
  have := h.access x x hx hx rfl
  unfold Contribution.access at this
  rw [like.flags,like.called] at this
  have bits := low_bits (p.flags ||| Named.usual p.name)
  exact (masked _ 2).mpr (bits.2.trans e) (this ((masked _ 0).mpr (bits.1.trans w)))

theorem fair_common {p : Part} (h : p.flags &&& 5 = 1 ∧ Named.usual p.name = 1) : Fair p := by
  intro ⟨_,e⟩
  have bits := low_bits p.flags
  rw [Nat.testBit_or,← bits.2,h.1,h.2] at e
  exact absurd e (by decide)

variable {σ : Type} [bald_output_apply_types.Foreign σ] {d : BaldStage.Demand} {sizes : List Nat} {s : Sections} {m : Match} {b : Binding σ} {t : Target}
  {out : Nat → Nat} {last : OutSecs} {all : List Place} {meant : Place → Part} {mine : Nat → List Place} {tail : Nat → List Tail}
  {files : List ByteArray} {i : LinkResolve.Input} {gc : Bool}

/-- What is known of an input that the reference selects. -/
def Known (files : List ByteArray) (i : LinkResolve.Input) (p : Part) : Prop :=
  (p.flags &&& 5 = 1 ∧ Named.usual p.name = 1 ∧ p.name ∈ [".bss",".lbss"].map LinkReserved.ascii ∧ p.block.object.fileSlot = none ∧ p.flags &&& 0x400 = 0) ∨
    ((p.note = true → LinkNote.family p.name = true) ∧ p.flags &&& 0x80000000 = 0 ∧ p.block.object.fileSlot ≠ none) ∧ ∃ x, Contributes files i x ∧ SectionOf x p

theorem Known.fair (sep : Separate gc files i) {p : Part} : Known files i p → Fair p
  | .inl h => fair_common ⟨h.1,h.2.1⟩
  | .inr ⟨_,_,hx,like⟩ => fair_of_separate sep hx like

/-- What `BinRows` calls `.bss`. -/
private theorem called_bss {x : Item} {q : Part} (h : BinRows.Means x q) :
    x.called.val = OutputLookup.word ".bss" ↔ Named.outputName q.name = LinkReserved.ascii ".bss" := by
  rw [← h.title,← BinRows.word_ascii ".bss" (by decide)]
  unfold BinRows.bytes
  exact ⟨fun h => by rw [h],fun h => List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h⟩

theorem Kept.bss (D : Kept d sizes s m b t out last all meant mine tail) (parts : ∀ p ∈ t.job.parts, Known files i p) {p : Part}
    (mp : p ∈ t.job.parts) (common : Common p) : p.name = LinkReserved.ascii ".bss" := by
  rcases parts p mp with ⟨_,_,name_,_⟩ | ⟨⟨_,_,slot⟩,_⟩
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at name_
    exact name_.resolve_right (D.small p mp common)
  · exact absurd common slot

private theorem bss_facts : Named.outputName (LinkReserved.ascii ".bss") = LinkReserved.ascii ".bss" ∧ Named.mixed (LinkReserved.ascii ".bss") = true := by
  decide +kernel

/-- COMMON symbols meet the inputs that GNU ld puts into `.bss`. -/
theorem Kept.common_meets (D : Kept d sizes s m b t out last all meant mine tail) {p : Part}
    (mp : p ∈ t.job.parts) (common : Common p) {a : Place} (ma : a ∈ all) (la : Loaded a) :
    out p.block.id = out (meant a).block.id ↔ Named.outputName (meant a).name = LinkReserved.ascii ".bss" :=
  (D.commons p mp common a ma la).trans (called_bss (D.means a ma la))

/-- Parts meet in an output section as in GNU ld. -/
theorem Kept.gathered (D : Kept d sizes s m b t out last all meant mine tail) (parts : ∀ p ∈ t.job.parts, Known files i p) :
    ∀ p ∈ t.job.parts, ∀ q ∈ t.job.parts, out q.block.id = out p.block.id ↔ Named.together p q = true := by
  intro p mp q mq
  by_cases hp : ∃ a ∈ all, Loaded a ∧ meant a = p <;> by_cases hq : ∃ a ∈ all, Loaded a ∧ meant a = q
  · obtain ⟨a,ma,la,rfl⟩ := hp
    obtain ⟨c,mc,lc,rfl⟩ := hq
    rw [D.numbers c mc a ma lc la,eq_comm]
    exact BinRows.meets D.laid ma mc (D.means a ma la) (D.means c mc lc)
  · by_cases common : Common q
    · obtain ⟨a,ma,la,rfl⟩ := hp
      rw [D.common_meets mq common ma la]
      unfold Named.together Named.mixed
      rw [D.bss parts mq common,bss_facts.1]
      constructor
      · intro h
        have listed : (Named.listed.any fun n => LinkReserved.ascii ".bss" == LinkReserved.ascii n) = true := by decide +kernel
        rw [h,listed]; simp
      · intro h; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact h.1.symm
    · exact D.others p mp q mq (.inr fun a ma la eq => hq ⟨a,ma,la,eq⟩) (fun _ a ma la eq => hq ⟨a,ma,la,eq⟩) (fun h => absurd h common)
  · by_cases common : Common p
    · obtain ⟨a,ma,la,rfl⟩ := hq
      rw [eq_comm,D.common_meets mp common ma la]
      unfold Named.together
      rw [D.bss parts mp common,bss_facts.1,bss_facts.2]
      simp
    · exact D.others p mp q mq (.inl fun a ma la eq => hp ⟨a,ma,la,eq⟩) (fun h => absurd h common) (fun _ a ma la eq => hp ⟨a,ma,la,eq⟩)
  · exact D.others p mp q mq (.inl fun a ma la eq => hp ⟨a,ma,la,eq⟩) (fun _ a ma la eq => hq ⟨a,ma,la,eq⟩) (fun _ a ma la eq => hp ⟨a,ma,la,eq⟩)

theorem Kept.named (D : Kept d sizes s m b t out last all meant mine tail) (parts : ∀ p ∈ t.job.parts, Known files i p) {a : Place}
    (ma : a ∈ all) (la : Loaded a) {q : Part} (mq : q ∈ t.job.parts) (near : out q.block.id = out (meant a).block.id) :
    Named.outputName q.name = Named.outputName (meant a).name := by
  by_cases common : Common q
  · rw [D.bss parts mq common,bss_facts.1]
    exact ((D.common_meets mq common ma la).mp near).symm
  have : Named.together q (meant a) = true := by
    by_cases stored : ∃ c ∈ all, Loaded c ∧ meant c = q
    · obtain ⟨c,mc,lc,rfl⟩ := stored
      exact (BinRows.meets D.laid mc ma (D.means c mc lc) (D.means a ma la)).mp ((D.numbers c mc a ma lc la).mp near)
    · exact D.near q mq common (fun c mc lc eq => stored ⟨c,mc,lc,eq⟩) a ma la near
  unfold Named.together at this
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  exact this.1.symm

/-- **An input that the reference leaves out adds no permission.** -/
theorem Kept.spare (D : Kept d sizes s m b t out last all meant mine tail) (sep : Separate gc files i)
    (stored : ∀ a ∈ all, Loaded a → ∃ x, Contributes files i x ∧ SectionOf x (meant a)) (parts : ∀ p ∈ t.job.parts, Known files i p)
    {a : Place} (ma : a ∈ all) (la : Loaded a) (left : (meant a).size = 0 ∨ (meant a).flags &&& 5 = 0 ∨ gc = true)
    {p : Part} (mp : p ∈ t.job.parts) (near : out p.block.id = out (meant a).block.id) (live : 0 < p.size) :
    ∀ i, i = 0 ∨ i = 2 → (meant a).flags.testBit i = true →
      (∃ q ∈ t.job.parts, out q.block.id = out p.block.id ∧ q.flags.testBit i = true) ∨ (Named.usual p.name).testBit i = true := by
  intro n low yes
  obtain ⟨x,hx,like⟩ := stored a ma la
  have named := D.named parts ma la mp near
  have on (k : Nat) : (k &&& 5).testBit n = k.testBit n := by
    rcases low with rfl | rfl
    · exact (low_bits k).1
    · exact (low_bits k).2
  have left : x.header.size = 0 ∨ gc = true := by
    rcases left with h | h | h
    · exact .inl (like.size.trans h)
    · rw [← on,h] at yes; simp at yes
    · exact .inr h
  rcases parts p mp with ⟨flags,usual,_⟩ | ⟨_,y,hy,like'⟩
  · rcases low with rfl | rfl
    · exact .inr (by rw [usual]; decide)
    · refine absurd ⟨?_,by rw [Nat.testBit_or,yes]; rfl⟩ (fair_of_separate sep hx like)
      rw [Nat.testBit_or,← usual_same named,usual,Bool.or_eq_true]
      exact .inr (by decide)
  · have sub := sep.spare x y hx hy (by unfold Contribution.output; rw [like.called,like'.called,named]) left (by rw [like'.size]; omega)
    have := congrArg (·.testBit n) sub
    simp only [Nat.testBit_and] at this
    unfold Contribution.access at this
    rw [on,on,like.flags,like'.flags,like'.called,Nat.testBit_or,yes,Bool.true_or,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at this
    exact this.imp (fun h => ⟨p,mp,rfl,h⟩) id

/-- **A section has its usual permissions, or its inputs have no others than it.** -/
theorem Kept.usual (D : Kept d sizes s m b t out last all meant mine tail) (sep : Separate gc files i)
    (stored : ∀ a ∈ all, Loaded a → ∃ x, Contributes files i x ∧ SectionOf x (meant a)) (parts : ∀ p ∈ t.job.parts, Known files i p)
    {a : Place} (ma : a ∈ all) (la : Loaded a) {o : Out} (at_ : s.outputs[out (meant a).block.id]? = some o) :
    (∀ q ∈ t.job.parts, out q.block.id = out (meant a).block.id → 0 < q.size →
      ∀ i, i = 0 ∨ i = 2 → (Named.usual q.name).testBit i = true → o.flags.val.testBit i = true) ∨
    ∀ q ∈ t.job.parts, out q.block.id = out (meant a).block.id → 0 < q.size → partPermissions q = BaldStage.access o.flags.val := by
  by_cases all_ : ∀ i, i = 0 ∨ i = 2 → (Named.usual (meant a).name).testBit i = true → o.flags.val.testBit i = true
  · exact .inl fun q mq near _ i low yes => all_ i low (by rwa [← usual_same (D.named parts ma la mq near)])
  right
  simp only [Classical.not_forall] at all_
  obtain ⟨k,low,has,no⟩ := all_
  obtain ⟨o',at',made⟩ := D.made a ma la
  rw [at_] at at'
  cases at'
  obtain ⟨u,sec,_,_,flags⟩ := made.kept
  have means : ∀ c' ∈ all, c'.2.1 = a.2.1 → BinRows.Means c'.1 (meant c') := fun c' mc eq => D.means c' mc (D.level a ma c' mc eq la)
  -- Nothing here has a permission: the usual one is missing, and with it any other would be too much.
  have bare {q : Part} (fair : Fair q) (named : Named.outputName q.name = Named.outputName (meant a).name)
      (gives : ∀ i, i = 0 ∨ i = 2 → q.flags.testBit i = true → o.flags.val.testBit i = true) :
      ∀ i, i = 0 ∨ i = 2 → q.flags.testBit i = false := by
    intro n low' 
    rw [← usual_same named] at has
    cases yes : q.flags.testBit n with
    | false => rfl
    | true =>
      have ne : n ≠ k := fun e => no (e ▸ gives n low' yes)
      refine absurd ?_ fair
      rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true]
      rcases low with rfl | rfl <;> rcases low' with rfl | rfl
      · exact absurd rfl ne
      · exact ⟨.inr has,.inl yes⟩
      · exact ⟨.inl yes,.inr has⟩
      · exact absurd rfl ne
  have binned (c : Place) (mc : c ∈ all) (home : c.2.1 = a.2.1) : ∀ i, i = 0 ∨ i = 2 → (meant c).flags.testBit i = false := by
    have lc := D.level a ma c mc home la
    obtain ⟨x,hx,like⟩ := stored c mc lc
    refine bare (fair_of_separate sep hx like) ?_ fun i low yes => (flags i low).mpr (.inl ((BinRows.permits D.laid means sec low).mpr ⟨c,mc,home,yes⟩))
    have := (BinRows.meets D.laid mc ma (D.means c mc lc) (D.means a ma la)).mp home
    unfold Named.together at this
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    exact this.1.symm
  have added (q : Part) (mq : q ∈ t.job.parts) (near : out q.block.id = out (meant a).block.id) : ∀ i, i = 0 ∨ i = 2 → q.flags.testBit i = false := by
    refine bare ((parts q mq).fair sep) (D.named parts ma la mq near) fun i low yes => ?_
    by_cases here : ∃ c ∈ all, Loaded c ∧ meant c = q
    · obtain ⟨c,mc,lc,rfl⟩ := here
      rw [binned c mc ((D.numbers c mc a ma lc la).mp near) i low] at yes
      cases yes
    · exact (flags i low).mpr (.inr ⟨q,mq,fun c mc lc eq => here ⟨c,mc,lc,eq⟩,⟨a,ma,la,rfl,near.symm⟩,yes⟩)
  have none_ (i : Nat) (low : i = 0 ∨ i = 2) : o.flags.val.testBit i = false := by
    rw [Bool.eq_false_iff]
    intro yes
    rcases (flags i low).mp yes with yes | ⟨q,mq,_,⟨c,mc,lc,home,at'⟩,yes⟩
    · obtain ⟨c,mc,home,yes⟩ := (BinRows.permits D.laid means sec low).mp yes
      rw [binned c mc home i low] at yes
      cases yes
    · rw [added q mq (at'.symm.trans ((D.numbers c mc a ma lc la).mpr home)) i low] at yes
      cases yes
  intro q mq near _
  rw [part_access]
  exact same_access ((added q mq near 0 (.inl rfl)).trans (none_ 0 (.inl rfl)).symm) ((added q mq near 2 (.inr rfl)).trans (none_ 2 (.inr rfl)).symm)

/-- **Thread-local data has output sections of its own.** -/
theorem Kept.alone (D : Kept d sizes s m b t out last all meant mine tail) (sep : Separate gc files i)
    (stored : ∀ a ∈ all, Loaded a → ∃ x, Contributes files i x ∧ SectionOf x (meant a)) (parts : ∀ p ∈ t.job.parts, Known files i p)
    (kinds : (∀ p ∈ t.tls, isTls p.flags = true) ∧ (t.tls ≠ [] → ∀ p ∈ t.job.parts, isTls p.flags = false))
    {a : Place} (ma : a ∈ all) (la : Loaded a) (mt : meant a ∈ t.tls) : ∀ p ∈ t.job.parts, out p.block.id ≠ out (meant a).block.id := by
  intro p mp near
  obtain ⟨x,hx,like⟩ := stored a ma la
  rcases parts p mp with ⟨_,_,common,_⟩ | ⟨_,y,hy,like'⟩
  · have same : ∀ n ∈ [".bss",".lbss"].map LinkReserved.ascii, Named.outputName n = n := by decide +kernel
    have none_ := sep.commons x hx (by unfold Contribution.output; rw [like.called,← D.named parts ma la mp near,same _ common]; exact common)
    have yes := kinds.1 _ mt
    unfold isTls at yes
    rw [like.flags] at none_
    rw [none_] at yes
    cases yes
  · have same := sep.threads x y hx hy (by unfold Contribution.output; rw [like.called,like'.called,D.named parts ma la mp near])
    have yes := kinds.1 _ mt
    have no := kinds.2 (List.ne_nil_of_mem mt) _ mp
    unfold isTls at yes no
    rw [like.flags,like'.flags] at same
    rw [same,no] at yes
    cases yes

/-- **An output section takes memory, and is thread-local exactly if its parts are.** -/
theorem Kept.lodged (D : Kept d sizes s m b t out last all meant mine tail) (sep : Separate gc files i)
    (stored : ∀ a ∈ all, Loaded a → ∃ x, Contributes files i x ∧ SectionOf x (meant a)) (parts : ∀ p ∈ t.job.parts, Known files i p)
    {p : Part} (c : Copied s m t p) {o : Out} (at_ : s.outputs[out p.block.id]? = some o) : BaldStage.Lodges o p := by
  by_cases here : ∃ a ∈ all, Loaded a ∧ meant a = p
  case neg =>
    obtain ⟨o',at',_,_,_,lodges⟩ := D.added p c fun a ma la eq => here ⟨a,ma,la,eq⟩
    rw [at_] at at'; cases at'; exact lodges
  obtain ⟨a,ma,la,rfl⟩ := here
  obtain ⟨o',at',made⟩ := D.made a ma la
  rw [at_] at at'; cases at'
  obtain ⟨u,sec,_⟩ := made.kept
  have means : ∀ c' ∈ all, c'.2.1 = a.2.1 → BinRows.Means c'.1 (meant c') := fun c' mc eq => D.means c' mc (D.level a ma c' mc eq la)
  have marks := made.marks u sec
  obtain ⟨x,hx,like⟩ := stored a ma la
  have tls (f : Nat) : isTls f = f.testBit 10 := by
    unfold isTls
    rw [show (0x400 : Nat) = 2^10 from rfl,Nat.and_two_pow]
    cases f.testBit 10 <;> simp
  have eq_bit {f g : Nat} (h : f &&& 0x400 = g &&& 0x400) : f.testBit 10 = g.testBit 10 := by rw [← tls,← tls]; unfold isTls; rw [h]
  constructor
  · refine (marks 1 (.inl rfl)).mpr (.inl ((BinRows.asks D.laid means sec (by decide)).mpr ⟨a,ma,rfl,?_⟩))
    have h := congrArg (·.testBit 1) (D.means a ma la).plain.1
    rw [Nat.testBit_and,show Nat.testBit 2 1 = true by decide,Bool.and_true] at h
    exact h
  rw [tls,tls,Bool.eq_iff_iff]
  refine (marks 10 (.inr rfl)).trans ⟨?_,fun yes => .inl ((BinRows.asks D.laid means sec (by decide)).mpr ⟨a,ma,rfl,yes⟩)⟩
  rintro (yes | ⟨q,mq,_,⟨c',mc,lc,home,near⟩,yes⟩)
  · obtain ⟨c',mc,home,yes⟩ := (BinRows.asks D.laid means sec (by decide)).mp yes
    have lc := D.level a ma c' mc home la
    obtain ⟨y,hy,like'⟩ := stored c' mc lc
    have together := (BinRows.meets D.laid mc ma (D.means c' mc lc) (D.means a ma la)).mp home
    unfold Named.together at together
    simp only [Bool.and_eq_true,beq_iff_eq] at together
    have same := sep.threads x y hx hy (by unfold Contribution.output; rw [like.called,like'.called]; exact together.1)
    rw [like.flags,like'.flags] at same
    rw [eq_bit same]; exact yes
  · have near : out q.block.id = out (meant a).block.id := near.symm.trans ((D.numbers c' mc a ma lc la).mpr home)
    have named := D.named parts ma la mq near
    rcases parts q mq with ⟨_,_,_,_,none_⟩ | ⟨_,y,hy,like'⟩
    · rw [← tls] at yes; unfold isTls at yes; rw [none_] at yes; cases yes
    · have same := sep.threads x y hx hy (by unfold Contribution.output; rw [like.called,like'.called]; exact named.symm)
      rw [like.flags,like'.flags] at same
      rw [eq_bit same]; exact yes

/-- `.init` and `.fini` hold only sections of that name. -/
theorem routine_name {n l : List Nat} (h : Named.outputName l = n) (mn : n ∈ [".init",".fini"].map LinkReserved.ascii) : l = n := by
  unfold Named.outputName at h
  cases found : Named.collector l with
  | none => simpa [found] using h
  | some r =>
    have mr : r ∈ Named.collected := List.mem_of_find?_eq_some found
    have none_ : ∀ r ∈ Named.collected, LinkReserved.ascii r.name ∉ [".init",".fini"].map LinkReserved.ascii := by decide +kernel
    rw [found] at h
    simp only [Option.map_some,Option.getD_some] at h
    rw [← h] at mn
    exact absurd mn (none_ r mr)

/-- **The pieces of `.init` meet, and nothing else there has bytes.** The same holds for `.fini`. -/
theorem Kept.routine (D : Kept d sizes s m b t out last all meant mine tail) (sep : Separate gc files i)
    (stored : ∀ a ∈ all, Loaded a → ∃ x, Contributes files i x ∧ SectionOf x (meant a)) (parts : ∀ p ∈ t.job.parts, Known files i p)
    (left : ∀ a ∈ all, Loaded a → meant a ∉ t.job.parts ++ t.tls →
      (meant a).size = 0 ∨ (meant a).flags &&& 5 = 0 ∨ gc = true ∧ startup (meant a).name (meant a).flags = false)
    (threads : ∀ p ∈ t.tls, isTls p.flags = true)
    (held : ∀ p ∈ t.job.parts, startup p.name p.flags = true → ∃ a ∈ mine (out p.block.id), meant a = p)
    {n : List Nat} (mn : n ∈ [".init",".fini"].map LinkReserved.ascii) {p : Part} (mp : p ∈ t.job.parts) (live : 0 < p.size)
    (yes : startup p.name p.flags = true) (is : p.name = n) :
    (∀ q ∈ t.job.parts, 0 < q.size → startup q.name q.flags = true → q.name = n → out q.block.id = out p.block.id) ∧
      ∀ a ∈ mine (out p.block.id), 0 < (meant a).size → meant a ∈ t.job.parts ∧ startup (meant a).name (meant a).flags = true ∧ (meant a).name = n := by
  have code {l : List Nat} {f : Nat} (h : startup l f = true) : f &&& 0x407 = 6 := by
    unfold startup at h; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  -- What the two sections have in common.
  have facts (q : Part) (mq : q ∈ t.job.parts) (live : 0 < q.size) (yes : startup q.name q.flags = true) (is : q.name = n) :
      q.note = false ∧ q.zeroFill = false ∧ q.flags &&& 0x81000000 = 0 := by
    obtain ⟨a,ma,rfl⟩ := held q mq yes
    obtain ⟨there,loaded,_⟩ := D.members _ a ma
    rcases parts _ mq with ⟨_,usual,_⟩ | ⟨⟨noted,kept,_⟩,x,hx,like⟩
    · rw [is] at usual
      have none_ : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, Named.usual n ≠ 1 := by decide +kernel
      exact absurd usual (none_ n mn)
    · refine ⟨?_,?_,by
        rw [show 0x81000000 = 0x80000000 ||| 0x1000000 from rfl,Nat.and_or_distrib_left,kept,(D.means a there loaded).plain.2]; rfl⟩
      · rw [Bool.eq_false_iff]
        intro h
        have none_ : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, LinkNote.family n = false := by decide +kernel
        exact absurd (noted h) (by rw [is,none_ n mn]; simp)
      · have := (sep.routines x hx (by rw [like.called,is]; exact mn) (by rw [like.size]; omega)).2
        rw [← like.zero]
        simpa using this
  refine ⟨fun q mq liveq yesq isq => ?_,fun a ma livea => ?_⟩
  · obtain ⟨n1,z1,f1⟩ := facts p mp live yes is
    obtain ⟨n2,z2,f2⟩ := facts q mq liveq yesq isq
    refine (D.gathered parts p mp q mq).mpr ?_
    simp [Named.together,is,isq,n1,n2,z1,z2,f1,f2]
  · obtain ⟨there,loaded,home⟩ := D.members _ a ma
    have named := routine_name (n := n) (l := (meant a).name) (by
      rw [← D.named parts there loaded mp home.symm,is]
      have same : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, Named.outputName n = n := by decide +kernel
      exact same n mn) mn
    obtain ⟨x,hx,like⟩ := stored a there loaded
    have piece := (sep.routines x hx (by rw [like.called,named]; exact mn) (by rw [like.size]; omega)).1
    rw [like.called,like.flags] at piece
    refine ⟨?_,piece,named⟩
    by_cases real : meant a ∈ t.job.parts ++ t.tls
    · rcases List.mem_append.mp real with h | h
      · exact h
      · have one := threads _ h
        have two := code piece
        unfold isTls at one
        have : (meant a).flags &&& 0x400 = 0 := by
          have e := congrArg (· &&& 0x400) two
          simpa [Nat.and_assoc] using e
        simp [this] at one
    · rcases left a there loaded real with h | h | ⟨_,h⟩
      · omega
      · have two := code piece
        have e := congrArg (· &&& 4) two
        have e' := congrArg (· &&& 4) h
        simp [Nat.and_assoc] at e e'
        omega
      · rw [piece] at h; cases h

#print axioms Kept.gathered
#print axioms Kept.alone
#print axioms Kept.lodged
#print axioms Kept.routine
#print axioms BaldStage.Decoded.known
#print axioms BaldStage.Understood.separate
#print axioms Kept.spare
#print axioms Kept.usual
end BinDelivers
