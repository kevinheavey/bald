import ShortSectionAgree
import ShortLayoutProofs
import ShortFixedProofs

/-! The test of `ShortSectionAgree` is sound: both descriptions read the same sections. -/
namespace Short.Agree
open SystemLink (ObjectFile Contribution)
open SystemLink.Meaning
open CoreLink (letters)
open Relr

theorem piece_sound {b : ByteArray} {i : Nat} {s : Section} {c : Contribution} (ok : piece b i s c = true) : SameSection b i s c := by
  unfold piece at ok
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨index,name⟩,kind⟩,size⟩,link⟩,entry⟩,align⟩,loaded⟩,rest⟩ := ok
  refine ⟨index,name,kind,size,link,entry,align,loaded,fun live => ?_,fun live real => ?_⟩
  · exact (rest.resolve_left (by simp [live])).1
  · obtain ⟨data,fits⟩ := (rest.resolve_left (by simp [live])).2.resolve_left real
    exact ⟨data,fun ne => fits.resolve_left ne⟩

theorem pieces_sound {o : Object} {f : ObjectFile} (ok : pieces o f = true) : SameParts o f := by
  unfold pieces at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨groups,size⟩,rows⟩ := ok
  have row : ∀ (n : Nat) (s : Section), o.sections[n]? = some s → n < o.sections.size ∧ o.sections[n]! = s := fun n s at_ =>
    ⟨(Array.getElem?_eq_some_iff.mp at_).1,by rw [getElem!_def,at_]⟩
  refine ⟨groups,⟨size,fun n s at_ => ?_⟩,fun n s at_ live => ?_⟩
  · obtain ⟨lt,rfl⟩ := row n s at_
    exact piece_sound (rows n lt).1
  · obtain ⟨lt,rfl⟩ := row n s at_
    exact (rows n lt).2.resolve_left (by simp [live])

variable {y : Inputs} {c : Case}

theorem carried_sound (parted : ∀ f < y.size, SameParts y[f]! c.link.source.files[f]!) {i : Nat} (ok : carried y c i = true) :
    (from_ c i).1 < y.size ∧ (from_ c i).2 < y[(from_ c i).1]!.sections.size ∧
      Contents y[(from_ c i).1]! (from_ c i).2 (c.data i) ∧ Titled y[(from_ c i).1]! (from_ c i).2 c.program.atoms[i]!.data ∧ (y.at_ (from_ c i)).loaded = true := by
  unfold carried at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at ok
  change (((((((((((((((_ ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _ at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,live⟩,real⟩,forward⟩,name⟩,kind⟩,flags⟩,size⟩,align⟩,stride⟩,data⟩,relocs⟩,name'⟩,kind'⟩,flags'⟩,size'⟩ := ok
  have there : y[(from_ c i).1]!.sections[(from_ c i).2]? = some (y.at_ (from_ c i)) := by
    show _ = some y[(from_ c i).1]!.sections[(from_ c i).2]!
    rw [getElem!_pos y[(from_ c i).1]!.sections (from_ c i).2 h2]; exact Array.getElem?_eq_getElem h2
  have same := contents_same (parted _ h1) there live real forward
  refine ⟨h1,h2,?_,⟨name'.symm,kind',flags',size'⟩,live⟩
  have relocs : (c.data i).relocs.toList.map (fun r => (⟨r.offset,r.code,r.symbol,r.addend⟩ : Reloc)) =
      c.link.source.files[(from_ c i).1]!.sections[(from_ c i).2]!.relocs.toList.map fun r => ⟨r.offset,r.code,r.symbol,r.addend⟩ := by
    have := congrArg (fun a : Array (Nat × Nat × Nat × Int) => a.toList.map fun r => (⟨r.1,r.2.1,r.2.2.1,r.2.2.2⟩ : Reloc)) relocs
    simpa [Function.comp_def] using this
  exact {
    name := by rw [name]; exact same.name
    kind := kind.trans same.kind
    flags := flags.trans same.flags
    size := size.trans same.size
    align := align.trans same.align
    data := fun z j => by rw [data]; exact same.data z j
    relocs := by rw [relocs]; exact same.relocs
    stride := stride.trans same.stride
    length := fun z => by rw [data,size]; exact same.length z }

/-- **Both descriptions read the same sections**, if the test finds nothing. -/
theorem sources_sound (ok : ∀ t ∈ sources y c (dropped y), t.2 = true) : Parts y c (storageOf c.link y.size) := by
  have each : ∀ {n : String} {v : Bool}, (n,v) ∈ sources y c (dropped y) → v = true := fun mem => ok _ mem
  unfold sources at each
  have parted := each (n := "sections") (.head _)
  have number := each (n := "number of objects") (.tail _ (.head _))
  have lost := each (n := "sections left out") (.tail _ (.tail _ (.head _)))
  have own := each (n := "sections of the file") (.tail _ (.tail _ (.tail _ (.head _))))
  have names := each (n := "names of storage") (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have there : (c.link.source.files[y.size]?).getD default = c.link.source.files[y.size]! := by
    rw [getElem!_def]
    cases c.link.source.files[y.size]? <;> rfl
  rw [there] at names
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at parted number lost names
  have parted : ∀ f < y.size, SameParts y[f]! c.link.source.files[f]! := fun f lt => pieces_sound (parted f lt)
  have outside : ∀ q n, storageOf c.link y.size q = some n → q.1 = y.size ∧ q.2 < c.link.source.files[y.size]!.symbols.size := by
    intro q n at_
    unfold storageOf at at_
    split at at_
    · rename_i h; exact ⟨h.1,h.1 ▸ h.2.2⟩
    · cases at_
  have atom : ∀ i < c.program.atoms.size, (match storageOf c.link y.size (from_ c i) with
      | none => carried y c i && !dropped y (from_ c i).1 (from_ c i).2
      | some n => stored_ y c i n) = true := by
    simp only [List.all_eq_true,List.mem_range] at own
    exact own
  have held : ∀ i < c.program.atoms.size, ∀ n, storageOf c.link y.size (from_ c i) = some n → stored_ y c i n = true := by
    intro i li n e
    have := atom i li
    rw [e] at this
    exact this
  refine ⟨number.1,parted,fun f lt out => (number.2 f lt).resolve_left (by omega),fun f lf n => ?_,fun q lt => ?_,fun i li none_ => ?_,fun i li n e => ?_,fun i li n e => ?_,fun p q n h1 h2 => ?_,fun q n e => ?_⟩
  · obtain ⟨⟨all,back⟩,small⟩ := lost f lf
    cases gone : dropped y f n with
    | true =>
      have lt : n < y[f]!.sections.size := by
        unfold dropped at gone
        obtain ⟨⟨g,i⟩,mem,yes⟩ := List.any_eq_true.mp gone
        simp only [Bool.and_eq_true] at yes
        exact small g (List.fst_mem_of_mem_zipIdx mem) n (List.contains_iff_mem.mp yes.1)
      exact (back n lt).resolve_left (by simp [gone])
    | false =>
      rw [Bool.eq_false_iff]
      intro has
      rw [all n (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp has))] at gone
      cases gone
  · unfold storageOf
    rw [ite_eq_right (by omega)]
  · have := atom i li
    rw [none_] at this
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at this
    obtain ⟨a,b,d,e,f⟩ := carried_sound parted this.1
    exact ⟨a,b,d,e,f,this.2⟩
  · have := held i li n e
    unfold stored_ at this
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩,a9⟩,a10⟩,_⟩,_⟩ := this
    exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩
  · have := held i li n e
    unfold stored_ at this
    simp only [Bool.and_eq_true] at this
    exact Array.isEmpty_iff.mp this.1.2
  · obtain ⟨p1,p2⟩ := outside p n h1
    obtain ⟨q1,q2⟩ := outside q n h2
    have once := List.pairwise_iff_getElem.mp (List.pairwise_filterMap.mp names.1)
    have apart : ∀ i j, i < j → j < c.link.source.files[y.size]!.symbols.size → storageOf c.link y.size (y.size,i) = some n → storageOf c.link y.size (y.size,j) ≠ some n := by
      intro i j less lt a b
      have := once i j (by simp; omega) (by simpa using lt) less n (by simpa using a) n (by simpa using b)
      exact this rfl
    have h1 : storageOf c.link y.size (y.size,p.2) = some n := by rw [show (y.size,p.2) = p from Prod.ext p1.symm rfl]; exact h1
    have h2 : storageOf c.link y.size (y.size,q.2) = some n := by rw [show (y.size,q.2) = q from Prod.ext q1.symm rfl]; exact h2
    refine Prod.ext (p1.trans q1.symm) ?_
    rcases Nat.lt_trichotomy p.2 q.2 with less | e | less
    · exact absurd h2 (apart _ _ less q2 h1)
    · exact e
    · exact absurd h1 (apart _ _ less p2 h2)
  · obtain ⟨q1,q2⟩ := outside q n e
    have e : storageOf c.link y.size (y.size,q.2) = some n := by rw [show (y.size,q.2) = q from Prod.ext q1.symm rfl]; exact e
    have := (names.2 q.2 q2).resolve_left (by rw [e]; exact Bool.false_ne_true)
    unfold origin_
    rw [q1]
    exact this



/-- The conditions for the addresses. -/
structure Addresses (y : Inputs) (c : Case) : Prop where
  flat : c.flat = true
  complete : c.complete = true
  entries : c.entries = true
  low : c.low = true
  threads : ∀ q, (origin_ c q).tls = true → Case.mergeable (origin_ c q) = false ∧ storageOf c.link y.size q = none
  /-- Constants and unwind records are never written, run or copied for a thread. -/
  kinds : ∀ q : Nat × Nat, q.1 < y.size → q.2 < y[q.1]!.sections.size → (y.at_ q).loaded = true →
    ((y.at_ q).writes = true ∨ (y.at_ q).threads = true ∨ (y.at_ q).code = true) → (y.at_ q).merges = false ∧ (y.at_ q).frames = false
  block : ∀ t ∈ c.view.template, t.1 = (template (headers c.bytes)).elim 0 (·.address)

theorem addresses_sound (ok : ∀ t ∈ addresses y c, t.2 = true) : Addresses y c := by
  have each : ∀ {n : String} {v : Bool}, (n,v) ∈ addresses y c → v = true := fun mem => ok _ mem
  unfold addresses at each
  refine ⟨each (n := "constants") (.head _),each (n := "complete") (.tail _ (.head _)),each (n := "indirect functions") (.tail _ (.tail _ (.head _))),
    each (n := "addresses") (.tail _ (.tail _ (.tail _ (.head _)))),fun q yes => ?_,fun q h1 h2 live some_ => ?_,fun t mt => ?_⟩
  · have all := each (n := "thread-local constants") (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    by_cases h1 : q.1 < c.link.source.files.size
    · by_cases h2 : q.2 < c.link.source.files[q.1]!.sections.size
      · have one := Array.all_eq_true_iff_forall_mem.mp (List.all_eq_true.mp all q.1 (List.mem_range.mpr h1))
          c.link.source.files[q.1]!.sections[q.2]! (by rw [getElem!_pos c.link.source.files[q.1]!.sections q.2 h2]; exact Array.getElem_mem h2)
        simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq] at one
        have one := one.resolve_left (by rw [show c.link.source.files[q.1]!.sections[q.2]!.tls = true from yes]; decide)
        refine ⟨one.2,?_⟩
        unfold storageOf
        rw [ite_eq_right (by have := one.1; omega)]
      · unfold origin_ at yes
        rw [getElem!_neg _ q.2 h2] at yes
        cases yes
    · unfold origin_ at yes
      rw [getElem!_neg _ q.1 h1,getElem!_neg _ q.2 (Nat.not_lt_zero _)] at yes
      cases yes
  · have all := each (n := "kinds of sections") (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    have one := Array.all_eq_true_iff_forall_mem.mp (List.all_eq_true.mp all q.1 (List.mem_range.mpr h1)) (y.at_ q)
      (by show y[q.1]!.sections[q.2]! ∈ _; rw [getElem!_pos y[q.1]!.sections q.2 h2]; exact Array.getElem_mem h2)
    rw [live] at one
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_true] at one
    rcases one with ⟨⟨no1,no2⟩,no3⟩ | one
    · rcases some_ with e | e | e
      · rw [no1] at e; cases e
      · rw [no2] at e; cases e
      · rw [no3] at e; cases e
    · exact one
  · have all := each (n := "the thread-local block") (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    rw [show c.view.template = some t from mt] at all
    exact beq_iff_eq.mp all

/-- **The layout has the addresses of the detailed description**, for a file with a loader too. -/
theorem addressed_ (src : Parts y c (storageOf c.link y.size)) (a : Addresses y c) (listed : c.listed = true) (changed : Nat → Nat → Nat → Option Nat) :
    Addressed y (layoutOf y c (storageOf c.link y.size) changed) c (storageOf c.link y.size) :=
  addressed src a.flat a.complete listed a.entries (bounded a.low)

end Short.Agree
