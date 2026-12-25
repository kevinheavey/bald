import LinkReferenceSystemEquivalence

/-! Whether the claim lets Bald refuse a link, decided. Damaged objects ([Malformed](LinkReferenceMalformed.lean)) are left out: they have a test of
their own. -/
namespace LinkReference.Equivalence
open Command SystemLink SystemLink.Meaning

variable (p : Selection)

def narrowUse (a : Atom) (r : SystemLink.Reloc) : Bool :=
  match p.options.machine.rule r.code with
  | none => false
  | some rule => decide (0 < rule.width) && decide (rule.width < 4) && match p.link.place (p.link.key a.file r.symbol) with
    | .inside f i _ => !(f == a.file && i == a.data.index)
    | .missing | .absolute _ => rule.value != .address
    | _ => true

theorem narrowUse_iff {p : Selection} {a : Atom} {r : SystemLink.Reloc} : narrowUse p a r = true ↔ ∃ rule, p.options.machine.rule r.code = some rule ∧
    0 < rule.width ∧ rule.width < 4 ∧ (∀ off, p.link.place (p.link.key a.file r.symbol) ≠ .inside a.file a.data.index off) ∧
    (rule.value = .address → p.link.place (p.link.key a.file r.symbol) ≠ .missing ∧ ∀ v, p.link.place (p.link.key a.file r.symbol) ≠ .absolute v) := by
  unfold narrowUse
  cases p.options.machine.rule r.code with
  | none => simp
  | some rule => cases p.link.place (p.link.key a.file r.symbol) <;> simp [and_assoc,Classical.or_iff_not_imp_left]

def openEnd (a : Atom) : Bool := p.options.lazy && Case.mergeable a.data && (a.data.writes ||
  a.data.flags &&& 0x20 != 0 && a.data.size != 0 && Case.stringSize a.data.data (a.data.size-1) (max a.data.stride 1) == none)

theorem openEnd_iff {p : Selection} {a : Atom} : openEnd p a = true ↔ p.options.lazy = true ∧ Case.mergeable a.data = true ∧ (a.data.writes = true ∨
    a.data.flags &&& 0x20 ≠ 0 ∧ a.data.size ≠ 0 ∧ Case.stringSize a.data.data (a.data.size-1) (max a.data.stride 1) = none) := by
  simp [openEnd,and_assoc]

def outsideUse (a : Atom) (r : SystemLink.Reloc) : Bool :=
  match p.link.place (p.link.key a.file r.symbol) with
  | .inside f i off => p.link.source.files[a.file]!.symbols[r.symbol]!.kind == 3 && p.atoms.any fun b =>
      b.file == f && b.data.index == i && Case.mergeable b.data && (decide ((off:Int) + r.addend < 0) || decide ((b.data.size:Int) < off + r.addend))
  | _ => false

theorem outsideUse_iff {p : Selection} {a : Atom} {r : SystemLink.Reloc} : outsideUse p a r = true ↔ ∃ b off, b ∈ p.atoms ∧ Case.mergeable b.data = true ∧
    p.link.place (p.link.key a.file r.symbol) = .inside b.file b.data.index off ∧ p.link.source.files[a.file]!.symbols[r.symbol]!.kind = 3 ∧
    ((off:Int) + r.addend < 0 ∨ (b.data.size:Int) < off + r.addend) := by
  unfold outsideUse
  split
  · rename_i f i off e
    simp only [Bool.and_eq_true,beq_iff_eq,Array.any_eq_true',Bool.or_eq_true,decide_eq_true_eq,e]
    constructor
    · rintro ⟨k,b,mem,⟨⟨rfl,rfl⟩,m⟩,o⟩; exact ⟨b,off,mem,m,rfl,k,o⟩
    · rintro ⟨b,o,mem,m,same,k,far⟩; cases same; exact ⟨k,b,mem,⟨⟨rfl,rfl⟩,m⟩,far⟩
  · rename_i no
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨b,off,_,_,e,_⟩; exact no _ _ _ e

/-- A relocation that uses the symbol of a mergeable section for a place outside of it. -/
def strayRow (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) (symbol : Nat) (addend : Nat) : Bool :=
  (f.symbols[symbol]?).any fun t => t.kind == 3 && (f.sections[t.sect]?).any fun m => m.flags &&& 0x10 != 0 &&
    match (if packed (filled b m (label b f m)) then LinkFinish.expand (filled b m (label b f m)) else .ok (filled b m (label b f m))) with
    | .ok w => decide (w.size < addend)
    | .error _ => false

theorem strayRow_iff {b f symbol addend} : strayRow b f symbol addend = true ↔ ∃ t, f.symbols[symbol]? = some t ∧ t.kind = 3 ∧ ∃ m, f.sections[t.sect]? = some m ∧
    m.flags &&& 0x10 ≠ 0 ∧ ∃ w, (if packed (filled b m (label b f m)) then LinkFinish.expand (filled b m (label b f m)) else .ok (filled b m (label b f m))) = .ok w ∧
      w.size < addend := by
  unfold strayRow
  simp only [Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => ?_
  split <;> rename_i e <;> simp [e]

def strayFile (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Bool :=
  f.sections.toList.any fun r => r.relocations && (f.sections[r.info]?).any fun s => s.flags &&& 2 == 0 &&
    (r.kind == 4 && ((List.range (r.size/24)).map fun i => StaticRelocations.row b (r.start+24*i)).any (fun x => strayRow b f x.symbol x.addend) ||
      match StaticRelocations.records b f r with | .ok rs => rs.any (fun x => strayRow b f x.symbol x.addend) | .error _ => false)

theorem strayFile_iff {b f} : strayFile b f = true ↔ Strays b f := by
  unfold strayFile Strays
  simp only [List.any_eq_true,Array.mem_toList_iff,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq,Bool.or_eq_true,strayRow_iff]
  refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro (⟨k,x,mem,far⟩ | h)
    · exact ⟨_,.inl ⟨k,rfl⟩,x,mem,far⟩
    · split at h
      · rename_i rs e; obtain ⟨x,mem,far⟩ := List.any_eq_true.mp h; exact ⟨rs,.inr e,x,mem,strayRow_iff.mp far⟩
      · cases h
  · rintro ⟨rs,⟨k,rfl⟩ | e,x,mem,far⟩
    · exact .inl ⟨k,x,mem,far⟩
    · exact .inr (by rw [e]; exact List.any_eq_true.mpr ⟨x,mem,strayRow_iff.mpr far⟩)
end LinkReference.Equivalence
