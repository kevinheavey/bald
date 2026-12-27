import DriverPcContentsRow

/-! Read the six actual atoms at arbitrary file and virtual addresses.
The two executable contributions use different file keys. -/
open Aeneas Aeneas.Std SystemLink SystemLink.Meaning FieldsWritten
open LinkReference.Equivalence.DriverPositiveExample.PC (case)
open DriverFieldTransfer DriverFieldTransfer.Controls
namespace DriverPcContents
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev audit (w : SystemLink.Meaning.Places) (f : File) : Case := ⟨case.program,w,f⟩

/-- Physical input for a one-byte initialized contribution. -/
structure ByteAt (c : Case) (a flags value : Nat) : Prop where
  access : c.view.allows flags a 1 = true
  mapped : ∃ p, c.near a 1 = some p ∧ Relr.Elf.bytes c.bytes p = value

variable {w : SystemLink.Meaning.Places} {f : File} {s d e : Nat}

/-- Separate reader observations allow the writer proofs to supply their
own mappings. No file adjacency is required. -/
structure Image (w : SystemLink.Meaning.Places) (f : File) (s d e : Nat) : Prop where
  left : w.base[(0,1)]? = some s
  right : w.base[(1,1)]? = some (s+8)
  dataA : w.base[(0,3)]? = some d
  dataB : w.base[(1,2)]? = some e
  small : s+8 < 2^64
  rx : f.view.allows 5 s 8 = true
  ret : ByteAt (audit w f) (s+8) 5 195
  first : ByteAt (audit w f) d 6 5
  second : ByteAt (audit w f) e 6 6

theorem dataAt (i : Nat) : (audit w f).data i = case.data i := rfl

theorem singleton {c : Case} {i base flags value : Nat}
    (obs : ByteAt c base flags value) (quiet : c.view.writes c.bytes = [])
    (lock : c.view.allows 5 base 1 = true → c.writable base 1 = false)
    (shape : let x := c.data i
             x.align = 1 ∧ x.size = 1 ∧ x.zero = false ∧ x.kind = 1 ∧ x.tls = false ∧
             x.relocs = #[] ∧ Relr.Elf.bytes x.data 0 = value ∧
             (4 ||| (if x.writes then 2 else 0) ||| if x.code then 1 else 0) = flags ∧
             (x.writes = true ∨ flags = 5)) : c.holds i base = true := by
  obtain ⟨align,size,stored,kind,tls,rows,byte,perm,closed⟩ := shape
  obtain ⟨access,p,near,same⟩ := obs
  have placed : SectionMeans.Placed c (c.data i) base p := by
    refine ⟨by rw [align]; exact Nat.mod_one _,stored,by rw [size]; exact near,by simp [Case.noted,kind],
      by simp [tls],by rw [perm,size]; exact access,?_⟩
    rcases closed with yes | rfl
    · exact .inl yes
    · exact .inr (.inl (by rw [size]; exact lock access))
  refine SectionMeans.holds (start := none) (keeps := fun _ => false)
    (joins := fun _ => false) (what := fun _ => (0,0)) placed (by simp [rows])
    (fun _ => rfl) (by simp [rows]) (fun _ _ => rfl) ?_ (by simp [quiet])
  intro j hj
  rw [size] at hj
  obtain rfl : j = 0 := by omega
  exact .inr (same.trans byte.symm)

/-- The LEA takes the address of the second object’s definition of f. -/
theorem reaches (right : w.base[(1,1)]? = some (s+8)) :
    FieldMeans.Reaches (audit w f) 0 text rel (s+8) := by
  let c := audit w f
  have where_ : c.place (c.link.key 0 2) = .inside 1 1 0 := input.2.2
  have direct : c.indirect (c.link.key 0 2) = false := by rfl
  have fixed : c.dynamic (c.link.key 0 2) = false := by rfl
  have plain : Case.mergeable c.link.source.files[1]!.sections[1]! = false := by
    change Case.mergeable case.link.source.files[1]!.sections[1]! = false
    kernel_rfl
  have notCall : [0xe8,0xe9].contains (Relr.Elf.bytes text.data (3-1)) = false := by rfl
  change FieldMeans.Reaches c _ _ _ _
  simp only [FieldMeans.Reaches,rel,notCall,Bool.and_false,Bool.false_and,Bool.false_eq_true,
    ite_false,Case.immobile,where_,Case.stands,fixed,direct,plain,Case.home,Nat.add_zero,
    Option.map_id_fun',id,beq_iff_eq]
  exact ⟨trivial,right⟩

theorem executable (h : Image w f s d e) (copy : Stored (audit w f) s resultBytes)
    (quiet : f.view.writes f.bytes = [])
    (lock : ∀ a n, f.view.allows 5 a n = true → (audit w f).writable a n = false) :
    (audit w f).holds 0 s = true ∧ (audit w f).holds 3 (s+8) = true := by
  let c := audit w f
  have size : (c.data 0).size = 8 := by change text.size = 8; kernel_rfl
  have ⟨p,near,_⟩ := copy
  have placed : SectionMeans.Placed c (c.data 0) s p := by
    rw [dataAt]
    refine ⟨?_,by kernel_rfl,?_,?_,?_,?_,.inr (.inl ?_)⟩
    · rw [show (case.data 0).align = 1 by kernel_rfl]; exact Nat.mod_one _
    · rw [show (case.data 0).size = 8 by kernel_rfl]; exact near
    · simp [Case.noted,show (case.data 0).kind = 1 by kernel_rfl]
    · simp [show (case.data 0).tls = false by kernel_rfl]
    · rw [show (case.data 0).size = 8 by kernel_rfl,
        show (case.data 0).writes = false by kernel_rfl,
        show (case.data 0).code = true by kernel_rfl]
      exact h.rx
    · rw [show (case.data 0).size = 8 by kernel_rfl]; exact lock _ _ h.rx
  have field : c.field s 0 text rel pc = some (3,4) := by
    apply FieldMeans.relative (S := s+8) (y := 1) (by decide) h.small
    · change (1 : Int) % 2^64 = (↑(s+8) + (-4) - ↑(s+3)) % 2^64
      omega
    · decide
    · decide
    · exact ⟨word copy,by change f.still _ _ = true; simp [File.still,quiet]⟩
    · exact reaches h.right
  constructor
  · refine single (s := src.val) (bs := Apply.little 4 1) placed quiet input.1 rfl ?_ rfl copy ?_
    · rw [size]
      exact input.2.1
    · exact field
  · apply singleton h.ret quiet (lock _ _)
    rw [dataAt]
    decide_cbv

#print axioms singleton
#print axioms reaches
#print axioms executable
end
end DriverPcContents
