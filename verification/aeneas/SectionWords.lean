import SectionRight
import ApplySection
import FieldsWritten
import SectionKinds

/-! The turns of Bald's loop for the relocations whose instruction stays, for `Steps`: they write one field. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning SystemLink.Stages
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {stop : Std.Usize} {old : List Std.U8}
variable {l l1 : L} {i j : Std.Usize} {m : Nat}

/-- The bytes of the field. -/
def word (x : Apply.Known) : List Std.U8 := Apply.little x.rule.width (CoreLink.Patch.word x.rule.width (x.rule.value.compute x.meaning x.addend.val x.address))

/-- The section has the field, and the `lead` bytes before it are still those of the input. -/
def Field (x : Apply.Known) (lead : Nat) (old l : List Std.U8) : Prop := l.length = old.length ∧ (l.drop x.offset.val).take x.rule.width = word x ∧
  ∀ q, x.offset.val-lead ≤ q → q < x.offset.val → l[q]? = old[q]?

theorem stored_word {x : Apply.Known} (known : X86.rule x.type.val = some x.rule) {b : Nat} (small : b < 2^(8*x.rule.width)) :
    Apply.stored x.rule x.meaning x.addend.val x.address b = word x := by
  obtain ⟨is,le⟩ := FieldsWritten.whole known
  unfold word
  generalize x.rule.value = value at *
  generalize x.rule.width = w at *
  generalize x.rule.fit = fit at *
  rw [is]
  exact Apply.stored_whole value w le fit _ _ _ _ small

/-- **One turn that writes a field.** Bald may look at `lead` bytes before the field, to see that the instruction stays. `turn` is what the loop does with a section that has them. -/
theorem word_turn {x : Apply.Known} (lead : Nat) (at_ : bald_reloc_records.Relocations.at relas i = ok x.rela) (known : X86.rule x.type.val = some x.rule)
    (turn : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same (x.offset.val-lead,x.rule.width+lead) s.val old →
      ∃ u : Slice Std.U8, u.val = s.val.setSlice! x.offset.val (Apply.stored x.rule x.meaning x.addend.val x.address
        (SystemLink.Machine.x86.read (LinkBytes.bytes s.val) x.offset.val x.rule.width)) ∧ (row.Section.direct S s x.rela = ok (true, u) ∧ l1 = l ∨
          row.Section.direct S s x.rela = ok (false, s) ∧ row.Section.row M D I look S l false s x.rela = ok (.Ok false, l1, false, u)))
    (next : j.val = i.val+1) (start : lead ≤ x.offset.val) (room : x.offset.val+x.rule.width ≤ old.length) :
    Step M D I look S relas old i j l l1 ⟨m,false,(x.offset.val-lead,x.rule.width+lead),Field x lead old⟩ where
  next := by simpa using next
  room := by dsimp only; omega
  local_ := fun {u v} _ size same ⟨_,field,before⟩ => by
    refine ⟨size,?_,fun q low high => ?_⟩
    · rw [← field]; exact (window same (by dsimp only; omega) (by dsimp only; omega)).symm
    · rw [← before q low high]; exact (same q (by dsimp only; omega) (by dsimp only; omega)).symm
  run := fun s big size fresh => by
    obtain ⟨u,is,way⟩ := turn s big size fresh
    have w : (word x).length = x.rule.width := Apply.little_length ..
    rw [stored_word known (Apply.number_small _ _ _ (by rw [size]; exact room))] at is
    have long : u.val.length = old.length := by rw [is,Apply.edited_length,size]
    refine ⟨x.rela,u,at_,long,fun q out => ?_,⟨long,?_,fun q low high => ?_⟩,?_⟩
    · rw [is,Apply.edited,ite_eq_right (by unfold Outside at out; dsimp only at out; omega)]
    · apply List.ext_getElem?
      intro q
      rw [List.getElem?_take]
      split
      · rw [List.getElem?_drop,is,Apply.edited,ite_eq_left ⟨by omega,by omega,by omega⟩]
        congr 1; omega
      · rw [List.getElem?_eq_none (by omega)]
    · rw [is,Apply.edited,ite_eq_right (by omega)]
      exact fresh q (by dsimp only; omega) (by dsimp only; omega)
    · rcases way with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl ⟨a,rfl,b⟩
      · exact .inr ⟨a,b⟩

/-- For a symbol of this file, one that nobody defines, or one in a merged section. -/
theorem word_step {x : Apply.Known} (lead : Nat) (at_ : bald_reloc_records.Relocations.at relas i = ok x.rela) (same : S.values.val.length = S.symbol_flags.val.length)
    (known : X86.rule x.type.val = some x.rule) (reads : Apply.Reads M look S x l l1)
    (finds : ∀ s : Slice Std.U8, s.val.length = old.length → Same (x.offset.val-lead,x.rule.width+lead) s.val old →
      Apply.Finds s (Apply.input S x.rela x.type x.symbol x.offset x.value x.addend) x.meaning x.type.val)
    (place : Apply.At (Apply.input S x.rela x.type x.symbol x.offset x.value x.addend).place x.address) (holds : x.rule.holds x.field.value = true) (next : j.val = i.val+1)
    (start : lead ≤ x.offset.val) (room : x.offset.val+x.rule.width ≤ old.length) :
    Step M D I look S relas old i j l l1 ⟨m,false,(x.offset.val-lead,x.rule.width+lead),Field x lead old⟩ :=
  word_turn lead at_ known (fun s big size fresh => Apply.known_turn D I false same known (finds s size fresh) place (by rw [size]; exact room) reads holds big) next start room

/-- For any operands, such as the entry of the PLT for a function of a library. -/
theorem goes_step {x : Apply.Known} (lead : Nat) (at_ : bald_reloc_records.Relocations.at relas i = ok x.rela) (same : S.values.val.length = S.symbol_flags.val.length)
    (known : X86.rule x.type.val = some x.rule) (goes : Apply.Goes M look l S x.rela x.type x.symbol x.offset x.value x.addend)
    (finds : ∀ s : Slice Std.U8, s.val.length = old.length → Same (x.offset.val-lead,x.rule.width+lead) s.val old →
      Apply.Finds s (Apply.input S x.rela x.type x.symbol x.offset x.value x.addend) x.meaning x.type.val)
    (place : Apply.At (Apply.input S x.rela x.type x.symbol x.offset x.value x.addend).place x.address) (holds : x.rule.holds x.field.value = true) (next : j.val = i.val+1)
    (start : lead ≤ x.offset.val) (room : x.offset.val+x.rule.width ≤ old.length) :
    Step M D I look S relas old i j l l ⟨m,false,(x.offset.val-lead,x.rule.width+lead),Field x lead old⟩ :=
  word_turn lead at_ known (fun s big size fresh => by
    obtain ⟨u,is,way⟩ := goes.field D I false same x.meaning x.address _ known (finds s size fresh) place holds (Apply.number_small _ _ _ (by rw [size]; exact room)) big (by rw [size]; exact room)
    exact ⟨u,is,way.imp_left (⟨·,rfl⟩)⟩) next start room

/-- **One turn that writes a word of 8 bytes**, whatever number it is: it can be one that the loader replaces. -/
theorem pointer_step {r : bald_elf_abi.Rela} {n : Std.U32} {k : Std.Usize} {v a : Std.I64} (at_ : bald_reloc_records.Relocations.at relas i = ok r) (same : S.values.val.length = S.symbol_flags.val.length)
    (goes : Apply.Goes M look l S r bald_elf_types.R_X86_64_64 n k v a) (found : ∃ b, S.layout.applied_symbolic_word S.obj S.resolution S.job (UScalar.cast .Usize n) = ok b) (next : j.val = i.val+1)
    (room : k.val+8 ≤ old.length) : Step M D I look S relas old i j l l ⟨m,false,(k.val,8),fun _ => True⟩ where
  next := by simpa using next
  room := room
  local_ := fun _ _ _ _ => trivial
  run := fun s big size _ => by
    have wrote : ∀ {u : Slice Std.U8} {w : Nat}, u.val = s.val.setSlice! k.val (Apply.little 8 w) → u.val.length = old.length ∧ ∀ q, Outside (k.val,8) q → u.val[q]? = s.val[q]? := fun {u w} is =>
      ⟨by rw [is,Apply.edited_length,size],fun q out => by rw [is,Apply.edited,ite_eq_right (by unfold Outside at out; dsimp only at out; rw [Apply.little_length]; omega)]⟩
    rcases Apply.direct_field (s := s) goes.toRecord same (goes.direct (.inl rfl)) goes.addend with no | ⟨u,run,direct⟩
    · obtain ⟨u,w,put,is⟩ : ∃ (u : Slice Std.U8) (w : Nat), row.Section.store M I S s r k n ⟨v,a⟩ = ok (.Ok false,u) ∧ u.val = s.val.setSlice! k.val (Apply.little 8 w) := by
        obtain ⟨b,found⟩ := found
        exact Apply.pointer_stored M I goes.toRecord found big (by rw [size]; exact room)
      obtain ⟨long,rest⟩ := wrote is
      exact ⟨r,u,at_,long,rest,trivial,.inr ⟨no,goes.row D I false s u _ (by omega) put⟩⟩
    · have is : ∃ w, u.val = s.val.setSlice! k.val (Apply.little 8 w) := by
        rcases direct with ⟨_,is⟩ | ⟨e,_⟩
        · exact ⟨_,is⟩
        · exact absurd e (by simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_32])
      obtain ⟨w,is⟩ := is
      obtain ⟨long,rest⟩ := wrote is
      exact ⟨r,u,at_,long,rest,trivial,.inl ⟨run,rfl,rfl⟩⟩

omit [Foreign σ] [ForeignCalls σ] in
/-- **Such a word is right** if it points to the symbol once the file is loaded. -/
theorem pointer_right {c : Case} {base file at' : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {k : Nat} {u : List Std.U8} (code : d.relocs[at']!.code = 1) (offset : d.relocs[at']!.offset = k) {p : Nat}
    (near : c.near base u.length = some p) (room : k+8 ≤ u.length)
    (points : c.points (base+k) (c.link.key file d.relocs[at']!.symbol) d.relocs[at']!.addend = true) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old u ⟨at',false,(k,8),holds'⟩ := by
  refine ⟨(k,8),Nat.le_refl _,Nat.le_of_eq offset.symm,Nat.le_refl _,fun _ => rfl,fun q low high out => by unfold Outside at out; dsimp only at low high out; omega,?_⟩
  unfold SectionMeans.Good
  dsimp only
  rw [code,ite_eq_right (by decide)]
  refine ⟨rfl,_,rfl,?_⟩
  have number : c.number (base+d.relocs[at']!.offset) 8 = some (Relr.Elf.number c.bytes (p+k) 8) := by
    unfold Case.number
    rw [offset,show c.near (base+k) 8 = some (p+k) from Relr.Mapping.mapRange_subrange c.file.read.layout near k 8 (by omega) (by omega),Option.map_some]
  exact (FieldMeans.word number (by rw [offset]; exact points)).trans (by rw [offset])

omit [Foreign σ] [ForeignCalls σ] in
/-- The file has the number of the field. -/
theorem Field.number {x : Apply.Known} {lead : Nat} {u : List Std.U8} (field : Field x lead old u) (known : X86.rule x.type.val = some x.rule) {c : Case} {base p : Nat}
    (near : c.near base u.length = some p) (bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val) (room : x.offset.val+x.rule.width ≤ old.length) :
    c.number (base+x.offset.val) x.rule.width = some (CoreLink.Patch.word x.rule.width (x.rule.value.compute x.meaning x.addend.val x.address)) := by
  obtain ⟨size,is,_⟩ := field
  have w : (word x).length = x.rule.width := Apply.little_length ..
  have some_ : 0 < x.rule.width := by
    generalize x.rule = rule at *
    generalize x.type.val = n at *
    unfold X86.rule at known
    split at known <;> cases known <;> decide
  have there : FieldsWritten.Stored c (base+x.offset.val) (word x) := by
    refine ⟨p+x.offset.val,?_,fun q lt => ?_⟩
    · rw [w]
      exact Relr.Mapping.mapRange_subrange c.file.read.layout near x.offset.val x.rule.width (by omega) (by omega)
    · rw [w] at lt
      rw [show p+x.offset.val+q = p+(x.offset.val+q) by omega,bytes _ (by omega)]
      congr 1
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,← is,List.getElem?_take_of_lt lt,List.getElem?_drop]
  rw [FieldsWritten.stored_number there]
  refine congrArg some (Nat.mod_eq_of_lt ?_)
  unfold CoreLink.Patch.word
  generalize x.rule.value.compute x.meaning x.addend.val x.address = v
  have := Int.emod_lt_of_pos v (b := ((2^(8*x.rule.width) : Nat) : Int)) (by exact_mod_cast Nat.two_pow_pos _)
  have := Int.emod_nonneg v (b := ((2^(8*x.rule.width) : Nat) : Int)) (by have := Nat.two_pow_pos (8*x.rule.width); omega)
  omega

omit [Foreign σ] [ForeignCalls σ] in
/-- **Such a turn is right**, if the relocation is not for a thread-local variable: `meaning` has values that the claim allows. The claim also wants that the instruction of a load
from the GOT is still there. -/
theorem word_right {c : Case} {base file p at' : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {x : Apply.Known} {lead : Nat} {u : List Std.U8} (field : Field x lead old u)
    (known : X86.rule x.type.val = some x.rule) (plain : Case.threadCode x.type.val = false) (start : lead ≤ x.offset.val) (room : x.offset.val+x.rule.width ≤ old.length)
    (code : d.relocs[at']!.code = x.type.val) (addend : d.relocs[at']!.addend = x.addend.val) (offset : d.relocs[at']!.offset = x.offset.val) (address : x.address = base+x.offset.val)
    (holds : x.rule.holds x.field.value = true) (data : ∀ q (h : q < old.length), Relr.Elf.bytes d.data q = old[q].val) (loads : x.rule.value = .slotRelative .address → 2 ≤ lead)
    (meant : (x.rule.value = .slotRelative .address → 2 ≤ x.offset.val → c.number (base+x.offset.val-2) 1 = some (Relr.Elf.bytes d.data (x.offset.val-2))) →
      FieldMeans.Meant c base file d d.relocs[at']! x.meaning x.rule)
    (near : c.near base u.length = some p) (bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val)
    (still : x.rule.value = .address ∧ x.rule.width = 8 ∨ c.file.still (base+x.offset.val) x.rule.width = true) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old u ⟨at',false,(x.offset.val-lead,x.rule.width+lead),holds'⟩ := by
  have number := field.number known near bytes room
  obtain ⟨size,_,before⟩ := field
  refine ⟨(x.offset.val,x.rule.width),by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,fun _ => by dsimp only; omega,fun q low high out => ?_,?_⟩
  · unfold Outside at out
    dsimp only at low high out
    exact before q low (by omega)
  · unfold SectionMeans.Good
    dsimp only
    rw [code,ite_eq_right (by rw [plain]; decide),← offset]
    refine ⟨rfl,_,known,FieldMeans.plain (m := x.meaning) (by rw [code]; exact known) (meant fun value _ => ?_) ?_ ?_ (by rw [offset]; exact still)⟩
    · have two := loads value
      unfold Case.number
      rw [show c.near (base+x.offset.val-2) 1 = some (p+(x.offset.val-2)) by
        rw [show base+x.offset.val-2 = base+(x.offset.val-2) by omega]
        exact Relr.Mapping.mapRange_subrange c.file.read.layout near (x.offset.val-2) 1 (by omega) (by omega),Option.map_some]
      have same := before (x.offset.val-2) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at same
      have here := bytes (x.offset.val-2) (by omega)
      rw [Option.some.inj same,← data] at here
      rw [← here]
      simp [Relr.Elf.number,Relr.Store.read,Relr.value]
    · rw [addend,offset,← address]; exact holds
    · rw [addend,offset,number,address]

omit [Foreign σ] [ForeignCalls σ] in
/-- The bytes before the field, in the words of `ThreadMeans`. -/
theorem Field.kept {c : Case} {base p at' : Nat} {d : Contribution} {x : Apply.Known} {lead : Nat} {u : List Std.U8} (field : Field x lead old u) (some_ : 0 < lead)
    (start : lead ≤ x.offset.val) (room : x.offset.val+x.rule.width ≤ old.length) (offset : d.relocs[at']!.offset = x.offset.val) (size : d.size = old.length)
    (data : ∀ q (h : q < old.length), Relr.Elf.bytes d.data q = old[q].val) (near : c.near base u.length = some p) (bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val) :
    ThreadMeans.Kept c base d d.relocs[at']! lead := by
  obtain ⟨long,_,before⟩ := field
  refine ⟨by rw [offset]; exact start,?_⟩
  rw [offset,ite_eq_left (by omega)]
  unfold Case.has
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  rw [List.length_map,List.length_range,show c.near (base+x.offset.val-lead) lead = some (p+(x.offset.val-lead)) by
    rw [show base+x.offset.val-lead = base+(x.offset.val-lead) by omega]
    exact Relr.Mapping.mapRange_subrange c.file.read.layout near (x.offset.val-lead) lead (by omega) (by omega)]
  rw [Option.any_some,beq_iff_eq]
  refine List.map_congr_left fun q mem => ?_
  have lt : q < lead := List.mem_range.mp mem
  have same := before (x.offset.val-lead+q) (by omega) (by omega)
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at same
  rw [show p+(x.offset.val-lead)+q = p+(x.offset.val-lead+q) by omega,bytes _ (by omega),data _ (by omega),Option.some.inj same]

/-- **A turn for a field of an access to a thread-local variable**, whose instruction stays, is right if the access is: `access` follows from the theorems in `ThreadMeans`. -/
theorem thread_right {c : Case} {base file p at' : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {x : Apply.Known} {lead : Nat} {u : List Std.U8} (field : Field x lead old u)
    (known : X86.rule x.type.val = some x.rule) (thread : Case.threadCode x.type.val = true) (start : lead ≤ x.offset.val)
    (room : x.offset.val+x.rule.width ≤ old.length) (code : d.relocs[at']!.code = x.type.val) (offset : d.relocs[at']!.offset = x.offset.val) (size : d.size = old.length)
    (data : ∀ q (h : q < old.length), Relr.Elf.bytes d.data q = old[q].val) (near : c.near base u.length = some p) (bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val)
    (access : (0 < lead → ThreadMeans.Kept c base d d.relocs[at']! lead) →
      c.number (base+x.offset.val) x.rule.width = some (CoreLink.Patch.word x.rule.width (x.rule.value.compute x.meaning x.addend.val x.address)) →
      ∃ t, c.access base file d d.relocs[at']! d.relocs[at'+1]? start_ = some t ∧ t.ok = true ∧ t.change = (x.offset.val,x.rule.width) ∧ t.joined = false ∧
        (t.descriptor = none ∨ t.descriptor = some (keeps (c.link.key file d.relocs[at']!.symbol)))) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old u ⟨at',false,(x.offset.val-lead,x.rule.width+lead),holds'⟩ := by
  refine ⟨(x.offset.val,x.rule.width),by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,fun _ => by dsimp only; omega,fun q low high out => ?_,?_⟩
  · unfold Outside at out
    dsimp only at low high out
    exact field.2.2 q low (by omega)
  · unfold SectionMeans.Good
    dsimp only
    rw [code,ite_eq_left thread]
    exact access (fun some_ => field.kept some_ start room offset size data near bytes) (field.number known near bytes room)

#print axioms word_step
#print axioms goes_step
#print axioms pointer_step
#print axioms pointer_right
#print axioms word_right
#print axioms thread_right
end Steps
