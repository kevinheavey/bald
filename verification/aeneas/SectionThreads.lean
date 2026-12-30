import SectionKinds

/-! The turns of Bald's loop that change an access to a thread-local variable, for `Steps`. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference.TlsLower
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {stop : Std.Usize} {old : List Std.U8}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v a : Std.I64} {l : L} {i j : Std.Usize} {m : Nat}

/-- What such a turn has done: it changed a section that was still as the input there. -/
def Ran (I : Bool) (i : ApplyInput (σ := σ)) (kind : tls.Kind) (pair : Bool) (old : List Std.U8) (part : Nat × Nat) (u : Slice Std.U8) : Prop :=
  ∃ s : Slice Std.U8, Apply.Roomy s ∧ s.val.length = old.length ∧ Same part s.val old ∧ tls.apply I s i kind = ok (.Ok pair, u)

/-- The new code of an access changes only its own bytes. -/
theorem replaced_rest {l : List Std.U8} {f : Form} {off : Nat} {x : Int} (sound : ThreadWritten.Sound f) {q : Nat} (out : Outside (off-f.back,f.code.length) q) :
    (Apply.replaced l f off x)[q]? = l[q]? := by
  unfold Outside at out
  dsimp only at out
  have long : (Apply.codes f.code).length = f.code.length := by simp [Apply.codes]
  unfold Apply.replaced
  cases h : f.imm with
  | none => dsimp only; rw [Apply.edited,ite_eq_right (by omega)]
  | some m =>
    have := (sound.field m h).2
    dsimp only
    rw [Apply.edited,ite_eq_right (by rw [Apply.little_length]; omega),Apply.edited,ite_eq_right (by omega)]

theorem replaced_length {l : List Std.U8} {f : Form} {off : Nat} {x : Int} : (Apply.replaced l f off x).length = l.length := by
  unfold Apply.replaced
  cases f.imm <;> simp [Apply.edited_length]

/-- The dispatcher sends the codes of these accesses to `tls::apply`. -/
theorem thread_kind (I : Bool) {s : Slice Std.U8} {i : ApplyInput (σ := σ)} (big : Apply.Roomy s) (room : i.off.val+4 ≤ s.val.length) :
    (i.rtype.val = 19 → apply I s i = tls.apply I s i .GeneralDynamic) ∧ (i.rtype.val = 20 → apply I s i = tls.apply I s i .LocalDynamic) ∧
    (i.rtype.val = 22 ∨ i.rtype.val = 44 ∨ i.rtype.val = 50 → apply I s i = tls.apply I s i .GotTpOffset) ∧
    (i.rtype.val = 34 ∨ i.rtype.val = 45 → apply I s i = tls.apply I s i .Descriptor) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have word := Apply.code h (by decide); enter word big room
  · have word := Apply.code h (by decide); enter word big room
  · rcases h with h | h | h <;> have word := Apply.code h (by decide) <;> enter word big room
  · rcases h with h | h <;> have word := Apply.code h (by decide) <;> enter word big room

theorem call_kind (I : Bool) {s : Slice Std.U8} {i : ApplyInput (σ := σ)} (big : Apply.Roomy s) (room : i.off.val+2 ≤ s.val.length) (h : i.rtype.val = 35) :
    apply I s i = tls.apply I s i .DescriptorCall := by
  have word := Apply.code h (by decide); enter word big room

/-- **One turn that changes an access.** `go` follows from the theorems in `ThreadWritten`. -/
theorem thread_step {pair : Bool} {part : Nat × Nat} {kind : tls.Kind} (at_ : bald_reloc_records.Relocations.at relas i = ok r) (p : Apply.Goes M look l S r t n k v a)
    (kinds : t.val = 19 ∨ t.val = 20 ∨ t.val = 22 ∨ t.val = 34 ∨ t.val = 35 ∨ t.val = 44 ∨ t.val = 45 ∨ t.val = 50) (next : j.val = i.val+1+pair.toNat) (room : part.1+part.2 ≤ old.length) (inside : k.val ≤ old.length)
    (sent : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → apply I s (Apply.input S r t n k v a) = tls.apply I s (Apply.input S r t n k v a) kind)
    (go : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same part s.val old → ∃ u : Slice Std.U8, tls.apply I s (Apply.input S r t n k v a) kind = ok (.Ok pair, u) ∧
      u.val.length = s.val.length ∧ ∀ q, Outside part q → u.val[q]? = s.val[q]?) :
    Step M D I look S relas old i j l l ⟨m,pair,part,Left (Ran I (Apply.input S r t n k v a) kind pair old part) old part⟩ := by
  have codes : t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32 ∧ t ≠ bald_elf_types.R_X86_64_32 := by
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_PC32,bald_elf_types.R_X86_64_PLT32,bald_elf_types.R_X86_64_32] at kinds
  refine changed at_ p ⟨codes.1,codes.2.1,codes.2.2.1⟩ codes.2.2.2 next room inside fun s big size same => ?_
  obtain ⟨u,run,long,rest⟩ := go s big size same
  exact ⟨u,by rw [sent s big size]; exact run,by omega,rest,s,big,size,same,run⟩

/-- **Such a turn is right**, if the access is: `access` follows from the same theorems, for the section that Bald changed. -/
theorem thread_changed {c : Case} {base file p at' : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {l' : List Std.U8} {pair : Bool} {part : Nat × Nat} {kind : tls.Kind}
    {i : ApplyInput (σ := σ)} (holds : Left (Ran I i kind pair old part) old part l') (room : part.1+part.2 ≤ old.length)
    (near : c.near base l'.length = some p) (bytes : ∀ q (h : q < l'.length), Relr.Elf.bytes c.bytes (p+q) = l'[q].val) (constant : c.constant (base+part.1) part.2 5 = true)
    (thread : Case.threadCode d.relocs[at']!.code = true) (starts : part.1 ≤ d.relocs[at']!.offset)
    (access : ∀ s u : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same part s.val old → tls.apply I s i kind = ok (.Ok pair, u) →
      Code c (base+part.1) (((u.val.drop part.1).take part.2).map (·.val)) →
      ∃ t, c.access base file d d.relocs[at']! d.relocs[at'+1]? start_ = some t ∧ t.ok = true ∧ t.change = part ∧ t.joined = pair ∧
        (t.descriptor = none ∨ t.descriptor = some (keeps (c.link.key file d.relocs[at']!.symbol)))) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old l' ⟨at',pair,part,holds'⟩ := by
  obtain ⟨u,_,size,same,s,big,size',fresh,run⟩ := holds
  have code := code_in near bytes (lo := part.1) (m := part.2) (by omega) constant
  rw [← window same (Nat.le_refl _) (Nat.le_refl _)] at code
  refine ⟨part,Nat.le_refl _,starts,Nat.le_refl _,fun _ => rfl,fun q low high out => by unfold Outside at out; dsimp only at low high; omega,?_⟩
  unfold SectionMeans.Good
  dsimp only
  rw [ite_eq_left thread]
  exact access s u big size' fresh run code

omit [Foreign σ] [ForeignCalls σ] in
/-- **The call of a descriptor that stays is right** as it is. Its two bytes belong to no field, so its turn (`thread_step` with `Apply.descriptor_call_kept`) leaves them. -/
theorem call_right {c : Case} {base file p at' k : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {u : List Std.U8} (code : d.relocs[at']!.code = 35) (offset : d.relocs[at']!.offset = k)
    (kept : keeps (c.link.key file d.relocs[at']!.symbol) = true) (near : c.near base u.length = some p) (bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val)
    (room : k+2 ≤ u.length) (call : (u.drop k).take 2 = Apply.codes [0xff,0x10]) (same : Same (k,2) u old) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old u ⟨at',false,(k,2),holds'⟩ := by
  refine ⟨(k,0),Nat.le_refl _,Nat.le_of_eq offset.symm,by dsimp only; omega,fun other => absurd code other,fun q low high _ => same q low high,?_⟩
  unfold SectionMeans.Good
  dsimp only
  rw [code,ite_eq_left (by decide)]
  have there : c.has (base+d.relocs[at']!.offset) [0xff,0x10] = true := by
    unfold Case.has
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    rw [offset,show c.near (base+k) [0xff,0x10].length = some (p+k) from Relr.Mapping.mapRange_subrange c.file.read.layout near k 2 (by omega) (by omega)]
    rw [Option.any_some,beq_iff_eq]
    have one : u[k]? = some (Apply.byte 0xff) := by have := congrArg (·[0]?) call; simpa [List.getElem?_take,List.getElem?_drop,Apply.codes] using this
    have two : u[k+1]? = some (Apply.byte 0x10) := by have := congrArg (·[1]?) call; simpa [List.getElem?_take,List.getElem?_drop,Apply.codes] using this
    have b0 := bytes k (by omega)
    have b1 := bytes (k+1) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at one two
    rw [Option.some.inj one,GotWritten.byte_is] at b0
    rw [Option.some.inj two,GotWritten.byte_is] at b1
    simp [List.range_succ,b0,show p+k+1 = p+(k+1) by omega,b1]
  obtain ⟨t,access,ok_,change,joined,kind⟩ := ThreadRelax.descriptor_call (next := d.relocs[at'+1]?) (from_ := start_) (file := file) code there
  exact ⟨t,access,ok_,by rw [change,offset],joined,.inr (by rw [kind,kept])⟩

#print axioms call_right
#print axioms thread_kind
#print axioms call_kind
#print axioms thread_step
#print axioms thread_changed
end Steps
