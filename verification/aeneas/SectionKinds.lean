import SectionRight
import ApplyMerged
import ApplyGoes
import GotGoes
import ThreadWritten
import FileRows

/-! The turns of Bald's loop for the relocations whose instruction it changes, for `Steps`. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning SystemLink.Stages
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {stop : Std.Usize} {old : List Std.U8}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v a : Std.I64} {l : L} {i j : Std.Usize} {m : Nat}

/-- `l` has in this part what a section has of which `Q` holds. -/
def Left (Q : Slice Std.U8 → Prop) (old : List Std.U8) (part : Nat × Nat) (l : List Std.U8) : Prop := ∃ t : Slice Std.U8, t.val.length = old.length ∧ l.length = old.length ∧ Same part t.val l ∧ Q t

omit [ForeignCalls σ] in
/-- Only absolute words of 4 and 8 bytes have a path of their own. -/
theorem direct_no {s : Slice Std.U8} (rec : Apply.Record S r t n k) (wide : t ≠ bald_elf_types.R_X86_64_64) (narrow : t ≠ bald_elf_types.R_X86_64_32) :
    row.Section.direct S s r = ok (false, s) := by
  by_cases on_ : S.direct_words = true
  · have w : (t != bald_elf_types.R_X86_64_64) = true := by simpa using wide
    have d : (t != bald_elf_types.R_X86_64_32) = true := by simpa using narrow
    simp only [row.Section.direct,on_,rec.type,w,d,bind_ok,ite_true]
  · simp only [row.Section.direct,on_,ite_false,Bool.false_eq_true]

/-- **One turn for a relocation that is not an ordinary field.** `run` says what `apply` does to a section whose bytes in `part` are the ones of the input. -/
theorem changed {pair : Bool} {part : Nat × Nat} {Q : Slice Std.U8 → Prop} (at_ : bald_reloc_records.Relocations.at relas i = ok r) (p : Apply.Goes M look l S r t n k v a)
    (code : t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32) (narrow : t ≠ bald_elf_types.R_X86_64_32)
    (next : j.val = i.val+1+pair.toNat) (room : part.1+part.2 ≤ old.length) (inside : k.val ≤ old.length)
    (run : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same part s.val old →
      ∃ u : Slice Std.U8, apply I s (Apply.input S r t n k v a) = ok (.Ok pair, u) ∧ u.val.length = old.length ∧ (∀ q, Outside part q → u.val[q]? = s.val[q]?) ∧ Q u) :
    Step M D I look S relas old i j l l ⟨m,pair,part,Left Q old part⟩ where
  next := next
  room := room
  local_ := fun _ size same ⟨t,long,_,is,holds⟩ => ⟨t,long,size,fun q low high => (is q low high).trans (same q low high),holds⟩
  run := fun s big size fresh => by
    obtain ⟨u,go,long,rest,holds⟩ := run s big size fresh
    exact ⟨r,u,at_,long,rest,⟨u,long,long,fun _ _ _ => rfl,holds⟩,.inr ⟨direct_no p.toRecord code.1 narrow,p.row D I false s u _ (by omega) (Apply.store_applied M I p.toRecord code go)⟩⟩

/-- A part of a section is code in the file for good. -/
theorem code_in {c : Case} {base p lo m : Nat} {l : List Std.U8} (near : c.near base l.length = some p) (bytes : ∀ q (h : q < l.length), Relr.Elf.bytes c.bytes (p+q) = l[q].val)
    (inside : lo+m ≤ l.length) (constant : c.constant (base+lo) m 5 = true) : Code c (base+lo) (((l.drop lo).take m).map (·.val)) := by
  have size : (((l.drop lo).take m).map (·.val)).length = m := by simp; omega
  refine ⟨⟨p+lo,fun k n some_ fits => ?_,fun k lt => ?_⟩,fun k n some_ fits => ?_⟩
  · rw [size] at fits
    unfold Case.near View.offset at near ⊢
    rw [show base+lo+k = base+(lo+k) by omega,show p+lo+k = p+(lo+k) by omega]
    exact Relr.Mapping.mapRange_subrange c.file.read.layout near (lo+k) n (by omega) (by omega)
  · rw [size] at lt
    rw [show p+lo+k = p+(lo+k) by omega,bytes (lo+k) (by omega)]
    simp
  · rw [size] at fits
    exact FileRows.constant_part constant some_ fits

omit [Foreign σ] [ForeignCalls σ] in
theorem window {part : Nat × Nat} {l m : List Std.U8} (same : Same part l m) {lo k : Nat} (low : part.1 ≤ lo) (high : lo+k ≤ part.1+part.2) : (l.drop lo).take k = (m.drop lo).take k := by
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_take,List.getElem?_take]
  split
  · rw [List.getElem?_drop,List.getElem?_drop]; exact same _ (by omega) (by omega)
  · rfl

/-! ## Uses of the GOT -/

/-- The part of the section that belongs to such a relocation. -/
def got_part (t : Std.U32) (k : Std.Usize) : Nat × Nat := (k.val-GotWritten.reach t.val,GotWritten.reach t.val+4)

omit [ForeignCalls σ] in
/-- A section that is as the input at the instruction, in the words of `Apply`. -/
theorem fresh_of {i : ApplyInput (σ := σ)} {s : Slice Std.U8} {m b : Nat} (same : Same (i.off.val-m,b) s.val old) (some_ : m < b) (src : ∀ q ≤ m, old[i.off.val-q]? = i.src.val[i.rela.r_offset.val-q]?) :
    Apply.Fresh s i m := fun q le _ => by
  rw [← src q le]
  exact same _ (by dsimp only; omega) (by dsimp only; omega)

/-- **One turn that relaxes a use of the GOT.** `first` says that Bald does relax it, for a section that is as the input there. -/
theorem got_step (at_ : bald_reloc_records.Relocations.at relas i = ok r) (p : Apply.Goes M look l S r t n k v a) (kinds : t.val = 9 ∨ t.val = 41 ∨ t.val = 42 ∨ t.val = 43)
    (named : ∃ target, Apply.Named (Apply.input S r t n k v a) target) (next : j.val = i.val+1) (flat : r.r_offset.val = k.val) (start : GotWritten.reach t.val ≤ k.val) (room : k.val+4 ≤ old.length)
    (src : ∀ q ≤ GotWritten.reach t.val, old[k.val-q]? = S.src.val[k.val-q]?) (map : ∀ b, t.val = 43 → GotWritten.old (Apply.input S r t n k v a) 3 = some b → b < 128)
    {s₀ t₀ : Slice Std.U8} (room₀ : k.val+4 ≤ s₀.val.length) (first : Apply.Relaxed s₀ (Apply.input S r t n k v a) true t₀) :
    Step M D I look S relas old i j l l ⟨m,false,got_part t k,Left (fun u => ∃ s : Slice Std.U8, s.val.length = old.length ∧ Same (got_part t k) s.val old ∧
      Apply.Relaxed s (Apply.input S r t n k v a) true u) old (got_part t k)⟩ := by
  have codes : t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32 ∧ t ≠ bald_elf_types.R_X86_64_32 := by
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> simp [bald_elf_types.R_X86_64_64,bald_elf_types.R_X86_64_PC32,bald_elf_types.R_X86_64_PLT32,bald_elf_types.R_X86_64_32] at kinds
  refine changed at_ p ⟨codes.1,codes.2.1,codes.2.2.1⟩ codes.2.2.2 (by simpa using next) (by unfold got_part; dsimp only; omega) (by omega) fun s big size same => ?_
  have fresh : Apply.Fresh s (Apply.input S r t n k v a) (GotWritten.reach t.val) :=
    fresh_of (i := Apply.input S r t n k v a) same (by omega) fun q le => by rw [show (Apply.input S r t n k v a).rela.r_offset.val = k.val from flat]; exact src q le
  obtain ⟨u,done,long,rest⟩ := GotWritten.goes first room₀ flat map fresh (by rw [size]; exact room)
  refine ⟨u,(GotWritten.relaxed_field I kinds big named done fresh (by rw [size]; exact room)).1,by omega,fun q out => ?_,s,size,same,done⟩
  refine rest q ?_
  unfold Outside got_part at out
  dsimp only at out
  change q+GotWritten.reach t.val < k.val ∨ k.val+4 ≤ q
  omega

/-- **Such a turn is right**, if the file has the section and nothing changes the instruction later. -/
theorem got_right {c : Case} {base file p Sym : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {l' : List Std.U8} {at' : Nat}
    (kinds : t.val = 9 ∨ t.val = 41 ∨ t.val = 42 ∨ t.val = 43) (flat : r.r_offset.val = k.val) (start : GotWritten.reach t.val ≤ k.val) (room : k.val+4 ≤ old.length)
    (src : ∀ q ≤ GotWritten.reach t.val, old[k.val-q]? = S.src.val[k.val-q]?)
    (holds : Left (fun u => ∃ s : Slice Std.U8, s.val.length = old.length ∧ Same (got_part t k) s.val old ∧ Apply.Relaxed s (Apply.input S r t n k v a) true u) old (got_part t k) l')
    (site : ∀ s : Slice Std.U8, s.val.length = old.length → GotWritten.Site s (Apply.input S r t n k v a) base Sym d d.relocs[at']!) (fine : GotWritten.Fine (Apply.input S r t n k v a) c file Sym d d.relocs[at']!)
    (near : c.near base l'.length = some p) (bytes : ∀ q (h : q < l'.length), Relr.Elf.bytes c.bytes (p+q) = l'[q].val)
    (constant : c.constant (base+(got_part t k).1) (got_part t k).2 5 = true) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old l' ⟨at',false,got_part t k,holds'⟩ := by
  obtain ⟨u,long,size,same,s,size',fresh_,done⟩ := holds
  have site := site s size'
  have fresh : Apply.Fresh s (Apply.input S r t n k v a) (GotWritten.reach t.val) :=
    fresh_of (i := Apply.input S r t n k v a) fresh_ (by omega) fun q le => by rw [show (Apply.input S r t n k v a).rela.r_offset.val = k.val from flat]; exact src q le
  have code := code_in near bytes (lo := (got_part t k).1) (m := (got_part t k).2) (by unfold got_part; dsimp only; omega) constant
  rw [← window same (Nat.le_refl _) (Nat.le_refl _)] at code
  have filed : GotWritten.Filed c base u k.val t.val := by
    unfold GotWritten.Filed GotWritten.There
    unfold got_part GotWritten.reach at code
    unfold GotWritten.reach at start
    split
    · next h => rw [ite_eq_left h] at code start; dsimp only at code; rwa [show base+k.val-3 = base+(k.val-3) by omega]
    · next h => rw [ite_eq_right h] at code start; dsimp only at code; rwa [show base+k.val-2 = base+(k.val-2) by omega]
  obtain ⟨back,which,field,rest⟩ := GotWritten.right (fit := .signed) site fresh fine done filed
  have offset : d.relocs[at']!.offset = k.val := site.offset
  have type_ : d.relocs[at']!.code = t.val := site.code
  have le : back ≤ GotWritten.reach t.val := by
    have := GotWritten.reach_two t.val
    rcases which with h | h
    · omega
    · exact Nat.le_of_eq h
  refine ⟨(d.relocs[at']!.offset-back,back+4),?_,Nat.sub_le _ _,?_,fun _ => ?_,?_,?_⟩
  · unfold got_part; dsimp only; omega
  · unfold got_part; dsimp only; omega
  · unfold got_part; dsimp only; omega
  · intro q low high out
    rw [← same q low high,rest q (by unfold Outside at out; dsimp only at out; change q+back < k.val ∨ k.val+4 ≤ q; omega)]
    exact fresh_ q low high
  · unfold SectionMeans.Good
    dsimp only
    have plain : Case.threadCode d.relocs[at']!.code = false := by rw [type_]; rcases kinds with h | h | h | h <;> rw [h] <;> rfl
    rw [ite_eq_right (by rw [plain]; decide)]
    refine ⟨rfl,_,?_,field⟩
    rw [type_]
    rcases kinds with h | h | h | h <;> rw [h] <;> rfl

#print axioms changed
#print axioms got_step
#print axioms got_right
end Steps
