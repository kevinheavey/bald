import ApplyImage
import FieldsWritten

/-! One ordinary PC32 in a static section. The caller indexes a share from zero,
but computes P from the section address. The scalar shortcut and the dispatcher
give the same slice. Publication of that slice is the boundary to the file reader. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_output_apply_x86_64_section.bald_output_apply_x86_64
open SystemLink SystemLink.Meaning FieldsWritten

namespace DriverFieldTransfer

abbrev pc : Rule := .whole .relative 4 .signed

/-- The subtraction in general, before the bounds test. -/
def localOff (r : bald_elf_abi.Rela) (start : Std.Usize) : Std.Usize :=
  core.num.Usize.wrapping_sub (UScalar.cast .Usize r.r_offset) start

theorem offset (r : bald_elf_abi.Rela) (start : Std.Usize)
    (lo : start.val ≤ r.r_offset.val) (hi : r.r_offset.val < UScalar.size .Usize) :
    (localOff r start).val = r.r_offset.val - start.val := by
  rw [localOff, core.num.Usize.wrapping_sub_val_eq, UScalar.cast_val_eq,
    Nat.mod_eq_of_lt (show r.r_offset.val < 2^UScalarTy.Usize.numBits by rw [UScalar.size_def] at hi; exact hi),
    show r.r_offset.val + (UScalar.size .Usize - start.val) =
      (r.r_offset.val - start.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- A field wholly inside the share passes the translated checked-add test.
The dispatcher also accepts the field, even with fewer than eight bytes left. -/
theorem checked (r : bald_elf_abi.Rela) (start : Std.Usize) (s : Slice Std.U8)
    (lo : start.val ≤ r.r_offset.val) (hi : start.val + s.val.length < UScalar.size .Usize)
    (inside : r.r_offset.val + 4 ≤ start.val + s.val.length)
    (alloc : s.val.length ≤ Std.Usize.max / 2) :
    let k := localOff r start
    k.val + start.val = r.r_offset.val ∧ k.val + 4 ≤ s.val.length ∧ Apply.Roomy s ∧
      row.fits s k 4#usize = ok true ∧ bald_output_apply_util.field_fits s k 2#u32 = ok true := by
  have off := offset r start lo (by omega)
  have room : (localOff r start).val + 4 ≤ s.val.length := by omega
  have top : 16 ≤ Std.Usize.max := by scalar_tac
  have big : Apply.Roomy s := by unfold Apply.Roomy; omega
  exact ⟨by omega, room, big, Apply.fits_at (w := 4#usize) (by simpa using room),
    Apply.fits _ _ _ 4#usize big rfl (by simp) (by simpa using room)⟩

/-- A mapped copy of the returned slice suffices. In particular the caller
does not have to supply a word read or the expected four file bytes. -/
theorem published {c : Case} {base k : Nat} {s bs : List Std.U8}
    (copy : Stored c base (s.setSlice! k bs)) (pos : 0 < bs.length) (room : k + bs.length ≤ s.length) :
    Stored c (base+k) bs := by
  obtain ⟨p, mapped, same⟩ := copy
  rw [List.length_setSlice!] at mapped
  refine ⟨p+k, Relr.Mapping.mapRange_subrange c.file.read.layout mapped k _ (by omega) room, ?_⟩
  intro i lt
  rw [Nat.add_assoc, same (k+i) (by rw [List.length_setSlice!]; omega),
    List.getElem_setSlice!_middle _ _ _ _ (by omega)]
  simp

variable {σ : Type} [Foreign σ] {S : bald_output_apply_x86_64_section.Section (σ := σ)} {r : bald_elf_abi.Rela}

/-- Undo the share adjustment in store. The outer address addition has
the same wrapping semantics as Apply.At. -/
theorem place (n : Std.U32) (v : Std.I64) {k : Std.Usize}
    (back : k.val + S.base.val = r.r_offset.val) (hi : r.r_offset.val < UScalar.size .Usize) :
    Apply.At (Apply.input S r 2#u32 n k v r.r_addend).place (S.job.addr.val + S.base.val + k.val) := by
  let x : Std.U64 := UScalar.cast .U64 (core.num.Usize.wrapping_add k S.base)
  have val : x.val = r.r_offset.val := by
    unfold x
    rw [UScalar.cast_val_eq, core.num.Usize.wrapping_add_val_eq, back,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt r.r_offset.hBounds]
  have sum := (Apply.Is.unsigned S.job.addr).add (Apply.Is.unsigned x)
  rw [show S.job.addr.val + S.base.val + k.val = S.job.addr.val + x.val by omega]
  unfold Apply.At
  rw [Int.natCast_add]
  change (S.job.addr.bv + x.bv).setWidth 64 = _
  change S.job.addr.bv.setWidth 64 + x.bv.setWidth 64 = _ at sum
  simpa only [BitVec.setWidth_eq] using sum

/-- The memory value for this PC-relative relocation. -/
def delta (target : Nat) (a : Int) (p : Nat) : Int := (target : Int) + a - p

theorem fits {x : Int} (reach : -2^31 ≤ x ∧ x < 2^31) :
    pc.holds (reduce .signed x) = true := by
  have eq : reduce .signed x = x := by
    change (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 = x
    omega
  rw [eq]
  change (decide (-(4294967296 : Int) ≤ 2*(x+0) ∧ 2*(x+0) < 4294967296) && x % 1 == 0) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

variable [ForeignCalls σ] {L : Type} {look : Lookups L} {l : L} {n : Std.U32} {w : Std.U64}

/-- The file read uses the original offset. The field check uses the share's
contribution and its local offset.
For a whole section start is zero and the relocation offset is r_offset.
The row itself can bypass apply, so prove both executions on the same bytes. -/
theorem transfer (M D I d : Bool) (s : Slice Std.U8)
    (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S n w)
    (kind : bald_elf_abi.Rela.rtype r = ok 2#u32) (symbol : bald_elf_abi.Rela.sym r = ok n)
    (lo : S.base.val ≤ r.r_offset.val) (hi : S.base.val + s.val.length < UScalar.size .Usize)
    (inside : r.r_offset.val + 4 ≤ S.base.val + s.val.length) (alloc : s.val.length ≤ Std.Usize.max / 2)
    (reach : let x := delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val);
             -2^31 ≤ x ∧ x < 2^31) :
    let k := localOff r S.base
    let b := S.job.addr.val + S.base.val
    let x := delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val)
    let i := Apply.input S r 2#u32 n k (UScalar.hcast .I64 w) r.r_addend
    ∃ u : Slice Std.U8,
      row.Section.direct S s r = ok (false, s) ∧
      row.Section.row M D I look S l d s r = ok (.Ok false, l, d, u) ∧
      row.fits s k 4#usize = ok true ∧ bald_output_apply_util.field_fits s k 2#u32 = ok true ∧
      apply I s i = ok (.Ok false, u) ∧
      u.val = s.val.setSlice! k.val (Apply.little 4 (CoreLink.Patch.word 4 x)) ∧
      ∀ c : Case, Stored c b u.val →
        c.number (S.job.addr.val + r.r_offset.val) 4 = some (CoreLink.Patch.word 4 x) ∧
        ∀ (file : Nat) (part : Contribution),
          let rel : Reloc := {offset := k.val, code := 2, symbol := n.val, addend := r.r_addend.val}
          FieldMeans.Reaches c file part rel w.val → c.file.still (b+k.val) 4 = true →
          c.field b file part rel pc = some (k.val,4) := by
  intro k b x i
  obtain ⟨back, room, big, width, fitsField⟩ := checked r S.base s lo hi inside alloc
  have addr : b + k.val = S.job.addr.val + r.r_offset.val := by unfold b k; omega
  let m : SystemLink.Meaning := ⟨w.val,w.val,0,fun _ => 0,0,0,S.layout.tp_addr.val,0⟩
  have rec_ : Apply.Record S r 2#u32 n k := ⟨kind, symbol, rfl⟩
  have at_ : Apply.At i.place (b+k.val) := place n _ back (by omega)
  obtain ⟨agree, reads⟩ := Apply.static_known M settled ordinary rec_ m rfl rfl rfl
    (by simp [Apply.plainCodes]) (rule := pc) rfl _ at_ (size := s.val.length) room
  have holds : pc.holds (reduce .signed (pc.value.compute m r.r_addend.val (b+k.val))) = true := by
    rw [addr]; exact fits reach
  let old := Machine.x86.read (LinkBytes.bytes s.val) k.val 4
  have small : old < 2^(8*4) := Apply.number_small s.val k.val 4 room
  obtain ⟨u, bytes, way⟩ := Apply.known_step D I d settled.guard agree reads holds big
  have slow : row.Section.direct S s r = ok (false,s) := by
    rcases Apply.direct_word (s := s) rec_ settled.guard with h | ⟨_, _, _, hit⟩
    · exact h
    · have bad := hit.field
      simp [Apply.AbsoluteField, bald_elf_types.R_X86_64_64, bald_elf_types.R_X86_64_32] at bad
  have run := (way.resolve_left (fun h => by
    have bad : row.Section.direct S s r = ok (true,u) := h.1
    simp [slow] at bad)).2
  obtain ⟨⟨t, dispatch, out⟩, meaning⟩ := field_written I s i m b old (rule := pc) rfl
    (agree.finds s) at_ holds small big room
  have exactBytes : Apply.stored pc m i.addend.val (b+i.off.val) old =
      Apply.little 4 (CoreLink.Patch.word 4 x) := by
    rw [Apply.stored_whole _ 4 (by decide) _ _ _ _ _ small]
    change Apply.little 4 (CoreLink.Patch.word 4 (delta w.val r.r_addend.val (b+k.val))) = _
    rw [addr]
  have same : t.val = u.val := out.trans bytes.symm
  have eq : t = u := (Slice.eq_iff _ _).mpr same
  subst t
  rw [exactBytes] at out
  refine ⟨u, slow, run, width, fitsField, dispatch, out, ?_⟩
  intro c copy
  rw [out] at copy
  have there := published copy (by rw [Apply.little_length]; decide) (by rw [Apply.little_length]; exact room)
  constructor
  · rw [← addr]
    change c.number (b+i.off.val) 4 = _
    rw [stored_number there]
    change some (CoreLink.Patch.word 4 x % 4294967296) = _
    unfold CoreLink.Patch.word
    change some ((x % 4294967296).toNat % 4294967296) = some (x % 4294967296).toNat
    congr 1
    omega
  · intro file part rel meant quiet
    rw [← exactBytes] at there
    exact meaning c file part n.val ⟨w.hBounds, meant⟩ there (.inr quiet)

#print axioms checked
#print axioms published
#print axioms transfer
end DriverFieldTransfer
