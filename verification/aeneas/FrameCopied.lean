import FrameWritten
import UnwindWritten

/-! From the bytes that Bald writes for a record to what the claim about whole links asks for: the record in memory is a copy of the input's, and its
references lead to the right places. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkLayout FrameField
open FrameFields FrameWritten
namespace FrameCopied
variable {σ : Type} [Foreign σ] [Calls σ]
open SystemLink.Meaning (Case)

/-- The bytes `out` are at address `a`, which is place `p` in the file, and nothing changes them. -/
structure Region (c : Case) (a p : Nat) (out : List Std.U8) : Prop where
  near : ∀ k m, k+m ≤ out.length → c.near (a+k) m = some (p+k)
  still : ∀ k m, k+m ≤ out.length → c.file.still (a+k) m = true
  bytes : ∀ k (h : k < out.length), Relr.Elf.bytes c.bytes (p+k) = out[k].val
  fixed : c.constant a out.length 4 = true

theorem number_same {b b' : ByteArray} {p p' n : Nat} (h : ∀ i < n, Relr.Elf.bytes b (p+i) = Relr.Elf.bytes b' (p'+i)) :
    Relr.Elf.number b p n = Relr.Elf.number b' p' n := by
  unfold Relr.Elf.number Relr.Store.read
  exact congrArg _ (List.map_congr_left fun i m => h i (List.mem_range.mp m))

theorem byte_at (l : List Std.U8) (k : Nat) (h : k < l.length) : Relr.Elf.bytes (LinkBytes.bytes l) k = l[k].val := by
  have h' : k < (LinkBytes.bytes l).size := by simpa using h
  simp only [Relr.Elf.bytes,h',↓reduceDIte]
  change ((LinkBytes.bytes l).data[k]).toNat = _
  simp [LinkBytes.bytes,LinkBytes.raw]

theorem Region.number {c : Case} {a p : Nat} {out : List Std.U8} (h : Region c a p out) (k n : Nat) (fits : k+n ≤ out.length) :
    c.number (a+k) n = some (Stub.unsigned ((out.drop k).take n)) := by
  unfold Case.number
  rw [h.near k n fits,Option.map_some]
  refine congrArg some ?_
  rw [number_same (b' := LinkBytes.bytes out) (p' := k) fun i lt => ?_,LinkFields.number_unsigned _ _ _ fits]
  · rfl
  · rw [Nat.add_assoc,h.bytes (k+i) (by omega),byte_at]

/-- The relocation `s` of the inputs is the one that Bald applies in row `y`, and it leads to `symbol`, where the claim finds the symbol. -/
structure Leads (c : Case) (i : Nat) (s : SystemLink.Reloc) (y : bald_elf_abi.Rela) (value : Std.U64) (addend : Std.I64) (symbol : Nat) : Prop where
  kind : s.code = 2
  offset : s.offset = y.r_offset.val
  value : (symbol : Int)+s.addend = (value.val : Int)+addend.val
  small : symbol < 2^64
  /-- In a file that can move, no distance leads to a number or a missing name. -/
  mobile : c.immobile (c.link.key c.program.atoms[i]!.file s.symbol) = false
  stands : c.stands (c.link.key c.program.atoms[i]!.file s.symbol) symbol s.addend (c.plan.kind (c.link.key c.program.atoms[i]!.file s.symbol) != 3) = true

omit [Calls σ] in
/-- **A record that Bald writes is a copy of the input's in the sense of the claim**, if its bytes are at `a` in the output. All its references are distances,
as in the output of the usual compilers. -/
theorem copied {c : Case} {i a p : Nat} {r : SystemLink.Frames.Record} {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan}
    {free : Nat → Prop} {raw out : List Std.U8} (wrote : Wrote s frag place what free raw out) (region : Region c a p out) (address : place.val = a)
    (size : raw.length = r.size) (long_ : 8 ≤ r.size) (length : Stub.unsigned (out.take 4) = r.size-4)
    (only_ : ∀ q, free q → q < 8) (input : ∀ q (h : q < raw.length), Relr.Elf.bytes (c.data i).data (r.start+q) = raw[q].val) (room : a+out.length < 2^64)
    (references : ∀ x ∈ r.relocs, r.start ≤ x.offset ∧ x.offset+4 ≤ r.start+r.size ∧ ∃ (j : Nat) (y : bald_elf_abi.Rela) (at_ : Std.Usize) (value : Std.U64) (addend : Std.I64) (symbol : Nat), Row s frag j y ∧ x.offset = r.start+at_.val ∧
      what j = some (.Pc32,at_,value,addend) ∧ Leads c i x y value addend symbol)
    (none_else : ∀ j y, Row s frag j y → ∀ k at_ v n, what j = some (k,at_,v,n) → ∃ x ∈ r.relocs, x.offset = r.start+at_.val ∧ k = .Pc32) :
    SystemLink.Stages.Copied c i r a p := by
  have len : out.length = r.size := wrote.length.trans size
  refine ⟨long_,?_,by rw [← len]; exact region.fixed,by have := region.near 0 out.length (by omega); simpa [len] using this,fun x m => ?_,fun q low high free_ => ?_⟩
  · have := region.number 0 4 (by omega)
    simpa [length] using this
  · obtain ⟨low,high,j,y,at_,value,addend,symbol,row,offset,plan,leads⟩ := references x m
    obtain ⟨g,rel,isForm,admits,bits⟩ := wrote.field j y row _ _ _ _ plan
    cases isForm
    have spot : (spotAt place at_).val = a+at_.val := by
      have wide : (UScalar.cast .U64 at_ : Std.U64).val = at_.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      unfold spotAt
      rw [core.num.U64.wrapping_add_val_eq,wide,address]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have four : (width .Pc32).val = 4 := rfl
    rw [four] at bits
    have field := region.number at_.val 4 (by omega)
    refine SystemLink.Stages.fine_distance leads.kind (place := a+at_.val) (raw := Stub.unsigned ((out.drop at_.val).take 4)) (symbol := symbol) ?_ field
      (region.still _ _ (by omega)) ?_ leads.small leads.mobile leads.stands
    · omega
    · rw [bits]
      simp only [Form.admit,signed64,modulus,expression,ite_true,spot,decide_eq_true_eq] at admits
      have value_ := leads.value
      have is : Form.signed.bits (expression true value addend (spotAt place at_)) = (((value.val : Int)+addend.val-(a+at_.val : Nat)) % 4294967296).toNat := by
        rw [← spot]; rfl
      rw [is]
      unfold Case.signed
      split at admits <;> split <;> omega
  · rw [region.bytes q (by omega)]
    have := wrote.other q (fun f => by have := only_ q f; omega) fun j y row k at_ v n plan inside => by
      obtain ⟨x,m,offset,rfl⟩ := none_else j y row k at_ v n plan
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,leads⟩ := references x m
      have four : (width .Pc32).val = 4 := rfl
      refine free_ x m _ (by rw [leads.kind]; rfl) ?_
      change x.offset-r.start ≤ q ∧ q < x.offset-r.start+4
      omega
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at this
    rw [Option.some.inj this,input q (by omega)]

#print axioms copied
end FrameCopied
