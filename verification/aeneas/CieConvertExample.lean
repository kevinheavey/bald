import CieConvert

/-! The header that a compiler writes for one function in the large code model: its descriptions have absolute addresses of 8 bytes. -/
open Aeneas Aeneas.Std Result bald_eh_frame_rewrite CfiLeb CfiWalk CieFields
namespace CieConvertExample
open CieConvert

def parts : Parts :=
  ⟨[20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8],1#u8,true,[(82#u8,[0#u8])],[],[1#u8],[120#u8],[16#u8],[1#u8],[],[12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8]⟩
def bytes : Slice Std.U8 := .from parts.bytes (by simp [parts,Parts.bytes,Parts.letters,Parts.factors,Parts.body]; scalar_tac)

/-- A number of one byte. -/
theorem one (signed : Bool) (b : Std.U8) (n : Int) (h : b.val < 128 ∧ bald_binary_read.fits signed (bald_binary_read.number signed [b]) = true ∧ bald_binary_read.number signed [b] = n) :
    Leb signed [b] n := by
  obtain ⟨low,fits,is⟩ := h
  rw [is] at fits
  simp [Leb,bald_binary_read.decoded,low,is,fits]

theorem valid : parts.Valid (8#usize : Std.Usize).val where
  start := rfl
  items := by simp [parts,Item]
  sizes := rfl
  code := ⟨1,one _ _ _ (by decide +kernel)⟩
  align := ⟨-8,one _ _ _ (by decide +kernel)⟩
  register := rfl
  size := one _ _ _ (by decide +kernel)

/-- A number of one byte among the instructions. -/
theorem short {l : List Std.U8} {k : Nat} {b : Std.U8} (at_ : l[k]? = some b) (low : b.val < 128) : ∃ n, uleb l k = .ok (n,k+1) := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp at_
  have rest : l.drop k = b :: l.drop (k+1) := by rw [List.drop_eq_getElem_cons inside,is]
  have here_ : (l.drop k).findIdx (fun b => decide (b.val < 128)) = 0 := by rw [rest,List.findIdx_cons]; simp [low]
  have many : ¬digits ≤ 0 := by unfold digits; have := bits_cases; omega
  have more : 0 < (l.drop k).length := by rw [rest]; simp
  unfold uleb
  simp only [here_,many,more,ite_true,ite_false]
  exact ⟨_,rfl⟩

/-- One instruction without an address. -/
theorem next_ {l : List Std.U8} {w fuel k e : Nat} {op : Std.U8} {r : List Operand} (at_ : l[k]? = some op) (what : operands (primary op.val) = some r)
    (passed : CfiWalk.pass l w r (k+1) = ([],.ok e)) (inside : ¬l.length < e) : program l w (fuel+1) k = program l w fuel e := by
  simp only [program,at_,what,passed,inside,ite_false,List.nil_append]

/-- The instructions have no addresses. -/
theorem none_ : program parts.bytes 8 7 17 = ([],none) := by
  obtain ⟨_,a⟩ := short (l := parts.bytes) (k := 18) (b := 7#u8) (by decide +kernel) (by decide)
  obtain ⟨_,b⟩ := short (l := parts.bytes) (k := 19) (b := 8#u8) (by decide +kernel) (by decide)
  obtain ⟨_,c⟩ := short (l := parts.bytes) (k := 21) (b := 1#u8) (by decide +kernel) (by decide)
  have len : parts.bytes.length = 24 := by decide +kernel
  rw [next_ (op := 12#u8) (r := [.leb,.leb]) (e := 20) (by decide +kernel) rfl (by simp only [CfiWalk.pass,a,b]) (by omega),
    next_ (op := 144#u8) (r := [.leb]) (e := 22) (by decide +kernel) rfl (by simp only [CfiWalk.pass,c]) (by omega),
    next_ (op := 0#u8) (r := []) (e := 23) (by decide +kernel) rfl rfl (by omega),next_ (op := 0#u8) (r := []) (e := 24) (by decide +kernel) rfl rfl (by omega)]
  have ends : parts.bytes[24]? = none := by decide +kernel
  simp only [program,ends]

/-- The addresses become relative (0x1c), and nothing else changes. -/
theorem converted_example : ∃ c, convert bytes 8#usize false = ok (.Ok (some c)) ∧ c.encoding.val = 0x1c ∧ c.width.val = 8 ∧ c.record.bytes.val.drop 4 = (parts.bytes.set 16 28#u8).drop 4 := by
  have is : bytes.val = parts.bytes := by simp [bytes]
  have len : parts.bytes.length = 24 := by decide +kernel
  obtain ⟨r,run,gives⟩ := converted parts bytes 8#usize false is valid (by decide) 16 0#u8 (by decide +kernel) (by rw [is,len]; decide) (by rw [is,len]; scalar_tac)
  rw [ite_eq_left (by decide +kernel),show width (8#usize : Std.Usize).val 0#u8 = some 8 from by decide +kernel] at gives
  dsimp only at gives
  rw [is,len,show program parts.bytes 8 (24-parts.instructions) parts.instructions = ([],none) from none_] at gives
  obtain ⟨c,rfl,enc,wide,_,_,_,_,_,_,rest⟩ := gives
  have enc : c.encoding = 28#u8 := UScalar.eq_of_val_eq (enc.trans (by decide +kernel))
  refine ⟨c,run,by rw [enc]; rfl,wide,rest.trans ?_⟩
  rw [enc]; decide +kernel

#print axioms converted_example
end CieConvertExample
