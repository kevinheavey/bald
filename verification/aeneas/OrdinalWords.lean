import PeExportRequest
import ByteText
import WordText
import OwnedText

/-! Bald reads the number of an export as the Lean linker does: with the prefixes of C. -/
open Aeneas Aeneas.Std Result bald_pe_export_request
open core.num.radix
open ByteText (text)
namespace OrdinalWords
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

abbrev code (l : List Std.U8) : List Nat := l.map (·.val)

/-- The base and the digits after a prefix. -/
private def parted : List Std.U8 → Nat × List Std.U8
  | a :: b :: l => if a.val = 48 then
      if b.val = 120 ∨ b.val = 88 then (16,l) else if b.val = 98 ∨ b.val = 66 then (2,l) else if b.val = 111 then (8,l) else (8,b::l)
    else (10,a::b::l)
  | l => (10,l)

private def Ascii (l : List Std.U8) : Prop := ∀ b ∈ l, b.val < 128

private theorem boundary (s : Str) (small : Ascii (Slice.val s)) (i : Nat) (le : i ≤ (Slice.val s).length) : Str.boundary s i := by
  unfold Str.boundary
  by_cases all : i = (Slice.val s).length
  · simp [all]
  · have lt : i < (Slice.val s).length := by omega
    have := small _ (List.getElem_mem lt)
    simp [List.getElem?_eq_getElem lt,this]

private theorem radix_exact (s : Str) (small : Ascii (Slice.val s)) :
    ∃ r d, bald_args_spelling.auto_radix_digits s = ok (r,d) ∧ r.val = (parted (Slice.val s)).1 ∧ Slice.val d = (parted (Slice.val s)).2 := by
  match hs : Slice.val s with
  | [] => exact ⟨10#u32,s,by simp [bald_args_spelling.auto_radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs],rfl,hs⟩
  | [_] => exact ⟨10#u32,s,by simp [bald_args_spelling.auto_radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs],rfl,hs⟩
  | a :: b :: bs =>
    have cut1 := boundary s small 1 (by rw [hs]; simp)
    have cut2 := boundary s small 2 (by rw [hs]; simp)
    simp [bald_args_spelling.auto_radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs,Slice.index_usize]
    split
    · split
      case h_6 =>
        rename_i h120 h88 h98 h66 h111
        have misses : b.val ≠ 120 ∧ b.val ≠ 88 ∧ b.val ≠ 98 ∧ b.val ≠ 66 ∧ b.val ≠ 111 :=
          ⟨fun h => h120 (UScalar.eq_of_val_eq h),fun h => h88 (UScalar.eq_of_val_eq h),
           fun h => h98 (UScalar.eq_of_val_eq h),fun h => h66 (UScalar.eq_of_val_eq h),
           fun h => h111 (UScalar.eq_of_val_eq h)⟩
        simp [core.str.Str.split_at,cut1,hs,parted,misses]
        exact ⟨rfl,rfl⟩
      all_goals
        simp [core.str.Str.split_at,cut2,hs,parted]
        exact ⟨rfl,rfl⟩
    · rename_i ne
      have different : a.val ≠ 48 := fun h => ne (UScalar.eq_of_val_eq h)
      simp [parted,different,hs]

private theorem chars_codes (l : List Std.U8) : (l.map fun b => Char.ofNat b.val).map Char.toNat = code l := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => ByteText.code (ByteText.low b)

/-- What the Lean linker's number says of the bytes. -/
private theorem number_parts {l : List Std.U8} {m : Nat} (h : PeLink.Link.number (text l) = .ok m) :
    2 ≤ (parted l).1 ∧ (parted l).1 ≤ 36 ∧ PeLink.Link.inBase (parted l).1 ((parted l).2.map fun b => Char.ofNat b.val) = some m ∧ ∀ b ∈ l, b ∈ (parted l).2 ∨ b.val < 128 := by
  unfold PeLink.Link.number text at h
  rw [String.toList_ofList] at h
  have got : ∀ {o : Option Nat} {w : String}, (match o with | some n => (.ok n : CoreLink.Result Nat) | none => .error w) = .ok m → o = some m := by
    intro o w e; cases o with
    | none => cases e
    | some n => cases e; rfl
  have h := got h
  match l with
  | [] => simp [PeLink.Link.inBase] at h
  | [a] => 
    refine ⟨by simp [parted],by simp [parted],?_,by simp [parted]⟩
    simp only [parted,List.map_cons,List.map_nil] at h ⊢
    split at h
    · rename_i e; simp at e
    · rename_i e; simp at e
    · rename_i e; simp at e
    · exact h
  | a :: b :: l =>
    by_cases z : a.val = 48
    · have az : Char.ofNat a.val = '0' := by rw [z]
      simp only [List.map_cons,az] at h
      by_cases x : b.val = 120 ∨ b.val = 88
      · have base : parted (a::b::l) = (16,l) := by simp [parted,z,x]
        rw [base]
        refine ⟨by simp,by simp,?_,?_⟩
        · rcases x with x | x <;> rw [x] at h <;> exact h
        · intro c mem
          rcases List.mem_cons.mp mem with rfl | mem
          · right; omega
          · rcases List.mem_cons.mp mem with rfl | mem
            · right; omega
            · exact .inl mem
      · have no : Char.ofNat b.val ≠ 'x' ∧ Char.ofNat b.val ≠ 'X' := by
          constructor <;> intro e <;> rw [ByteText.is_char] at e
          · exact x (.inl e)
          · exact x (.inr e)
        have oct : PeLink.Link.inBase 8 (Char.ofNat b.val :: l.map fun b => Char.ofNat b.val) = some m := by
          split at h
          · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.2.1 no.1
          · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.2.1 no.2
          · rename_i e; simp only [List.cons.injEq] at e; rw [e.2.1,e.2.2]; exact h
          · rename_i e; exact (e _ _ rfl).elim
        have isDigit : ∀ k : Nat, b.val = k → (PeLink.Link.digitOf (Char.ofNat k)).any (· < 8) = false → False := by
          intro k e bad
          rw [e] at oct
          unfold PeLink.Link.inBase at oct
          simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.foldlM_cons] at oct
          cases d : PeLink.Link.digitOf (Char.ofNat k) with
          | none => rw [d] at oct; cases oct
          | some d' =>
            rw [d] at bad oct
            have : ¬ d' < 8 := by simpa using bad
            simp only [Option.bind_some,this,ite_false] at oct; cases oct
        have base : parted (a::b::l) = (8,b::l) := by
          have n1 : b.val ≠ 98 := fun e => isDigit 98 e (by decide)
          have n2 : b.val ≠ 66 := fun e => isDigit 66 e (by decide)
          have n3 : b.val ≠ 111 := fun e => isDigit 111 e (by decide)
          simp [parted,z,x,n1,n2,n3]
        rw [base]
        refine ⟨by simp,by simp,oct,fun c mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · right; omega
        · exact .inl mem
    · have nz : Char.ofNat a.val ≠ '0' := fun e => z ((ByteText.is_char a '0').mp e)
      have base : parted (a::b::l) = (10,a::b::l) := by simp [parted,z]
      rw [base]
      refine ⟨by simp,by simp,?_,fun c mem => .inl mem⟩
      simp only [List.map_cons] at h ⊢
      split at h
      · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 nz
      · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 nz
      · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 nz
      · exact h

/-- Bald takes each number that the Lean linker takes, for the same one. -/
theorem ordinal_exact {t : Slice Std.U8} {source : Str} {m : Nat} (h : PeLink.Link.number (text t.val) = .ok m) (pos : 0 < m) (small : m < 65536) :
    ∃ z, ordinal t source = ok (.Ok z) ∧ z.inner.val.val = m := by
  obtain ⟨lo,hi,read,rest⟩ := number_parts h
  obtain ⟨full,plain,value_⟩ := WordText.inBase_value hi read
  rw [chars_codes] at value_
  have ascii : Ascii t.val := by
    intro b mem
    rcases rest b mem with inside | low
    · have := plain _ (List.mem_map_of_mem (f := fun b : Std.U8 => Char.ofNat b.val) inside)
      rwa [ByteText.code (ByteText.low b)] at this
    · exact low
  obtain ⟨r,d,run,rv,dv⟩ := radix_exact t ascii
  have valid : (Str.utf8 t).validateUTF8 = true := ByteArray.validateUTF8_eq_true_iff.mpr (OwnedText.ascii t ascii)
  rw [← dv,← rv] at value_
  rw [← dv] at full
  rw [← rv] at lo hi
  cases ds : Slice.val d with
  | nil => rw [ds] at full; simp at full
  | cons b bs =>
    rw [ds] at value_
    have first : digit b.val < r.val := by
      rw [code,List.map_cons,value] at value_
      by_contra no; rw [ite_eq_right no] at value_; cases value_
    have plus : b.val ≠ 43 := by intro e; rw [e] at first; have : digit 43 = 36 := by decide
                                 omega
    have minus : b.val ≠ 45 := by intro e; rw [e] at first; have : digit 45 = 36 := by decide
                                  omega
    let big : Std.U64 := .ofNatCore m (by show m < 2^64; omega)
    have parsed : core.num.U64.from_str_radix d r = ok (.Ok big) := by
      unfold core.num.U64.from_str_radix
      rw [ite_eq_left ⟨lo,hi⟩]
      show ok (unsigned r.val ((Slice.val d).map UScalar.val)) = _
      rw [ds,List.map_cons]
      have : unsigned r.val (b.val :: bs.map UScalar.val) = accumulate r.val 0#u64 (b.val :: bs.map UScalar.val) := by cases bs <;> simp [unsigned,plus]
      rw [this]
      exact congrArg ok ((accumulate_iff r.val (by omega) 0#u64 big _).mpr value_)
    have signs : core.str.Str.starts_with (core.str.pattern.PatternArrayChar 2#usize) d (Array.make 2#usize ['+','-']) = ok false := by
      have p : core.str.pattern.character '+' = [43#u8] := by decide +kernel
      have n : core.str.pattern.character '-' = [45#u8] := by decide +kernel
      have np : ¬ (43#u8 = b) := fun e => plus (by rw [← e]; rfl)
      have nn : ¬ (45#u8 = b) := fun e => minus (by rw [← e]; rfl)
      simp [core.str.Str.starts_with,core.str.pattern.width,p,n,ds,np,nn]
    have fits : big.val < 2^16 := by show m < 2^16; omega
    let small_ : Std.U16 := .ofNatCore m (by show m < 2^16; omega)
    have nonzero : small_.val ≠ 0 := by show m ≠ 0; omega
    refine ⟨⟨⟨small_,nonzero⟩⟩,?_,rfl⟩
    have short : core.num.U16.from_str_radix d r = ok (.Ok small_) := by
      unfold core.num.U16.from_str_radix
      simp only [parsed,bind_ok,bind_tc_ok]
      rw [dite_eq_left fits]; rfl
    unfold ordinal
    simp only [core.str.converts.from_utf8,valid,ite_true,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,run,signs,Bool.false_eq_true,ite_false,short,
      core.result.Result.ok,core.option.Option.Insts.AnyhowContextTNever.with_context,core.num.nonzero.NonZero.new,uncurry_apply_pair,bind_ok,bind_tc_ok]
    simp [nonzero]
#print axioms ordinal_exact

end OrdinalWords
