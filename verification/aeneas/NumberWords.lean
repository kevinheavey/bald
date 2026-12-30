import WordText
import ByteText
import PeLinkExports

/-! Numbers with the prefixes of C, as LLVM and the Lean linker read them. No translation is used here. -/
open Aeneas Aeneas.Std Result
open core.num.radix
open ByteText (text)
namespace NumberWords
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

abbrev code (l : List Std.U8) : List Nat := l.map (·.val)

/-- The base and the digits after a prefix. -/
def parted : List Std.U8 → Nat × List Std.U8
  | a :: b :: l => if a.val = 48 then
      if b.val = 120 ∨ b.val = 88 then (16,l) else if b.val = 98 ∨ b.val = 66 then (2,l) else if b.val = 111 then (8,l) else (8,b::l)
    else (10,a::b::l)
  | l => (10,l)

def Ascii (l : List Std.U8) : Prop := ∀ b ∈ l, b.val < 128

theorem boundary (s : Str) (small : Ascii (Slice.val s)) (i : Nat) (le : i ≤ (Slice.val s).length) : Str.boundary s i := by
  unfold Str.boundary
  by_cases all : i = (Slice.val s).length
  · simp [all]
  · have lt : i < (Slice.val s).length := by omega
    have := small _ (List.getElem_mem lt)
    simp [List.getElem?_eq_getElem lt,this]

/-- `bald_args_spelling::auto_radix_digits`. Each translation that uses it has a copy of its own, and Lean finds that they are the same. -/
def radix_digits (t : Str) : Result (Std.U32 × Str) := do
  let s ← core.str.Str.as_bytes t
  if (Slice.len s) >= 2#usize then
    let i ← Slice.index_usize s 0#usize
    match i with
    | 48#uscalar =>
      let i1 ← Slice.index_usize s 1#usize
      match i1 with
      | 120#uscalar => let (_, s1) ← core.str.Str.split_at t 2#usize; ok (16#u32, s1)
      | 88#uscalar => let (_, s1) ← core.str.Str.split_at t 2#usize; ok (16#u32, s1)
      | 98#uscalar => let (_, s1) ← core.str.Str.split_at t 2#usize; ok (2#u32, s1)
      | 66#uscalar => let (_, s1) ← core.str.Str.split_at t 2#usize; ok (2#u32, s1)
      | 111#uscalar => let (_, s1) ← core.str.Str.split_at t 2#usize; ok (8#u32, s1)
      | _ => let (_, s1) ← core.str.Str.split_at t 1#usize; ok (8#u32, s1)
    | _ => ok (10#u32, t)
  else ok (10#u32, t)

theorem radix_exact (s : Str) (small : Ascii (Slice.val s)) :
    ∃ r d, radix_digits s = ok (r,d) ∧ r.val = (parted (Slice.val s)).1 ∧ Slice.val d = (parted (Slice.val s)).2 := by
  match hs : Slice.val s with
  | [] => exact ⟨10#u32,s,by simp [radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs],rfl,hs⟩
  | [_] => exact ⟨10#u32,s,by simp [radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs],rfl,hs⟩
  | a :: b :: bs =>
    have cut1 := boundary s small 1 (by rw [hs]; simp)
    have cut2 := boundary s small 2 (by rw [hs]; simp)
    simp [radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs,Slice.index_usize]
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

theorem chars_codes (l : List Std.U8) : (l.map fun b => Char.ofNat b.val).map Char.toNat = code l := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => ByteText.code (ByteText.low b)

/-- What the Lean linker's number says of the bytes. -/
theorem number_parts {l : List Std.U8} {m : Nat} (h : PeLink.Link.number (text l) = .ok m) :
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

end NumberWords
