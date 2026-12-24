import SystemLinkUnwind
import SystemLinkFrames

/-! A reader that starts at a record finds all records up to the end marker, for every kind of output. -/
namespace SystemLink.Frames
open Relr.Elf

/-- A record in a file: its size, and what it describes if it is no header. -/
structure Piece where
  size : Nat
  row : Option Row

/-- From position `p` on, the file has these records, then an end marker. Position `off` is at address `addr`. -/
def Laid (b : ByteArray) (off addr : Nat) : Nat → List Piece → Prop
  | p, [] => number b p 4 = 0 ∧ p+4 ≤ b.size
  | p, x :: xs => 8 ≤ x.size ∧ number b p 4+4 = x.size ∧ (match x.row with
      | none => number b (p+4) 4 = 0
      | some r => number b (p+4) 4 ≠ 0 ∧ r.record = addr+(p-off) ∧ ∃ enc, encoding b (p+4-number b (p+4) 4) = .ok enc ∧
          address b enc (p+8) (addr+(p+8-off)) = .ok r.code ∧ extent b enc (p+8) = .ok r.size) ∧ Laid b off addr (p+x.size) xs

variable {b : ByteArray} {off addr size : Nat}

/-- The bytes of the records, without the end marker. -/
def total (xs : List Piece) : Nat := (xs.map Piece.size).sum

theorem index_laid (xs : List Piece) (laid : Laid b off addr off xs) (room : total xs ≤ size) :
    index b off addr size = .ok (xs.filterMap Piece.row).toArray := by
  unfold index
  have read : Machine.x86.read = number := rfl
  simp only [read]
  have loop : ∀ {f : Unit → Array Row × Nat → Result (ForInStep (Array Row × Nat))} (_ : ∀ s, f () s =
      if s.2+8 ≤ off+size then
        if (number b s.2 4 == 0) = true then .ok (.done s) else
          if (number b (s.2+4) 4 != 0) = true then do
            let enc ← encoding b (s.2+4-number b (s.2+4) 4)
            let code ← address b enc (s.2+8) (addr+(s.2+8-off))
            let n ← extent b enc (s.2+8)
            .ok (.yield (s.1.push ⟨code,n,addr+(s.2-off)⟩,s.2+4+number b s.2 4))
          else .ok (.yield (s.1,s.2+4+number b s.2 4))
      else .ok (.done s)) (xs : List Piece) (p : Nat) (out : Array Row), Laid b off addr p xs → p+total xs ≤ off+size →
      ∃ q, Lean.Loop.forIn {} (out,p) f = .ok (out ++ (xs.filterMap Piece.row).toArray,q) := by
    intro f is xs
    induction xs with
    | nil =>
      intro p out laid _
      have zero : (number b p 4 == 0) = true := by simpa using laid.1
      refine ⟨p,?_⟩
      rw [Lean.Loop.forIn_eq_of_monadTail,is]
      simp only [zero,ite_true]
      split <;> simp [bind,Except.bind,pure,Except.pure]
    | cons x xs ih =>
      intro p out laid room
      obtain ⟨big,len,kind,rest⟩ := laid
      have more : total (x :: xs) = x.size+total xs := by simp [total]
      have some_ : (number b p 4 == 0) = false := by simp; omega
      have next : p+4+number b p 4 = p+x.size := by omega
      rw [Lean.Loop.forIn_eq_of_monadTail,is]
      simp only [show p+8 ≤ off+size by omega,ite_true,some_,Bool.false_eq_true,ite_false,next]
      cases row : x.row with
      | none =>
        simp only [row] at kind
        obtain ⟨q,run⟩ := ih (p+x.size) out rest (by omega)
        refine ⟨q,?_⟩
        simp only [kind,bne_self_eq_false,Bool.false_eq_true,ite_false,bind,Except.bind,run,List.filterMap_cons,row]
      | some r =>
        simp only [row] at kind
        obtain ⟨fde,at_,enc,known,code,length⟩ := kind
        obtain ⟨q,run⟩ := ih (p+x.size) (out.push r) rest (by omega)
        refine ⟨q,?_⟩
        have yes : (number b (p+4) 4 != 0) = true := by simpa using fde
        have same : (⟨r.code,r.size,addr+(p-off)⟩ : Row) = r := by rw [← at_]
        simp only [yes,ite_true,known,code,length,bind,Except.bind,same,run,List.filterMap_cons,row]
        simp
  have finish : ∀ {f : Unit → Array Row × Nat → Result (ForInStep (Array Row × Nat))} {out : Array Row},
      (∃ q, Lean.Loop.forIn {} (#[],off) f = .ok (out,q)) → (do let s ← forIn ({} : Lean.Loop) ((#[] : Array Row),off) f; pure s.1) = .ok out := by
    intro f out ⟨q,run⟩
    change (Lean.Loop.forIn {} (#[],off) f >>= _) = _
    rw [run]; rfl
  refine finish ?_
  rw [show (xs.filterMap Piece.row).toArray = #[] ++ (xs.filterMap Piece.row).toArray by simp]
  refine loop ?_ xs off #[] laid (by omega)
  · rintro ⟨out,p⟩
    simp only [bind,Except.bind,pure,Except.pure]
    repeat' split
    all_goals simp_all

theorem walk_laid : ∀ (xs : List Piece) (fuel p : Nat), Laid b off addr p xs → xs.length < fuel → p+total xs+4 ≤ b.size →
    Unwind.walk .x86 b fuel p = some (p+total xs)
  | [], fuel+1, p, laid, _, room => by
    have zero : Machine.x86.read b p 4 = 0 := laid.1
    simp only [Unwind.walk,show ¬p+4 > b.size by have := laid.2; omega,ite_false,zero,beq_self_eq_true,ite_true]
    simp [total]
  | x :: xs, fuel+1, p, laid, enough, room => by
    obtain ⟨big,is,_,rest⟩ := laid
    have read : Machine.x86.read b p 4 = number b p 4 := rfl
    have more : total (x :: xs) = x.size+total xs := by simp [total]
    have some_ : (number b p 4 == 0) = false := by simp; omega
    simp only [Unwind.walk,show ¬p+4 > b.size by omega,ite_false,read,some_,Bool.false_eq_true]
    rw [show p+4+number b p 4 = p+x.size by omega,walk_laid xs fuel _ rest (by simp at enough; omega) (by omega),more]
    congr 1; omega
  | _, 0, _, _, enough, _ => by simp at enough

#print axioms walk_laid
#print axioms index_laid
end SystemLink.Frames
