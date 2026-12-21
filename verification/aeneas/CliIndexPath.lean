import CliIndexCheck

/-! Encoding spellings by base 256 with a leading one has no collisions.
A path reaches a slot if and only if that slot names the normalized word.
For COFF normalization folds just ASCII upper case. -/
open Aeneas Aeneas.Std CliTrie
namespace CliIndex
set_option maxHeartbeats 1500000

def encode (word : List Std.U8) := word.foldl (fun k b => k * 256 + b.val) 1

theorem appendByte (word : List Std.U8) (b : Std.U8) :
    encode (word ++ [b]) = encode word * 256 + b.val := by simp [encode]

theorem positive (word : List Std.U8) : 0 < encode word := by
  induction word using List.reverseRecOn with
  | nil => exact Nat.one_pos
  | append_singleton xs b ih => rw [appendByte]; omega

theorem injective (x y : List Std.U8) (same : encode x = encode y) : x = y := by
  induction x using List.reverseRecOn generalizing y with
  | nil =>
    induction y using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys b =>
      have := positive ys
      rw [appendByte] at same
      change 1 = _ at same
      omega
  | append_singleton xs a ih =>
    induction y using List.reverseRecOn with
    | nil =>
      have := positive xs
      rw [appendByte] at same
      change _ = 1 at same
      omega
    | append_singleton ys b =>
      rw [appendByte,appendByte] at same
      have ha : a.val < 256 := a.hBounds
      have hb : b.val < 256 := b.hBounds
      have tail : a = b := UScalar.eq_of_val_eq (by omega)
      rw [ih ys (by omega), tail]

def path (ns : List Node) (coff : Bool) (i : Nat) (n : Node) :
    List Std.U8 → Option (Nat × Node)
  | [] => some (i,n)
  | b :: bs => (edge ns coff i n b).bind fun (j,c) => path ns coff j c bs

theorem pathLast (ns : List Node) (coff : Bool) (i : Nat) (n : Node)
    (xs : List Std.U8) (b : Std.U8) :
    path ns coff i n (xs ++ [b]) =
      (path ns coff i n xs).bind fun (j,c) => edge ns coff j c b := by
  induction xs generalizing i n with
  | nil => cases edge ns coff i n b <;> simp_all [path]
  | cons x xs ih =>
    cases step : edge ns coff i n x with
    | none => simp [path,step]
    | some pair => cases pair; simp [path,step,ih]

theorem edgeAt (ns : List Node) (coff : Bool) (p : Nat) (a : Node)
    (b : Std.U8) (i : Nat) (n : Node) :
    edge ns coff p a b = some (i,n) ↔
    ns[i]? = some n ∧ n.1.val = p + 1 ∧ i = a.2.1.val + (symbol coff b).val := by
  constructor
  · intro hit
    have ⟨_,found,tag⟩ := CliTrie.valid hit
    refine ⟨found,tag,?_⟩
    simp only [edge] at hit
    split at hit
    · split at hit
      · exact (Prod.mk.inj (Option.some.inj hit)).1.symm
      · contradiction
    · contradiction
  · rintro ⟨found,tag,rfl⟩
    simp [edge,found,tag]

variable {slot : Names} {ns : List Node}

theorem Valid.locate (v : Valid slot ns) (coff : Bool) (root : Node)
    (start : ns[0]? = some root) (w : List Std.U8) (i : Nat) (n : Node) :
    path ns coff 0 root w = some (i,n) ↔
      ns[i]? = some n ∧ key slot i = encode (w.map (symbol coff)) := by
  induction w using List.reverseRecOn generalizing i n with
  | nil =>
    change some (0,root) = some (i,n) ↔ ns[i]? = some n ∧ key slot i = 1
    constructor
    · rintro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨start, ((v.rows 0 _ start).shape.resolve_right (by simp)).2.2⟩
    · rintro ⟨hit,k⟩
      have z : i = 0 := by
        rcases (v.rows i _ hit).shape with first | ⟨_,blank|⟨p,_,_,pos,_,_,link⟩⟩
        · exact first.1
        · exact absurd k (by simp [blank.2])
        · omega
      subst i
      rw [start] at hit
      rw [Option.some.inj hit]
  | append_singleton xs b ih =>
    rw [pathLast,List.map_append,List.map_singleton,appendByte,Option.bind_eq_some_iff]
    have pos := positive (xs.map (symbol coff))
    have byte : (symbol coff b).val < 256 := (symbol coff b).hBounds
    constructor
    · rintro ⟨⟨p,a⟩,prev,step⟩
      obtain ⟨atP,k⟩ := (ih p a).mp prev
      obtain ⟨hit,tag,dst⟩ := (edgeAt ns coff p a b i n).mp step
      refine ⟨hit,?_⟩
      have size := v.size
      have plt := (List.getElem?_eq_some_iff.mp atP).choose
      rw [(v.rows p a atP).offset] at dst
      rcases (v.rows i n hit).shape with first | ⟨_,blank|⟨q,tag',_,_,_,_,link⟩⟩
      · have := first.2.1; omega
      · have := blank.1; omega
      · have eq : q = p := by omega
        subst q
        rw [link, k, dst, Nat.add_sub_cancel_left]
    · rintro ⟨hit,k⟩
      rcases (v.rows i n hit).shape with first | ⟨_,blank|⟨p,tag,plt,_,lo,hi,link⟩⟩
      · have := first.2.2; omega
      · have := blank.2; omega
      · let a := ns[p]
        have atP : ns[p]? = some a := List.getElem?_eq_getElem plt
        refine ⟨(p,a), (ih p a).mpr ⟨atP,by omega⟩,?_⟩
        apply (edgeAt ns coff p a b i n).mpr
        rw [(v.rows p a atP).offset]
        exact ⟨hit,tag,by omega⟩

end CliIndex
