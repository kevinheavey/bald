import CliIndexNames
import CliTrieLookup

/-! Explain the masks returned by lookup using the text-prefix
candidates. Each vocabulary chooses its own longest matching name.
A separate argument with '=' wins a tie with a joined prefix. -/
open Aeneas Aeneas.Std Result CliTrie
namespace CliIndex
set_option maxHeartbeats 1200000

def choose (k : Nat) (long : Bool) (depth : Nat) (f : Flags) :
    List Std.U8 → Option Bool
  | [] => claim k f.1 false
  | b :: _ =>
    let joined := claim k f.2.1 (depth == 2)
    if long && b == 61#u8 then prefer joined (claim k f.2.2.1 false) else joined

def offered (slot : Names) (len : Nat) (coff long : Bool) (k : Nat)
    (w : List Std.U8) (count : Nat) (short : Bool) :=
  count ≤ w.length ∧ ∃ f, declares slot len coff (w.take count) f ∧
    choose k long count f (w.drop count) = some short

def Winner (P : Nat → Bool → Prop) : Option Bool → Prop
  | none => ∀ n b, ¬ P n b
  | some b => ∃ n, P n b ∧ ∀ m a, P m a → m ≤ n

private theorem first {P : Nat → Bool → Prop} {now : Option Bool}
    (here : ∀ b, P 0 b ↔ now = some b) (stop : ∀ n b, ¬ P (n+1) b) :
    Winner P now := by
  cases now with
  | none =>
    rintro (_|n) b
    · simp [here]
    · exact stop n b
  | some b =>
    refine ⟨0,(here b).mpr rfl,?_⟩
    rintro (_|m) a p
    · exact le_rfl
    · exact (stop m a p).elim

private theorem longer {P Q : Nat → Bool → Prop} {now later : Option Bool}
    (here : ∀ b, P 0 b ↔ now = some b) (step : ∀ n b, P (n+1) b ↔ Q n b)
    (rest : Winner Q later) : Winner P (prefer now later) := by
  cases later with
  | none => exact first here fun n b p => rest n b ((step n b).mp p)
  | some b =>
    obtain ⟨n,p,largest⟩ := rest
    refine ⟨n+1, (step n b).mpr p,?_⟩
    rintro (_|m) a hit
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (largest m a ((step m a).mp hit))

private def offers (ns : List Node) (coff long : Bool) (k i : Nat) (n : Node)
    (depth : Nat) (w : List Std.U8) (count : Nat) (short : Bool) :=
  count ≤ w.length ∧ ∃ j c, path ns coff i n (w.take count) = some (j,c) ∧
    choose k long (depth + count) c.2.2 (w.drop count) = some short

private theorem winner (ns : List Node) (coff long : Bool) (k i : Nat) (n : Node)
    (depth : Nat) (w : List Std.U8) :
    Winner (offers ns coff long k i n depth w) (best ns coff long k i n depth w) := by
  induction w generalizing i n depth with
  | nil =>
    apply first
    · simp [offers, path, choose, best]
    · simp [offers]
  | cons b bs ih =>
    have head : ∀ a, offers ns coff long k i n depth (b::bs) 0 a ↔
        candidate k long depth n b = some a := by
      simp [offers, path, choose, candidate]
    cases next : edge ns coff i n b with
    | none =>
      rw [best,next]
      exact first head (by simp [offers,path,next])
    | some pair =>
      obtain ⟨j,c⟩ := pair
      rw [best,next]
      apply longer head _ (ih j c (depth+1))
      intro m a
      simp [offers,path,next,Nat.add_comm 1,Nat.add_assoc]

theorem Valid.longest {slot : Names} {ns : List Node} (v : Valid slot ns)
    (coff long : Bool) (k : Nat) {root : Node} (start : ns[0]? = some root)
    (w : List Std.U8) :
    Winner (offered slot ns.length coff long k w) (best ns coff long k 0 root 0 w) := by
  have same : offered slot ns.length coff long k w = offers ns coff long k 0 root 0 w := by
    funext count short
    apply propext
    unfold offered offers
    rw [Nat.zero_add]
    exact and_congr_right fun _ => (v.named coff root start (w.take count)
      (fun f => choose k long count f (w.drop count) = some short)).symm
  rw [same]
  exact winner _ _ _ _ _ _ _ _

theorem Valid.lookup {slot : Names} (ns : Slice Node) (v : Valid slot ns.val)
    (coff : Bool) {root : Node} {tail} (start : ns.val = root :: tail) (s : Str) :
    ∃ m, bald_driver_options_trie.lookup ns s coff = ok m ∧
      ∀ k, ∃ answer, records m k answer ∧
        Winner (offered slot ns.val.length coff (doubleDash s) k (Slice.val s)) answer := by
  obtain ⟨m,run,bits⟩ := recognize ns s coff start
  exact ⟨m,run,fun k => ⟨_,bits k,v.longest coff _ k (by simp [start]) _⟩⟩

end CliIndex
