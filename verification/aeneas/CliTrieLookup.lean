import CliTrieChoice
import CliTrieExact
import CliText

/-! Connect the Rust loop over enumerated string bytes to the
longest match for each vocabulary, including the first failed edge. -/
open Aeneas Aeneas.Std Result bald_driver_options_trie
open core.iter.adapters.enumerate core.str.iter
namespace CliTrie

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2400000

def cursor (bs : List Std.U8) (d : Std.Usize) : Enumerate Bytes := ⟨⟨bs⟩, d⟩

theorem finish (ns : Slice Node) (s : Str) (coff long : Bool) (d i : Std.Usize) (n : Node) (m : Masks) :
    lookup_loop.body ns s coff long (cursor [] d) i n m.1 m.2 =
      ok (.done (register m n.2.2.1 false)) := by
  rcases n with ⟨a,b,c,x,y,z⟩
  simp [lookup_loop.body, cursor, IteratorEnumerate.next, IteratorBytes.next, Aeneas.Std.lift, register]

theorem advance (ns : Slice Node) (s : Str) (coff long : Bool) (d i : Std.Usize) (n : Node) (m : Masks)
    (b : Std.U8) (bs : List Std.U8) (next : Std.Usize) (inc : d + 1#usize = ok next)
    (len : d.val + (b :: bs).length = (Slice.val s).length) :
    lookup_loop.body ns s coff long (cursor (b::bs) d) i n m.1 m.2 = (do
      let updated := extend m long d.val n b
      let o ← transition ns i n b coff
      match o with
      | none => ok (.done updated)
      | some pair => let (j,c) := pair; ok (.cont (cursor bs next, j, c, updated))) := by
  rcases n with ⟨p,base,x,j,e,a⟩
  rcases m with ⟨accepted,shortMask⟩
  have atTwo : d = 2#usize ↔ d.val = 2 :=
    ⟨fun eq => by simp [eq], fun eq => UScalar.eq_of_val_eq eq⟩
  simp [lookup_loop.body, cursor, IteratorEnumerate.next, IteratorBytes.next, inc,
    core.str.Str.len, Aeneas.Std.lift, atTwo, UScalar.lt_equiv, extend]
  have room (h : d.val = 2) : 2 < (Slice.val s).length := by simp at len; omega
  have zero : j.val = 0 ↔ j = 0#u8 :=
    ⟨fun h => UScalar.eq_of_val_eq h, fun h => by simp [h]⟩
  by_cases short : d.val = 2
  case' pos => simp [short, room short, zero]
  case' neg => simp [short, zero]
  all_goals
    by_cases empty : j = 0#u8 <;> simp [empty, register_zero]
    all_goals
      cases long <;> by_cases eq : b = 61#u8 <;> simp [eq, register]
      all_goals first | rfl | simp [short]; rfl

theorem lookupWalk (ns : Slice Node) (s : Str) (coff long : Bool) (d i : Std.Usize) (n : Node) (m : Masks)
    (bs : List Std.U8) (len : d.val + bs.length = (Slice.val s).length) (inside : i.val < ns.val.length) :
    lookup_loop (cursor bs d) ns s coff i n m.1 m.2 long = ok (accumulate ns.val coff long i.val n m d.val bs) := by
  induction bs generalizing d i n m with
  | nil =>
    unfold lookup_loop
    rw [loop.eq_def]
    simp [finish, accumulate]
  | cons b bs ih =>
    obtain ⟨next, inc, count⟩ := returned (Usize.add_spec (x := d) (y := 1#usize) (by simp at len; scalar_tac))
    change next.val = d.val + 1 at count
    have remaining : next.val + bs.length = (Slice.val s).length := by simp at len; omega
    obtain ⟨out, result, eq⟩ := step ns coff i n b inside
    unfold lookup_loop
    rw [loop.eq_def]
    cases out with
    | none => simp [advance ns s coff long d i n m b bs next inc len, result, accumulate, ← eq]
    | some pair =>
      obtain ⟨j, c⟩ := pair
      have hit := valid (show edge _ _ _ _ _ = some (j.val,c) from eq.symm)
      simp [advance ns s coff long d i n m b bs next inc len, result, accumulate, ← eq, project, ← count]
      exact ih next j c (extend m long d.val n b) remaining hit.1

def doubleDash (s : Str) : Bool := [45#u8,45#u8].isPrefixOf (Slice.val s)

theorem compute (ns : Slice Node) (s : Str) (coff : Bool) {n : Node} {tail} (h : ns.val = n :: tail) :
    lookup ns s coff = ok (accumulate ns.val coff (doubleDash s) 0 n (0#u8,0#u8) 0 (Slice.val s)) := by
  unfold lookup
  rw [root ns h, bind_ok, CliText.starts, bind_ok]
  have two : CliText.bytes (toStr "--") = [45#u8,45#u8] := by decide +kernel
  simp only [core.str.Str.bytes, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok, two]
  exact lookupWalk ns s coff (doubleDash s) 0#usize 0#usize n (0#u8,0#u8) (Slice.val s) (by simp) (by simp [h])

theorem recognize (ns : Slice Node) (s : Str) (coff : Bool) {n : Node} {tail} (h : ns.val = n :: tail) :
    ∃ m, lookup ns s coff = ok m ∧
      ∀ k, records m k (best ns.val coff (doubleDash s) k 0 n 0 (Slice.val s)) := by
  refine ⟨_, compute ns s coff h, fun k => ?_⟩
  have empty : records (0#u8,0#u8) k none := by simp [records, bit]
  have proof := longest ns.val coff (doubleDash s) 0 n _ 0 (Slice.val s) empty
  have id (v : Option Bool) : prefer none v = v := by cases v <;> rfl
  rw [id] at proof
  exact proof

def example_root : Node := (0#u16,0#u16,0#u8,0#u8,0#u8,0#u8)

/-- `-a` takes a joined value, and `-ab` is a complete name. -/
def example_nodes : List Node := ((List.replicate 99 example_root).set 45 (1#u16,0#u16,0#u8,0#u8,0#u8,0#u8)
  |>.set 97 (46#u16,0#u16,0#u8,1#u8,0#u8,0#u8)).set 98 (98#u16,0#u16,1#u8,0#u8,0#u8,0#u8)

def example_table : Slice Node := .from example_nodes (by simp only [example_nodes,List.length_set,List.length_replicate]; scalar_tac)

/-- `-ax` is the short option with a value, and `-ab` the complete name. -/
theorem recognize_example : (∃ m, lookup example_table (toStr "-ax") false = ok m ∧ records m 0 (some true)) ∧
    ∃ m, lookup example_table (toStr "-ab") false = ok m ∧ records m 0 (some false) := by
  have nodes : example_table.val = example_root :: example_nodes.tail := by
    rw [example_table,Slice.from_val]; rfl
  obtain ⟨m,run,is⟩ := recognize example_table (toStr "-ax") false nodes
  obtain ⟨m',run',is'⟩ := recognize example_table (toStr "-ab") false nodes
  have all : example_table.val = example_nodes := by rw [example_table,Slice.from_val]
  rw [all] at is is'
  have one : best example_nodes false (doubleDash (toStr "-ax")) 0 0 example_root 0 (Slice.val (toStr "-ax")) = some true := by decide +kernel
  have two : best example_nodes false (doubleDash (toStr "-ab")) 0 0 example_root 0 (Slice.val (toStr "-ab")) = some false := by decide +kernel
  exact ⟨⟨m,run,one ▸ is 0⟩,m',run',two ▸ is' 0⟩

#print axioms recognize
#print axioms recognize_example
end CliTrie
