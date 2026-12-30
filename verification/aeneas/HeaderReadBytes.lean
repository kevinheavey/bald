import HeaderBytes
import RelrElf

/-! What a reader finds in the bytes of a file that holds an ELF header. -/
open Aeneas Aeneas.Std Result
namespace HeaderRead
open FileParts HeaderRows HeaderBytes
open Relr (value)
open bald_output_program_headers
set_option linter.unusedSimpArgs false

/-- The file has these bytes here. -/
def At (b : ByteArray) (p : Nat) (xs : List Std.U8) : Prop := ∀ i x, xs[i]? = some x → Relr.Elf.bytes b (p+i) = x.val

theorem At.append {b p xs ys} (h : At b p (xs ++ ys)) : At b p xs ∧ At b (p + xs.length) ys := by
  refine ⟨fun i x e => h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e),fun i x e => ?_⟩
  rw [Nat.add_assoc]
  exact h _ x (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact e)

theorem digits (n k : Nat) : value ((List.range n).map fun i => k / 256 ^ i % 256) = k % 256 ^ n := by
  induction n generalizing k with
  | zero => simp [value,Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,value]
    have e : ((fun i => k / 256 ^ i % 256) ∘ Nat.succ) = fun i => k / 256 / 256 ^ i % 256 := by
      funext i
      simp only [Function.comp,Nat.pow_succ',Nat.div_div_eq_div_mul]
    rw [e,ih,Nat.pow_succ',Nat.mod_mul]
    simp

theorem At.number {b p n k} (h : At b p (little n k)) (fit : k < 256 ^ n) : Relr.Elf.number b p n = k := by
  unfold Relr.Elf.number Relr.Store.read
  rw [show (List.range n).map (fun i => Relr.Elf.bytes b (p+i)) = (List.range n).map fun i => k / 256 ^ i % 256 from ?_,digits,Nat.mod_eq_of_lt fit]
  refine List.map_congr_left fun i m => ?_
  have lt := List.mem_range.mp m
  rw [h i ⟨BitVec.ofNat 8 (k / 256 ^ i)⟩ (by simp [little,lt])]
  simp [UScalar.val]

theorem At.row {α} {b p} {f : α → List Std.U8} {n : Nat} (size : ∀ x, (f x).length = n) {xs : List α}
    (h : At b p (xs.flatMap f)) (i : Nat) (x : α) (e : xs[i]? = some x) : At b (p + n * i) (f x) := by
  induction xs generalizing p i with
  | nil => cases e
  | cons y ys ih =>
    rw [List.flatMap_cons] at h
    cases i with
    | zero => cases e; exact h.append.1
    | succ i =>
      have := ih h.append.2 i e
      rwa [size,show p + n + n * i = p + n * (i+1) by rw [Nat.mul_succ]; omega] at this

/-! ## The ELF header -/

structure Read (b : ByteArray) (h : bald_elf_abi.Ehdr) : Prop where
  kind : Relr.Elf.number b 16 2 = h.e_type.val
  machine : Relr.Elf.number b 18 2 = h.e_machine.val
  version : Relr.Elf.number b 20 4 = h.e_version.val
  entry : Relr.Elf.number b 24 8 = h.e_entry.val
  phoff : Relr.Elf.number b 32 8 = h.e_phoff.val
  shoff : Relr.Elf.number b 40 8 = h.e_shoff.val
  ehsize : Relr.Elf.number b 52 2 = h.e_ehsize.val
  phentsize : Relr.Elf.number b 54 2 = h.e_phentsize.val
  phnum : Relr.Elf.number b 56 2 = h.e_phnum.val
  shentsize : Relr.Elf.number b 58 2 = h.e_shentsize.val
  shnum : Relr.Elf.number b 60 2 = h.e_shnum.val
  shstrndx : Relr.Elf.number b 62 2 = h.e_shstrndx.val

theorem read_header {b h} (a : At b 0 (ehdrBytes h)) : At b 0 h.e_ident.val ∧ Read b h := by
  unfold ehdrBytes at a
  obtain ⟨a,h14⟩ := a.append
  obtain ⟨a,h13⟩ := a.append
  obtain ⟨a,h12⟩ := a.append
  obtain ⟨a,h11⟩ := a.append
  obtain ⟨a,h10⟩ := a.append
  obtain ⟨a,h9⟩ := a.append
  obtain ⟨a,h8⟩ := a.append
  obtain ⟨a,h7⟩ := a.append
  obtain ⟨a,h6⟩ := a.append
  obtain ⟨a,h5⟩ := a.append
  obtain ⟨a,h4⟩ := a.append
  obtain ⟨a,h3⟩ := a.append
  obtain ⟨a,h2⟩ := a.append
  have six : h.e_ident.val.length = 16 := by simp
  simp only [List.length_append,little_length,six] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have w2 (x : Std.U16) : x.val < 256 ^ 2 := by scalar_tac
  have w4 (x : Std.U32) : x.val < 256 ^ 4 := by scalar_tac
  have w8 (x : Std.U64) : x.val < 256 ^ 8 := by scalar_tac
  exact ⟨a,h2.number (w2 _),h3.number (w2 _),h4.number (w4 _),h5.number (w8 _),h6.number (w8 _),h7.number (w8 _),
    h9.number (w2 _),h10.number (w2 _),h11.number (w2 _),h12.number (w2 _),h13.number (w2 _),h14.number (w2 _)⟩

#print axioms read_header
end HeaderRead
