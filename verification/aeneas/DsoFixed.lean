import DsoBeside

/-! Whether anything can change a definition of a library once it is loaded, as the reference and as Bald see it. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_definitions bald_dso_tables
open bald_elf_abi (Ehdr Shdr Phdr Sym)
open Relr.Elf (number)
open SystemLink (Machine SharedFile)

/-- Segments that nothing can write to. -/
def frozen (b : ByteArray) : List (Nat × Nat) :=
  let (base,count) := (Machine.format .x86).programs b
  (((List.range count).map fun i => (Machine.format .x86).readProgram b (base+56*i)).filter fun h =>
    h.kind == 1 && h.flags &&& 2 == 0).map fun h => (h.addr,h.addr+h.memsz)

/-- The value is in one of the ranges. -/
def within (v : Nat) (rs : List (Nat × Nat)) : Bool := rs.any fun (a,z) => a ≤ v && v < z

theorem any_rows {α : Type} {f : Nat → Bool} {g : α → Bool} {xs : List α} (same : ∀ i (h : i < xs.length), f i = g xs[i]) :
    (List.range xs.length).any f = xs.any g := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨i,mem,yes⟩
    have h := List.mem_range.mp mem
    exact ⟨xs[i],List.getElem_mem h,by rw [← same i h]; exact yes⟩
  · rintro ⟨x,mem,yes⟩
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
    exact ⟨i,List.mem_range.mpr h,by rw [same i h]; exact yes⟩

theorem any_both {α : Type} (f g : α → Bool) (xs : List α) : (xs.any f || xs.any g) = xs.any fun x => f x || g x := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.any_cons,List.any_cons,List.any_cons,← ih]; cases f x <;> cases g x <;> simp

/-- A test of the ranges is one of the rows that they come from. -/
theorem within_rows {α : Type} (v n : Nat) (row : Nat → α) (keep : α → Bool) (a m : α → Nat) :
    within v ((((List.range n).map row).filter keep).map fun h => (a h,a h+m h)) =
      (List.range n).any fun i => keep (row i) && (decide (a (row i) ≤ v) && decide (v < a (row i)+m (row i))) := by
  unfold within
  rw [List.any_map,List.any_filter,List.any_map]; rfl

/-- What the reference takes as protected are the ranges that Bald keeps, and the segments that nothing can write to. -/
theorem protected_same {d : List Std.U8} {e : Ehdr} {hs : List Shdr} {ps : List Phdr} (headers : Headers d e hs) (programs : Programs d e ps) (v : Nat) :
    within v (SharedFile.protected_ .x86 (bytes d)) =
      ((guarded ps).any (fun r => decide (r.1.val ≤ v ∧ v - r.1.val < r.2.val)) || within v (frozen (bytes d))) := by
  have num (p n : Nat) : Relr.Elf.Format.number (Machine.format .x86) (bytes d) p n = number (bytes d) p n := Relr.Elf.Format.number_little {} (bytes d) p n rfl
  have head : 0 + 64 ≤ d.length := by have := headers.fits; omega
  have base : Relr.Elf.Format.programs (Machine.format .x86) (bytes d) = (e.e_phoff.val,ps.length) := by
    unfold Relr.Elf.Format.programs Relr.Elf.Format.address
    rw [num,num,programs.1,headers.file.phoff,headers.file.phnum]
    exact Prod.ext (by have := number_field d head 32 8 (by decide); rw [Nat.zero_add] at this; exact this)
      (by have := number_field d head 56 2 (by decide); rw [Nat.zero_add] at this; exact this)
  -- Each part tests the rows one by one.
  have rows (q : Nat → Nat → Bool) : (List.range ps.length).any (fun i =>
        let h := Relr.Elf.Format.readProgram (Machine.format .x86) (bytes d) (e.e_phoff.val+56*i)
        q h.kind h.flags && (h.addr ≤ v && v < h.addr+h.memsz)) =
      ps.any fun h => q h.p_type.val h.p_flags.val && (h.p_vaddr.val ≤ v && v < h.p_vaddr.val+h.p_memsz.val) := by
    refine any_rows fun i h => ?_
    rcases programs.2 with none_ | ⟨_,table⟩
    · rw [none_] at h; cases h
    have row := table.row i ps[i] (List.getElem?_eq_getElem h)
    have room : e.e_phoff.val + i*56 + 56 ≤ d.length := by have := table.fits; omega
    have read (k n : Nat) (inside : k+n ≤ 56) := number_field d room k n inside
    have place : e.e_phoff.val+56*i = e.e_phoff.val+i*56 := by omega
    unfold Relr.Elf.Format.readProgram
    simp only [num,place]
    rw [row.kind,row.flags,row.addr,row.size,← read 0 4 (by decide),← read 4 4 (by decide),← read 16 8 (by decide),← read 40 8 (by decide)]
    rfl
  have left := rows fun k f => k == 0x6474e552 || (k == 1 && f &&& 2 == 0)
  have right := rows fun k f => k == 1 && f &&& 2 == 0
  have a : within v (SharedFile.protected_ .x86 (bytes d)) = ps.any fun h => (h.p_type.val == 0x6474e552 ||
      (h.p_type.val == 1 && h.p_flags.val &&& 2 == 0)) && (decide (h.p_vaddr.val ≤ v) && decide (v < h.p_vaddr.val+h.p_memsz.val)) := by
    unfold SharedFile.protected_
    rw [base]
    exact (within_rows v _ _ _ _ _).trans left
  have b : within v (frozen (bytes d)) = ps.any fun h => (h.p_type.val == 1 && h.p_flags.val &&& 2 == 0) &&
      (decide (h.p_vaddr.val ≤ v) && decide (v < h.p_vaddr.val+h.p_memsz.val)) := by
    unfold frozen
    rw [base]
    exact (within_rows v _ _ _ _ _).trans right
  rw [a,b]
  unfold guarded
  rw [List.any_map,List.any_filter,any_both]
  refine congrArg (fun p => List.any ps p) (funext fun h => ?_)
  have same_ : decide (h.p_vaddr.val ≤ v ∧ v - h.p_vaddr.val < h.p_memsz.val) = (decide (h.p_vaddr.val ≤ v) && decide (v < h.p_vaddr.val+h.p_memsz.val)) := by
    rw [← Bool.decide_and,decide_eq_decide]; omega
  dsimp only [Function.comp]
  rw [same_]
  rw [show (h.p_type.val == 0x6474e552) = decide (h.p_type.val = 0x6474e552) from rfl]
  generalize (h.p_type.val == 1 && h.p_flags.val &&& 2 == 0) = x
  generalize (decide (h.p_vaddr.val ≤ v) && decide (v < h.p_vaddr.val+h.p_memsz.val)) = z
  cases decide (h.p_type.val = 0x6474e552) <;> cases x <;> cases z <;> rfl

/-- Bald says that nothing can change a definition exactly if the reference does. The access of its section has to be that of the segment
at its address, as in the claim. -/
theorem fixed_same {d : List Std.U8} {e : Ehdr} {hs : List Shdr} {ps : List Phdr} (headers : Headers d e hs) (programs : Programs d e ps) {y : Sym}
    {h : Shdr} (at_ : hs[y.st_shndx.val]? = some h)
    (agree : (h.sh_flags.val &&& 1 != 0) = !within y.st_value.val (if h.sh_flags.val &&& 1 != 0 then frozen (bytes d) else SharedFile.protected_ .x86 (bytes d))) :
    fixed hs (guarded ps) y = within y.st_value.val (SharedFile.protected_ .x86 (bytes d)) := by
  have bit : h.sh_flags.val &&& 1 = h.sh_flags.val % 2 := Nat.and_two_pow_sub_one_eq_mod _ 1
  have both := protected_same headers programs y.st_value.val
  unfold fixed
  rw [at_,Option.any_some,both]
  rw [bit] at agree
  by_cases w : h.sh_flags.val % 2 = 0
  · rw [w] at agree
    have yes : within y.st_value.val (SharedFile.protected_ .x86 (bytes d)) = true := by simpa using agree
    rw [← both,yes]; simp [w]
  · have on : (h.sh_flags.val % 2 != 0) = true := by simpa using w
    rw [on,ite_eq_left rfl] at agree
    have no : within y.st_value.val (frozen (bytes d)) = false := by simpa using agree
    rw [no,Bool.or_false]; simp [w]

#print axioms protected_same
#print axioms fixed_same

end bald_dynamic
