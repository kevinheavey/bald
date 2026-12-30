import SectionTable
import FieldPlaces
import GotWords

/-! A section of a static program, from Bald's table of relocations to what the claim says about the section. Each record has a turn that the claim accepts (`Handled`): `StaticKinds` has them.
Everything else is about the section as a whole (`Held`). -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {l : L}

/-- The symbol has an address of its own in Bald's table. It can be thread-local, but not in a merged section. -/
structure Valued (look : Lookups L) (l : L) (S : Section (σ := σ)) (n : Std.U32) (w : Std.U64) : Prop where
  value : S.values.val[n.val]? = some w
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.MERGE = 0#u8 ∧ f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8
  own : look.merges l (UScalar.cast .Usize n) = ok false
  nonzero : w ≠ 0#u64

/-- The relocations for which Bald can change an instruction. -/
def rewrites (code : Nat) : Bool := [9,19,20,22,34,35,41,42,43,44,45,50].contains code

/-- **What the claim is told** about section `i`, whose records are `rs`, in a static program where it has the bytes `u`: the file has them, and the layout and the file agree with the tables that
Bald's loop has. -/
structure Held (look : Lookups L) (l : L) (S : Section (σ := σ)) (rs : List bald_elf_abi.Rela) (old u : List Std.U8) (c : Case) (i p : Nat) : Prop where
  rows : (c.data i).relocs.toList = (rs.filter loud).map row
  size : (c.data i).size = old.length
  data : ∀ q (h : q < old.length), Relr.Elf.bytes (c.data i).data q = old[q].val
  placed : SectionMeans.Placed c (c.data i) S.job.addr.val p
  same : u.length = old.length
  bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val
  program : c.view.kind = 2
  alone : c.shared = false
  machine : c.view.machine = .x86
  /-- Nothing changes the section when the program starts. -/
  unlisted : ∀ e ∈ c.view.entries, e.site < S.job.addr.val ∨ S.job.addr.val+old.length ≤ e.site
  unwritten : ∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ S.job.addr.val ∨ S.job.addr.val+old.length ≤ w.1
  /-- Changed instructions are in code that stays as it is. -/
  constant : (∃ r ∈ rs, rewrites (row r).code = true) → c.constant S.job.addr.val old.length 5 = true
  /-- The layout has the symbols at the addresses of the table. -/
  here : ∀ (n : Std.U32) (w : Std.U64), Valued look l S n w → (∃ r ∈ rs, loud r = true ∧ (row r).symbol = n.val) → FieldPlaces.Here c (c.link.key c.program.atoms[i]!.file n.val) w.val
  /-- Thread-local variables have a template, and Bald and the file mean the same thread pointer. -/
  thread : ∀ r ∈ rs, Case.threadCode (row r).code = true → c.view.template.isSome = true ∧ S.layout.tp_addr.val = c.block.2 ∧
    ∃ a b o, c.place (c.link.key c.program.atoms[i]!.file (row r).symbol) = .inside a b o

namespace Held
variable {rs : List bald_elf_abi.Rela} {u : List Std.U8} {c : Case} {i p : Nat} (h : Held look l S rs old u c i p)
include h

omit [ForeignCalls σ] in
theorem near : c.near S.job.addr.val u.length = some p := by rw [h.same,← h.size]; exact h.placed.near

omit [ForeignCalls σ] in
theorem still {k n : Nat} (room : k+n ≤ old.length) : c.file.still (S.job.addr.val+k) n = true := by
  unfold File.still
  refine List.all_eq_true.mpr fun w mem => ?_
  have := h.unwritten w mem
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

omit [ForeignCalls σ] in
theorem free {k n : Nat} (room : k+n ≤ old.length) (some_ : 0 < n) : c.view.sites[S.job.addr.val+k]? = none := GotWords.unlisted fun e mem => by have := h.unlisted e mem; omega

omit [ForeignCalls σ] in
theorem fixed {k n : Nat} (room : k+n ≤ old.length) (some_ : 0 < n) (which : ∃ r ∈ rs, rewrites (row r).code = true) : c.constant (S.job.addr.val+k) n 5 = true :=
  FileRows.constant_part (h.constant which) some_ room

end Held

/-- **One record of a static program**: Bald's turn for it has the effect `e`, which the claim accepts. -/
structure Handled (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (old : List Std.U8) (l : L) (rs : List bald_elf_abi.Rela) (j : Nat)
    (r : bald_elf_abi.Rela) (e : Effect) : Prop where
  loud : loud r = true
  record : e.record = rank rs j
  pair : e.pair = false
  step : ∀ i i' : Std.Usize, i.val = j → i'.val = j+1 → Step M D I look S relas old i i' l l e
  /-- Offsets in the block don't count from here. -/
  quiet : ∀ (c : Case) file, SectionMeans.anchors c file (row r) = false
  right : ∀ {c : Case} {i p : Nat} {u : List Std.U8} (start : Option Nat) (keeps : Key → Bool), Held look l S rs old u c i p → e.holds u → (c.data i).relocs[e.record]! = row r →
    Right c S.job.addr.val c.program.atoms[i]!.file (c.data i) start keeps old u e

/-- **A whole section of a static program**: if each record has such a turn, and no two of them change the same byte, then Bald's loop goes through, each turn has its effect, the other bytes stay,
and the claim accepts the section in each file that has it. -/
theorem static_section {rs : List bald_elf_abi.Rela} {effect : Nat → Effect} {first stop : Std.Usize} (start : first.val = 0) (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ (j : Nat) r, rs[j]? = some r → Apply.Quiet S r old.length ∧ loud r = false ∨ Handled M D I look S relas old l rs j r (effect j))
    (apart : ∀ j j' r r', rs[j]? = some r → rs[j']? = some r' → loud r = true → loud r' = true → j ≠ j' → Apart (effect j).part (effect j').part)
    (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    ∃ u : Slice Std.U8, bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok false, l, u) ∧ u.val.length = old.length ∧
      (∀ j r, rs[j]? = some r → loud r = true → (effect j).holds u.val) ∧
      (∀ q, (∀ j r, rs[j]? = some r → loud r = true → Outside (effect j).part q) → u.val[q]? = old[q]?) ∧
      ∀ (c : Case) (i p : Nat), Held look l S rs old u.val c i p → c.holds i S.job.addr.val = true := by
  let Q : Nat → bald_elf_abi.Rela → Effect → Prop := fun j r e => e = effect j ∧ Handled M D I look S relas old l rs j r e
  have made : ∀ j r, rs[j]? = some r → Apply.Quiet S r old.length ∧ loud r = false ∨ ∃ e, Turning M D I look S relas old l rs (fun j r e => e.part = (effect j).part ∧ Q j r e) j r e := by
    intro j r at_
    refine (each j r at_).imp_right fun h => ⟨effect j,{
      loud := h.loud, record := h.record, pair := fun two => (Bool.false_ne_true (h.pair.symm.trans two)).elim, step := fun i i' is next => h.step i i' is ?_, more := ⟨rfl,rfl,h⟩ }⟩
    rw [h.pair] at next; exact next
  obtain ⟨u,run,size,fields,rest,right⟩ := table_right (M := M) (D := D) (I := I) (Q := Q) (span := fun j => (effect j).part) start count table made apart s big copied
  refine ⟨u,run,size,fun j r at_ some_ => ?_,rest,fun c i p held => ?_⟩
  · obtain ⟨j',r',e,at',turn,holds,which⟩ := fields j r at_ some_
    obtain ⟨_,is,h⟩ := turn.more
    obtain rfl : j' = j := which.resolve_right fun two => Bool.false_ne_true (h.pair.symm.trans two.1)
    rw [← is]; exact holds
  have quiet : ∀ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = false := by
    intro n lt
    have mem : (c.data i).relocs[n]! ∈ (c.data i).relocs.toList := by rw [getElem!_pos (c.data i).relocs n lt]; exact Array.getElem_mem_toList lt
    rw [held.rows] at mem
    obtain ⟨r,mr,is⟩ := List.mem_map.mp mem
    obtain ⟨mr,some_⟩ := List.mem_filter.mp mr
    obtain ⟨j,at_⟩ := List.getElem?_of_mem mr
    rw [← is]
    rcases each j r at_ with ⟨_,no⟩ | h
    · rw [no] at some_; cases some_
    · exact h.quiet ..
  refine right c i S.job.addr.val p none (fun _ => false) held.rows held.size held.data held.placed held.bytes (fun n lt mark => ?_) (fun _ => rfl) (fun j r e at_ turn holds row_ => ?_) (fun w mem => ?_)
  · rw [quiet n lt] at mark; cases mark
  · exact turn.more.2.2.right _ _ held holds row_
  · rcases held.unwritten w mem with h | h
    · exact .inl h
    · exact .inr (.inl (by rw [held.size]; exact h))

#print axioms static_section
end Steps
