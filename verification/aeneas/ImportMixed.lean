import ImportGranted
import Batteries.Tactic.OpenPrivate

/-! **Imports in a table that has rows already**, those of MinGW's older import libraries. Bald puts its own rows behind them, its slots behind theirs, and its
lookup tables and names at the end of the section. The loader then reads both. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open PartialLoop (bound)
open ParseRun (same branched)
open PeBytes (raw)
open ImportSizes ImportGroups ImportArranged ImportLayout ImportTables ImportPlanned ImportGranted PeParts PeStore
open private listing from PeLinkTablesMemory
namespace ImportMixed

/-- The rows of the plan come before its slots, and those before its other parts. -/
theorem mixed_planned {gnu : Bool} {needed : Slice Needed} {dir iat body entry : Std.U64} {t} (ran : plan_mixed_inner needed dir iat body entry gnu = ok (.Ok t))
    (good : Good needed.val) {machine : PeLink.Machine} (width : entry.val = machine.width) (rows : dir.val+t.dir_size.val ≤ iat.val)
    (before : iat.val+t.iat_size.val ≤ body.val) :
    Fits machine t ∧ ∃ (size : Nat) (gs : List Library), Named gs ∧ Full gs ∧ (all gs).Perm needed.val ∧ size = 20*gs.length+20 ∧ dir.val+size ≤ iat.val ∧
      iat.val+room machine.width gs ≤ body.val ∧ Arranged dir.val size body.val iat.val machine.width gs t := by
  unfold plan_mixed_inner at ran
  obtain ⟨r,checked,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨wd,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  have wd_ := width_ok checked
  obtain ⟨gs,grouped,ran⟩ := bound ran
  obtain ⟨named,full,perm⟩ := group_ok grouped
  obtain ⟨r1,rows_,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨size,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (ParseRun.residual ran).elim
  have view : (alloc.vec.Vec.deref gs).val = gs.val := PeBytes.viewed gs
  obtain ⟨snd,clean⟩ := sound named full perm good
  obtain ⟨w,run,entry_,arranged⟩ := plan_at_ok (gs := alloc.vec.Vec.deref gs) (by rw [view]; exact snd) ran
  rw [view] at arranged
  have same_ : w.val = machine.width := by rw [← width]; exact wide run (entry_ ▸ wd_)
  have size_ : size.val = (gs.val.length+1)*20 := bytes_ok rows_
  rw [same_] at arranged
  have extent := arranged.extent
  have slots := arranged.slots_size
  exact ⟨by rw [width,← entry_] at wd_; exact wd_,size.val,gs.val,named,full,perm,by omega,by omega,by omega,arranged⟩

/-- **The loader finds the imports in the section that Bald adds them to**, from the first of Bald's rows on. What is outside Bald's parts stays. -/
theorem mixed_reads {gnu : Bool} {needed : Slice Needed} {dir iat body entry : Std.U64} {t} (ran : plan_mixed_inner needed dir iat body entry gnu = ok (.Ok t))
    (there : needed.val ≠ []) (good : Good needed.val) {machine : PeLink.Machine} (width : entry.val = machine.width) (rows : dir.val+t.dir_size.val ≤ iat.val)
    (before : iat.val+t.iat_size.val ≤ body.val) {rva : Std.U64} (above : 0 < rva.val) (below : rva.val+t.size.val < 2^31) {buf out : Slice Std.U8}
    (wrote : write_into_inner t rva buf = ok (.Ok (),out)) :
    (∀ k n, (∀ p ∈ ImportTable.table machine.width rva rva t, p.off+p.bytes.length ≤ k ∨ k+n ≤ p.off) → part (raw out.val) k n = part (raw buf.val) k n) ∧
      ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw out.val) → ∃ libraries, m.imports machine (rva.val+dir.val) = .ok libraries ∧
        Given libraries needed.val (rva.val+iat.val) t := by
  obtain ⟨fit,size,gs,named,full,perm,rows_,before_,after,arranged⟩ := mixed_planned ran good width rows before
  obtain ⟨_,clean⟩ := sound named full perm good
  obtain ⟨placed_,apart⟩ := placed arranged clean (fun n mem => (good.names n (perm.mem_iff.mp mem)).2) (by omega) (.inr after) above below
  obtain ⟨r,out',go,_,post⟩ := write_into_reads t rva buf machine fit
  rw [wrote] at go
  cases same go
  obtain ⟨_,kept,reads⟩ := post
  have some_ : t.dlls.val ≠ [] := by
    intro none_
    have count := arranged.count
    rw [none_] at count
    have : gs = [] := List.eq_nil_of_length_eq_zero count.symm
    rw [this] at perm
    exact there (List.Perm.nil_eq perm).symm
  refine ⟨kept,fun m holds => ?_⟩
  have read := reads some_ placed_ apart m holds
  refine ⟨_,by have := read.1; rw [arranged.directory] at this; exact this,?_⟩
  have := given (iatRva := rva.val) arranged named full perm
  exact this

private theorem listed {α : Type} {read : Nat → CoreLink.Result (Option α)} {stride : Nat} : ∀ {fuel a : Nat} {xs : List α}, listing read stride fuel a = .ok xs →
    (∀ k (h : k < xs.length), read (a+stride*k) = .ok (some xs[k])) ∧ read (a+stride*xs.length) = .ok none
  | 0, a, xs, h => by simp [listing] at h
  | fuel+1, a, xs, h => by
    unfold listing at h
    obtain ⟨o,here,h⟩ := CoreLink.bind_ok.mp h
    cases o with
    | none => cases h; exact ⟨fun k lt => absurd lt (by simp),by simpa using here⟩
    | some x =>
      obtain ⟨ys,rest,h⟩ := CoreLink.bind_ok.mp h
      cases h
      obtain ⟨each,stop⟩ := listed rest
      have next (k : Nat) : a+stride*(k+1) = a+stride+stride*k := by rw [Nat.mul_succ]; omega
      refine ⟨fun k lt => ?_,by rw [List.length_cons,next]; exact stop⟩
      cases k with
      | zero => simpa using here
      | succ k => rw [next]; simpa using each k (by simpa using lt)

/-- **The loader goes on from the rows of the older libraries to Bald's.** -/
theorem behind {m : PeLink.Tables.Memory} {machine : PeLink.Machine} {a : Nat} {older new : List PeLink.Import}
    (rows : ∀ k (h : k < older.length), m.importRow machine.width (a+20*k) = .ok (some older[k])) (rest : m.imports machine (a+20*older.length) = .ok new)
    (few : older.length+new.length < m.size) : m.imports machine a = .ok (older ++ new) := by
  obtain ⟨each,stop⟩ := listed (show listing _ _ _ _ = _ from rest)
  refine PeLink.Tables.Memory.list_ok (by simpa using few) (fun k lt => ?_) ?_
  · by_cases old : k < older.length
    · rw [rows k old,List.getElem_append_left old]
    · have := each (k-older.length) (by simp at lt; omega)
      rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_cancel' (by omega)] at this
      rw [this,List.getElem_append_right (by omega)]
  · rw [List.length_append,Nat.mul_add,← Nat.add_assoc]
    exact stop

#print axioms behind
#print axioms mixed_planned
#print axioms mixed_reads
end ImportMixed
