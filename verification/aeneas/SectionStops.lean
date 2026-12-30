import SectionTable
import ApplyDecide

/-! Bald's loop over a section whose records can also stop the link: with an error, or with the effects of all turns. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8}

/-- Record `i` stops the link, if `part` of the section is as it was in `old`. -/
def Stops (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (old : List Std.U8) (l : L) (i : Std.Usize) (part : Nat × Nat) : Prop :=
  ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same part s.val old → ∃ (r : bald_elf_abi.Rela) (e : anyhow.Error) (l' : L) (d : Bool) (u : Slice Std.U8),
    bald_reloc_records.Relocations.at relas i = ok r ∧ row.Section.direct S s r = ok (false,s) ∧ row.Section.row M D I look S l false s r = ok (.Err e,l',d,u)

/-- The loop from record `i` on ends with an error. -/
def Fails (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (stop : Std.Usize) (l : L) (i : Std.Usize) (s : Slice Std.U8) : Prop :=
  ∃ e l' u, run_loop M D I look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets S.debug S.dtp S.deletions S.jump_flip S.first_edit S.direct_words l s relas stop false i =
    ok (.Err e,l',u)

theorem Fails.before {stop i j : Std.Usize} {l l1 : L} {s s1 : Slice Std.U8} {ps : Apply.Pieces} (h : i.val < stop.val) (one : Apply.Turn M D I look S relas i j l l1 false false s s1 ps)
    (rest : Fails M D I look S relas stop l1 j s1) : Fails M D I look S relas stop l i s := by
  obtain ⟨e,l2,u,rest⟩ := rest
  refine ⟨e,l2,u,?_⟩
  rw [run_loop,loop.eq_def]
  simp only [one.body h,bind_ok]
  exact rest

theorem Stops.fails {stop i : Std.Usize} {l : L} {s : Slice Std.U8} {part : Nat × Nat} (h : i.val < stop.val) (one : Stops M D I look S relas old l i part) (big : Apply.Roomy s) (size : s.val.length = old.length)
    (same : Same part s.val old) : Fails M D I look S relas stop l i s := by
  obtain ⟨r,e,l',d,u,at_,slow,bad⟩ := one s big size same
  have top : stop.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨m,add,wrap,next⟩ := Straight.plusSize i 1#usize (by simp; omega)
  have h : i < stop := by simp [UScalar.lt_equiv]; omega
  refine ⟨e,l',u,?_⟩
  rw [run_loop,loop.eq_def]
  stops [run_loop.body,h,at_,add,wrap,slow,bad,uncurry]

/-- **The loop stops with an error, or no record does so.** Each record is quiet, has a turn, or stops the link. The parts of the turns (`span`) don't overlap, so each record finds the section as it was. -/
theorem stops_or_turns {Ready : L → Prop} {rs : List bald_elf_abi.Rela} {behind : Nat → Bool} {span : Nat → Nat × Nat} {Q : Nat → bald_elf_abi.Rela → Effect → Prop} {stop : Std.Usize} (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ j r, rs[j]? = some r → behind j = false → (Apply.Quiet S r old.length ∧ loud r = false ∧ behind (j+1) = false ∨
      ∃ e, Turning M D I look S relas old Ready rs (fun j r e => e.part = span j ∧ Q j r e) j r e ∧ behind (j+1) = e.pair) ∨ loud r = true ∧ ∀ i : Std.Usize, i.val = j → ∀ l, Ready l → Stops M D I look S relas old l i (span j))
    (single : ∀ j, behind j = true → behind (j+1) = false)
    (apart : ∀ j j' r r', rs[j]? = some r → rs[j']? = some r' → loud r = true → loud r' = true → behind j = false → behind j' = false → j ≠ j' → Apart (span j) (span j')) :
    ∀ (first : Std.Usize) (s : Slice Std.U8) (l : L), Ready l → first.val ≤ rs.length → behind first.val = false → Apply.Roomy s → s.val.length = old.length →
      (∀ j r, first.val ≤ j → rs[j]? = some r → loud r = true → behind j = false → Same (span j) s.val old) →
      Fails M D I look S relas stop l first s ∨ ∀ j r, first.val ≤ j → rs[j]? = some r → behind j = false → Apply.Quiet S r old.length ∧ loud r = false ∧ behind (j+1) = false ∨
        ∃ e, Turning M D I look S relas old Ready rs (fun j r e => e.part = span j ∧ Q j r e) j r e ∧ behind (j+1) = e.pair := by
  intro first s l ready le free big size fresh
  induction left : rs.length-first.val using Nat.strong_induction_on generalizing first s l with
  | _ n ih =>
    by_cases done : first.val = rs.length
    · exact .inr fun j r low at_ => absurd (List.getElem?_eq_some_iff.mp at_).1 (by omega)
    have lt : first.val < rs.length := by omega
    have at_ := List.getElem?_eq_getElem lt
    have small : rs.length ≤ Std.Usize.max := by rw [← count]; scalar_tac
    have go (m : Nat) (fits : first.val+m ≤ rs.length) : ∃ k : Std.Usize, k.val = first.val+m := ⟨Std.Usize.ofNatCore (first.val+m) (by scalar_tac),by simp⟩
    rcases each _ _ at_ free with (⟨quiet,type,after⟩ | ⟨e,turn,after⟩) | ⟨some_,stops⟩
    · obtain ⟨k,is⟩ := go 1 (by omega)
      obtain ⟨a,b⟩ := Apply.row_quiet (M := M) (look := look) (l := l) (s := s) D I false (by rw [size]; exact quiet)
      rcases ih (rs.length-k.val) (by omega) k s l ready (by omega) (by rw [is]; exact after) big size (fun j r low => fresh j r (by omega)) rfl with h | h
      · exact .inl (h.before (by omega) ⟨_,table first _ at_,.none s,.inr ⟨false,a,b,by simpa using is⟩⟩)
      · refine .inr fun j r low there free' => ?_
        by_cases here : j = first.val
        · subst here; obtain rfl := Option.some.inj (at_.symm.trans there); exact .inl ⟨quiet,type,after⟩
        · exact h j r (by omega) there free'
    · have fits : first.val+(1+e.pair.toNat) ≤ rs.length := by
        cases p : e.pair with
        | false => simp only [Bool.toNat_false]; omega
        | true =>
          obtain ⟨r',there,_⟩ := turn.pair p
          have := (List.getElem?_eq_some_iff.mp there).1
          simp only [Bool.toNat_true]; omega
      obtain ⟨k,is⟩ := go _ fits
      obtain ⟨l1,ready1,one⟩ := turn.step first k rfl (by omega) l ready
      have part := turn.more.1
      obtain ⟨r,m,here,size',away,_,way⟩ := one.run s big size (by rw [part]; exact fresh _ _ (Nat.le_refl _) at_ turn.loud free)
      have big' : Apply.Roomy m := by unfold Apply.Roomy at big ⊢; omega
      have next : behind k.val = false := by
        rw [is]
        cases p : e.pair with
        | false => rw [p] at after; exact after
        | true => rw [p] at after; exact single _ after
      rcases ih (rs.length-k.val) (by omega) k m l1 ready1 (by omega) next big' size' (fun j r' low there some_ free' q a b => by
        rw [away q ?_]
        · exact fresh j r' (by omega) there some_ free' q a b
        · rw [part]
          exact (apart _ _ _ _ at_ there turn.loud some_ free free' (by omega) q).resolve_right (by unfold Outside; omega)) rfl with h | h
      · refine .inl (h.before (by omega) ⟨r,here,one_piece (by omega) (by rw [size]; exact one.room) away,?_⟩)
        rcases way with ⟨a,b,c⟩ | ⟨a,b⟩
        · exact .inl ⟨a,by rw [one.next,b]; rfl,c,rfl⟩
        · exact .inr ⟨e.pair,a,b,one.next⟩
      · refine .inr fun j r low there free' => ?_
        by_cases here : j = first.val
        · subst here; obtain rfl := Option.some.inj (at_.symm.trans there); exact .inr ⟨e,turn,after⟩
        by_cases past : k.val ≤ j
        · exact h j r past there free'
        · exfalso
          have : j = first.val+1 ∧ e.pair = true := by
            cases p : e.pair with
            | false => rw [p] at is; simp only [Bool.toNat_false] at is; exfalso; omega
            | true => rw [p] at is; simp only [Bool.toNat_true] at is; exact ⟨by omega,rfl⟩
          rw [this.1,after,this.2] at free'; cases free'
    · exact .inl ((stops first rfl l ready).fails (by omega) big size (fresh _ _ (Nat.le_refl _) at_ some_ free))

#print axioms stops_or_turns
end Steps
