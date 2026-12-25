import GroupTables

/-! The rows that the scan of an archive computes for the globals of a member. The parser takes them over when it loads the member. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Sym)
open bald_input_facts.member (GsymMeta)

variable {σ : Type} [Foreign σ] [Calls σ]
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The first field of a symbol record: where its name starts. -/
def nameOf (r : Std.Array Std.U8 24#usize) : Std.U32 :=
  core.num.U32.from_le_bytes (Array.make 4#usize [r.val[0]'(by simp),r.val[1]'(by simp),r.val[2]'(by simp),r.val[3]'(by simp)])

theorem byte_read {r : Std.Array Std.U8 24#usize} {i : Std.Usize} {b} (h : Array.index_usize r i = ok b) (lt : i.val < r.val.length) : b = r.val[i.val] := by
  unfold Array.index_usize at h
  rw [show r[i]? = some (r.val[i.val]) by simp] at h
  exact (same h).symm

theorem row_hashed {rows : bald_input_scan.rows.Rows (σ := σ)} {index r m seen} (h : bald_input_scan.rows.Rows.row rows index r = ok (.Ok (m,seen))) : Hashed rows.keys rows.strtab (nameOf r) m := by
  unfold bald_input_scan.rows.Rows.row at h
  peel h with a0 b0
  peel h with a1 b1
  peel h with a2 b2
  peel h with a3 b3
  peel h with off made
  have off_ : off = nameOf r := by
    rw [← same made,byte_read b0 (by simp),byte_read b1 (by simp),byte_read b2 (by simp),byte_read b3 (by simp)]
    rfl
  subst off_
  peel h with i4 _c
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · exfalso
    peel h with _a _x
    peel h with _a _x
    peel h with _a _x
    peel h with _a _x
    peel h with _a _x
    peel h with _a _x
    peel h with _a _x
    peel h with _a _x
    cases same h
  peel h with a4 _b
  peel h with a5 _b
  peel h with a6 _b
  peel h with a7 _b
  peel h with sh _b
  peel h with p hash
  obtain ⟨name_,hh,cc⟩ := p
  dsimp only [Std.uncurry] at h
  peel h with kind _k
  peel h with at_ _k
  peel h with i8 _k
  peel h with i9 _k
  peel h with p _k
  obtain ⟨kind1,plain⟩ := p
  dsimp only [Std.uncurry] at h
  peel h with flags _k
  peel h with len cast
  peel h with gm kept
  cases same h
  unfold GsymMeta.with_kind at kept
  peel kept with _a _x
  peel kept with _a _x
  peel kept with _a _x
  peel kept with _a _x
  peel kept with _a _x
  peel kept with _a _x
  cases same kept
  exact ⟨name_,hash,by rw [← same cast,UScalar.cast_val_eq]; rfl⟩

/-- Each slot gets the length and the hashes of the name of its record. -/
theorem fill_hashed {rows : bald_input_scan.rows.Rows (σ := σ)} {records slots seen out} (h : bald_input_scan.rows.Rows.fill rows records slots = ok (.Ok seen,out)) :
    List.Forall₂ (fun r m => Hashed rows.keys rows.strtab (nameOf r) m) records.val out.val := by
  unfold bald_input_scan.rows.Rows.fill at h
  peel h with _u whole
  have len : records.val.length = slots.val.length := by
    unfold massert at whole
    obtain ⟨yes,_⟩ | ⟨_,no⟩ := tested whole
    · exact congrArg UScalar.val yes
    · exact (failed no).elim
  unfold bald_input_scan.rows.Rows.fill_loop at h
  let Good (n : Nat) (out : List GsymMeta) : Prop := out.length = records.val.length ∧
    ∀ j < n, ∃ r m, records.val[j]? = some r ∧ out[j]? = some m ∧ Hashed rows.keys rows.strtab (nameOf r) m
  have more {n : Std.Usize} {s t : Slice GsymMeta} {a r m} (old : Good n.val s.val) (at_ : Slice.index_usize records n = ok a)
      (made : bald_input_scan.rows.Rows.row rows n a = ok r) (is : r = .Ok m) (put : Slice.update s n m.1 = ok t) : Good (n.val+1) t.val := by
    subst is
    obtain ⟨lt,is⟩ := slot_ok put
    refine ⟨by rw [is]; simpa using old.1,fun j below => ?_⟩
    by_cases here : j = n.val
    · subst here
      exact ⟨a,m.1,at_ok at_,by rw [is]; simp [lt],row_hashed (seen := m.2) made⟩
    · obtain ⟨r,x,a,b,c⟩ := old.2 j (by omega)
      exact ⟨r,x,a,by rw [is,List.getElem?_set_ne (by omega)]; exact b,c⟩
  have whole {out : Slice GsymMeta} (good : Good records.val.length out.val) : List.Forall₂ (fun r m => Hashed rows.keys rows.strtab (nameOf r) m) records.val out.val := by
    rw [List.forall₂_iff_get]
    refine ⟨good.1.symm,fun j a b => ?_⟩
    obtain ⟨r,m,x,y,z⟩ := good.2 j a
    rw [List.getElem?_eq_getElem a] at x
    rw [List.getElem?_eq_getElem b] at y
    cases x; cases y
    exact z
  have done_ := loop_ok (fun p => p.1.end.val = records.val.length ∧ p.1.start.val ≤ records.val.length ∧ Good p.1.start.val p.2.1.val)
    (fun p => records.val.length - p.1.start.val)
    (fun q => ∀ v, q.1 = .Ok v → List.Forall₂ (fun r m => Hashed rows.keys rows.strtab (nameOf r) m) records.val q.2.val) ?_ ?_ _ _
    ⟨rfl,Nat.zero_le _,len.symm,fun j no => absurd no (Nat.not_lt_zero _)⟩ h
  · exact done_ _ rfl
  · rintro ⟨it,s,b,p⟩ y ⟨stop,upto,good⟩ step
    dsimp only at stop upto good step
    unfold bald_input_scan.rows.Rows.fill_loop.body at step
    peel step with q next
    obtain ⟨o,it'⟩ := q
    obtain ⟨rfl,_⟩ | ⟨rfl,lt,end_,start_⟩ := ParseRun.range_ok next
    · cases same step
    dsimp only [Std.uncurry] at step
    peel step with a at_
    peel step with r made
    peel step with cf go
    obtain ⟨m,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · peel step with t put
      cases same step
      exact ⟨⟨by dsimp only; rw [end_]; exact stop,by dsimp only; omega,by dsimp only; rw [start_]; exact more good at_ made rfl put⟩,by dsimp only; omega⟩
    · peel step with r1 _r
      cases same step
  · rintro ⟨it,s,b,p⟩ y ⟨stop,upto,good⟩ step
    dsimp only at stop upto good step
    unfold bald_input_scan.rows.Rows.fill_loop.body at step
    peel step with q next
    obtain ⟨o,it'⟩ := q
    obtain ⟨rfl,end_⟩ | ⟨rfl,lt,_,_⟩ := ParseRun.range_ok next
    · cases same step
      intro v _
      exact whole (by rw [show records.val.length = it.start.val by omega]; exact good)
    dsimp only [Std.uncurry] at step
    peel step with a at_
    peel step with r made
    peel step with cf go
    obtain ⟨m,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · peel step with t put
      cases same step
    · peel step with r1 back
      cases same step
      intro v is
      dsimp only at is
      subst is
      exact (residual back).elim

/-- The rows that the scan of an archive passed on belong to this member: the scan read the names of the same symbols from the same text,
and changed only flags afterwards. This is assumed of the callers. -/
def Scanned (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (a : bald_input_types.ObjectFile (σ := σ)) : Prop :=
  ∀ keys m, KeysOf storage keys → options.prehashed_globals = some m → m.val.length = (a.symbols.val.drop a.first_global.val).length →
    ∃ rows records slots seen out, bald_input_scan.rows.Rows.fill (σ := σ) rows records slots = ok (.Ok seen,out) ∧ rows.keys = keys ∧ rows.strtab = a.strtab ∧
      List.Forall₂ (fun r x => nameOf r = Sym.st_name x) records.val (a.symbols.val.drop a.first_global.val) ∧
      List.Forall₂ (fun x y => x.len = y.len ∧ x.h = y.h ∧ x.c = y.c) out.val m.val

theorem scan_holds {storage options} {a : bald_input_types.ObjectFile (σ := σ)} (h : Scanned storage options a) : ScanHolds storage options a := by
  intro keys m hashing there len
  obtain ⟨rows,records,slots,seen,out,run,keys_,text,names,kept⟩ := h keys m hashing there len
  have made := fill_hashed run
  rw [keys_,text] at made
  rw [List.forall₂_iff_get] at *
  refine ⟨len.symm,fun i a b => ?_⟩
  have i1 : i < records.val.length := by rw [names.1]; exact a
  have i2 : i < out.val.length := by rw [kept.1]; exact b
  obtain ⟨n,run,size⟩ := made.2 i i1 i2
  obtain ⟨e1,e2,e3⟩ := kept.2 i i2 b
  rw [names.2 i i1 a,e2,e3] at run
  exact ⟨n,run,by rw [← e1]; exact size⟩

#print axioms fill_hashed
#print axioms scan_holds

end bald_input_parse
