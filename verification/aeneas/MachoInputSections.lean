import MachoInputNames
import MachoInputCommands

/-! Sections and their relocation records. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_object_checks (natural_alignment)
open bald_macho_types (Section64 RelocationInfo)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
-- Some steps are needed in only one of the two overflow modes.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  all_goals first
    | (cases same h; simp)
    | exact (failed h).elim

/-- Pass a question mark in a function that also returns what it has changed. -/
macro "paired " h:ident " with " v:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨$v:ident,$e:ident,shape⟩ | ⟨_,_,shape⟩ := ParseRun.branched.mp go
             all_goals subst shape
             case' inr =>
               exfalso
               replace $h:ident := ParseRun.bind_ok.mp $h:ident
               obtain ⟨_,back,$h:ident⟩ := $h:ident
               cases ParseRun.same $h:ident
               exact MachoInput.residual_ok back
             clear go
             try dsimp only at $h:ident))

/-! ## Relocation records -/

/-- The records at `start`. -/
structure Records (d : List Std.U8) (start count : Nat) (v : List RelocationInfo) : Prop where
  fits : start + 8*count ≤ d.length
  count : v.length = count
  row : ∀ (k : Nat) (r : RelocationInfo), v[k]? = some r → RelocOf (field d (start+8*k) 8) r

theorem records_loop (pods : Pods σ) {d : Slice Std.U8} {start count : Std.Usize} (fits : start.val + 8*count.val ≤ d.val.length) : ∀ (n : Nat) (i : Std.Usize)
    (v : alloc.vec.Vec RelocationInfo) {w o}, count.val - i.val = n → i.val ≤ count.val → v.val.length = i.val →
    (∀ (k : Nat) (r : RelocationInfo), v.val[k]? = some r → RelocOf (field d.val (start.val+8*k) 8) r) →
    bald_macho_read.relocations.read_records_loop (σ := σ) ⟨i,count⟩ d start v = ok (w,o) →
    (∃ e, o = some (.Err e)) ∨ o = none ∧ Records d.val start.val count.val w.val := by
  intro n
  induction n with
  | zero =>
    intro i v w o left le long rows h
    unfold bald_macho_read.relocations.read_records_loop at h
    rw [loop] at h
    peel h with r step
    unfold bald_macho_read.relocations.read_records_loop.body at step
    peel step with x go
    obtain ⟨y,it⟩ := x
    rcases ParseRun.range_ok go with ⟨rfl,_⟩ | ⟨_,lt,_⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,fits,by omega,rows⟩
    · simp only at lt; omega
  | succ n ih =>
    intro i v w o left le long rows h
    unfold bald_macho_read.relocations.read_records_loop at h
    rw [loop] at h
    peel h with r step
    unfold bald_macho_read.relocations.read_records_loop.body at step
    peel step with x go
    obtain ⟨y,it⟩ := x
    rcases ParseRun.range_ok go with ⟨_,past⟩ | ⟨rfl,lt,stop,next⟩
    · simp only at past; omega
    · simp only at lt stop next
      peel step with a times
      have times : a.val = i.val * 8 := by
        have : a.val = i.val * (8#usize : Std.Usize).val := by
          first
          | exact ParseRun.times times
          | exact ParseRun.scaled times (Nat.le_trans (by simp; omega) d.property)
        simpa using this
      peel step with p sum
      have sum : p.val = start.val + a.val := by sum sum under d.len
      peel step with x read
      peel step with cf tried
      rcases branched.mp tried with ⟨y,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · obtain ⟨_,is⟩ := read_ok pods.reloc read
        peel step with v1 push
        cases same step
        have push := pushed push
        obtain ⟨a1,b1⟩ := it
        simp only at stop next
        subst stop
        refine ih a1 v1 (by omega) (by omega) (by rw [push,List.length_append,long,next]; rfl) ?_ h
        intro k r at_
        rw [push] at at_
        by_cases old : k < v.val.length
        · rw [List.getElem?_append_left old] at at_
          exact rows k r at_
        · rw [List.getElem?_append_right (by omega)] at at_
          have : k - v.val.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp at_).1
            simp at this; omega
          rw [this] at at_
          cases at_
          rwa [show start.val + 8*k = p.val by omega]
      · peel step with r2 back
        cases same step
        cases same h
        obtain ⟨e,rfl⟩ := residual_is back
        exact .inl ⟨e,rfl⟩

theorem records_ok (pods : Pods σ) {d : Slice Std.U8} {start count : Std.Usize} {v : alloc.vec.Vec RelocationInfo}
    (h : bald_macho_read.relocations.read_records (σ := σ) d start count = ok (.Ok v)) : Records d.val start.val count.val v.val := by
  unfold bald_macho_read.relocations.read_records at h
  peel h with r bound
  pass h with e is
  subst is
  obtain ⟨sum,le⟩ := array_ok bound
  peel h with x run
  obtain ⟨w,o⟩ := x
  rcases records_loop pods (by simp at sum; omega) _ 0#usize _ rfl (by simp) (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) run
    with ⟨e,rfl⟩ | ⟨rfl,is⟩
  · cases same h
  · cases same h
    simpa using is

/-! ## One section -/

theorem type_same (flags : Std.U32) : (flags &&& bald_macho_types.SECTION_TYPE).val = flags.val % 256 := by
  rw [UScalar.val_and,show bald_macho_types.SECTION_TYPE.val = 2^8-1 by simp [bald_macho_types.SECTION_TYPE],Nat.and_two_pow_sub_one_eq_mod]

theorem zero_is {flags : Std.U32} {b : Bool} (h : bald_macho_types.is_zerofill_type flags = ok b) : b = MachoLink.Read.zeroFilled flags.val := by
  unfold bald_macho_types.is_zerofill_type at h
  peel h with i is
  obtain rfl := same is
  have t := type_same flags
  unfold MachoLink.Read.zeroFilled
  rw [← t]
  split at h <;> cases same h
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e]; rfl
  · rename_i a b c
    have a : ¬ (flags &&& bald_macho_types.SECTION_TYPE).val = 1 := fun e => a (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have b : ¬ (flags &&& bald_macho_types.SECTION_TYPE).val = 12 := fun e => b (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have c : ¬ (flags &&& bald_macho_types.SECTION_TYPE).val = 18 := fun e => c (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [List.contains_cons,List.contains_nil,a,b,c,Bool.or_false,Bool.false_eq,Bool.or_eq_false_iff,beq_eq_false_iff_ne,ne_eq,not_false_eq_true,and_self]

/-- What Bald makes of a header, given where its records are. -/
structure Pushed (d : List Std.U8) (sc : Section64) (s : MachoSection) : Prop where
  segname : nameOf s.segname = named sc.segname.val
  sectname : nameOf s.sectname = named sc.sectname.val
  addr : s.addr = sc.addr
  size : s.size = sc.size
  offset : s.offset = sc.offset
  flags : s.flags = sc.flags
  few : sc.align.val < 32
  align : s.align_pow2.val = if sc.flags.val % 256 = 3 then max sc.align.val 2 else if sc.flags.val % 256 = 4 then max sc.align.val 3
    else if sc.flags.val % 256 = 0xe then max sc.align.val 4 else sc.align.val
  extras : s.extras = none
  relocs : named sc.segname.val = "__DWARF" ∧ s.relocs.val = [] ∨ Records d sc.reloff.val sc.nreloc.val s.relocs.val
  names : (∃ b, Padded b s.segname.val) ∧ ∃ b, Padded b s.sectname.val

private theorem max_is (a b : Std.U32) : (core.cmp.impls.OrdU32.max a b).val = max a.val b.val := by
  simp

theorem align_ok {sc : Section64} {a : Std.U32} (h : natural_alignment sc = ok a) :
    a.val = if sc.flags.val % 256 = 3 then max sc.align.val 2 else if sc.flags.val % 256 = 4 then max sc.align.val 3
      else if sc.flags.val % 256 = 0xe then max sc.align.val 4 else sc.align.val := by
  unfold natural_alignment at h
  peel h with i is
  obtain rfl := same is
  rw [← type_same sc.flags]
  split at h <;> cases same h
  · rename_i e; rw [e,max_is]; rfl
  · rename_i e; rw [e,max_is]; rfl
  · rename_i e; rw [e,max_is]; rfl
  · rename_i a b c
    have a : ¬ (sc.flags &&& bald_macho_types.SECTION_TYPE).val = 3 := fun e => a (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have b : ¬ (sc.flags &&& bald_macho_types.SECTION_TYPE).val = 4 := fun e => b (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have c : ¬ (sc.flags &&& bald_macho_types.SECTION_TYPE).val = 0xe := fun e => c (UScalar.eq_of_val_eq (by rw [e]; rfl))
    rw [ite_eq_right a,ite_eq_right b,ite_eq_right c]

theorem same_bytes (a b : Std.Array Std.U8 16#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  have all : ∀ x y : List Std.U8, x.length = y.length →
      List.allM (fun (p : Std.U8 × Std.U8) => do let c ← core.cmp.PartialEqU8.ne p.1 p.2; ok (!c)) (List.zip x y) = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil => intro y len; cases y <;> [rfl; cases len]
    | cons u x step =>
      intro y len
      rcases y with _ | ⟨v,y⟩
      · simp at len
      · simp only [List.zip_cons_cons,List.allM]
        by_cases e : u = v
        · have := step y (by simpa using len)
          simp [liftFun2] at this
          simp [liftFun2,e,this]
        · simp [liftFun2,e]; rfl
  unfold core.array.equality.PartialEqArray.eq
  have len : a.length = b.length := by simp [Std.Array.length]
  rw [ite_eq_left len]
  simpa using all a.val b.val (by simp)

theorem dwarf_ok {sc : Section64} (h : bald_macho_read.relocations.is_dwarf sc = ok true) : named sc.segname.val = "__DWARF" := by
  unfold bald_macho_read.relocations.is_dwarf at h
  rw [same_bytes] at h
  have eq : sc.segname.val = [95#u8,95#u8,68#u8,87#u8,65#u8,82#u8,70#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := by
    simpa [Array.make] using h
  rw [eq]
  decide

theorem needed_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {sc : Section64} {v : alloc.vec.Vec RelocationInfo} {w : alloc.vec.Vec Std.I32}
    (h : bald_macho_read.relocations.read_needed (σ := σ) nm d sc false = ok (.Ok (v,w))) :
    w.val = [] ∧ (named sc.segname.val = "__DWARF" ∧ v.val = [] ∨ Records d.val sc.reloff.val sc.nreloc.val v.val) := by
  unfold bald_macho_read.relocations.read_needed at h
  peel h with b test
  split at h
  · rename_i yes
    cases same h
    rw [yes] at test
    exact ⟨rfl,.inl ⟨dwarf_ok test,rfl⟩⟩
  · unfold bald_macho_read.relocations.read at h
    peel h with i wide
    obtain rfl := same wide
    peel h with j wide1
    obtain rfl := same wide1
    peel h with r read
    pass h with u is
    subst is
    simp only [Bool.false_eq_true,ite_false] at h
    cases same h
    have := records_ok pods read
    rw [widened,widened] at this
    exact ⟨rfl,.inr this⟩

theorem section_pushed (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {sc : Section64} {number} {t t' : alloc.vec.Vec MachoSection}
    (h : read_section (σ := σ) nm d sc false number t = ok (.Ok (),t')) : ∃ s, t'.val = t.val ++ [s] ∧ Pushed d.val sc s := by
  unfold read_section at h
  peel h with r needed
  paired h with y is
  subst is
  obtain ⟨relocs,values⟩ := y
  obtain ⟨no_values,relocs_⟩ := needed_ok pods needed
  peel h with r1 checked_
  paired h with u fine
  peel h with o seg
  peel h with r2 seg_
  paired h with g is
  subst is
  peel h with o1 sect
  peel h with r3 sect_
  paired h with g1 is
  subst is
  split at h
  · peel h with e message
    cases same h
  rename_i few
  simp only [Bool.false_eq_true,ite_false] at h
  peel h with r4 unwound
  paired h with u fine
  peel h with a align
  peel h with x extras
  peel h with t1 push
  cases same h
  refine ⟨_,pushed push,?_⟩
  have named_ : ∀ {o : Option bald_macho_section_name.SectionName} {F} {inst} {f : F} {g}, core.option.Option.Insts.AnyhowContextTNever.with_context
      alloc.string.String.Insts.CoreFmtDisplay inst o f = ok (core.result.Result.Ok g) → o = some g := by
    intro o F inst f g h
    cases o with
    | none => simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at h
    | some x => simpa [core.option.Option.Insts.AnyhowContextTNever.with_context] using h
  obtain rfl := named_ seg_
  obtain rfl := named_ sect_
  have none_ : x = none := by
    unfold beside at extras
    peel extras with b empty
    have : b = true := by
      simpa [alloc.vec.Vec.is_empty,no_values,eq_comm] using empty
    subst this
    simpa [eq_comm] using extras
  exact ⟨name_kept seg,name_kept sect,rfl,rfl,rfl,rfl,by scalar_tac,align_ok align,none_,relocs_,⟨_,field_padded seg⟩,⟨_,field_padded sect⟩⟩

#print axioms section_pushed

/-! ## The sections of a segment -/

/-- The headers of a segment, before the one at `i`. -/
structure Headers (command : List Std.U8) (n i : Nat) (it : core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) bald_macho_read.section_headers.closure) : Prop where
  room : 72 + 80*n ≤ command.length
  stop : it.iter.end.val = n
  start : it.iter.start.val = i
  first : it.f.1 = 72#usize
  stride : it.f.2.1 = 80#usize
  wide : it.f.2.2.1 = false
  bytes : it.f.2.2.2.val = command

abbrev headers_next := core.iter.adapters.map.Map.next (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
  (bald_macho_read.section_headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSection64Error (σ := σ))

theorem headers_ok (pods : Pods σ) {command : List Std.U8} {n i : Nat} {it it' o} (at_ : Headers command n i it) (h : headers_next (σ := σ) it = ok (o,it')) :
    (o = none ∧ n ≤ i) ∨ i < n ∧ ((∃ e, o = some (.Err e)) ∨ ∃ sc, o = some (.Ok sc) ∧ SectionOf (field command (72+80*i) 80) sc ∧ Headers command n (i+1) it') := by
  obtain ⟨it,f1,f2,f3,f4⟩ := it
  obtain ⟨room,stop,start,rfl,rfl,rfl,rfl⟩ := at_
  unfold headers_next core.iter.adapters.map.Map.next at h
  peel h with x go
  obtain ⟨y,it1⟩ := x
  rcases ParseRun.range_ok go with ⟨rfl,past⟩ | ⟨rfl,lt,stop1,next⟩
  · cases same h
    exact .inl ⟨rfl,by simp only at past stop start; omega⟩
  · simp only at lt stop1 next stop start room
    refine .inr ⟨by omega,?_⟩
    peel h with z run
    obtain ⟨r,f⟩ := z
    cases same h
    unfold bald_macho_read.section_headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultSection64Error.call_mut at run
    dsimp only at run
    peel run with a times
    have times : a.val = it.start.val * 80 := by
      have : a.val = it.start.val * (80#usize : Std.Usize).val := by
        first
        | exact ParseRun.times times
        | exact ParseRun.scaled times (Nat.le_trans (by simp; omega) f4.property)
      simpa using this
    peel run with p sum
    have sum : p.val = 72 + a.val := by
      have : p.val = (72#usize : Std.Usize).val + a.val := by sum sum under f4.len
      simpa using this
    simp only [Bool.false_eq_true,ite_false] at run
    peel run with r1 read
    cases same run
    cases r with
    | Err e => exact .inl ⟨e,rfl⟩
    | Ok sc =>
      obtain ⟨_,is⟩ := read_ok pods.section_ read
      refine .inr ⟨sc,rfl,?_,room,by rw [stop1]; exact stop,by simp only; omega,rfl,rfl,rfl,rfl⟩
      rwa [show 72+80*i = p.val by omega]

/-- One section after another, from header `i` on. -/
def Added (d command : List Std.U8) (n i : Nat) (t t' : List MachoSection) (r r' : List Std.U32) : Prop :=
  ∃ more slots, t' = t ++ more ∧ r' = r ++ slots ∧ more.length = n-i ∧ slots.length = n-i ∧ ∀ (k : Nat) (s : MachoSection), more[k]? = some s →
    ∃ sc, SectionOf (field command (72+80*(i+k)) 80) sc ∧ Pushed d sc s ∧ slots[k]? = some sc.reserved1

theorem sections_loop (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {command : List Std.U8} {n : Nat} : ∀ (m i : Nat) {it} {t t' : alloc.vec.Vec MachoSection}
    {r r' : alloc.vec.Vec Std.U32} {o}, n - i = m → Headers command n i it → read_sections_loop (σ := σ) it nm d false t r = ok (t',r',o) →
    (∃ e, o = some (.Err e)) ∨ o = none ∧ Added d.val command n i t.val t'.val r.val r'.val := by
  intro m
  induction m with
  | zero =>
    intro i it t t' r r' o left at_ h
    unfold read_sections_loop at h
    rw [loop] at h
    peel h with c step
    unfold read_sections_loop.body at step
    peel step with x go
    obtain ⟨y,it1⟩ := x
    rcases headers_ok pods at_ go with ⟨rfl,_⟩ | ⟨lt,_⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,[],[],by simp,by simp,by simp [left],by simp [left],by simp⟩
    · omega
  | succ m ih =>
    intro i it t t' r r' o left at_ h
    unfold read_sections_loop at h
    rw [loop] at h
    peel h with c step
    unfold read_sections_loop.body at step
    peel step with x go
    obtain ⟨y,it1⟩ := x
    -- A step that returns an error ends the loop.
    have ends : ∀ {e : anyhow.Error} {t1 : alloc.vec.Vec MachoSection} {r1 : alloc.vec.Vec Std.U32}, (do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) (.Err e)
        ok (done (t1,r1,some r3))) = ok c → ∃ e, o = some (.Err e) := by
      intro e t1 r1 step
      peel step with r3 back
      cases same step
      cases same h
      obtain ⟨e,rfl⟩ := residual_is back
      exact ⟨e,rfl⟩
    rcases headers_ok pods at_ go with ⟨_,past⟩ | ⟨lt,⟨e,rfl⟩ | ⟨sc,rfl,is,more⟩⟩
    · omega
    · peel step with cf tried
      rcases branched.mp tried with ⟨_,no,_⟩ | ⟨_,_,rfl⟩
      · cases no
      · exact .inl (ends step)
    · peel step with cf tried
      rcases branched.mp tried with ⟨_,same_,rfl⟩ | ⟨_,no,_⟩
      case inr => cases no
      cases same_
      dsimp only at step
      peel step with r1 small
      peel step with r2 mapped_
      peel step with cf1 tried1
      rcases branched.mp tried1 with ⟨number,rfl,rfl⟩ | ⟨_,_,rfl⟩
      case inr => exact .inl (ends step)
      dsimp only at step
      peel step with id made
      peel step with z run
      obtain ⟨r3,t1⟩ := z
      peel step with cf2 tried2
      rcases branched.mp tried2 with ⟨u,rfl,rfl⟩ | ⟨_,_,rfl⟩
      case inr => exact .inl (ends step)
      dsimp only at step
      peel step with r4 push
      cases same step
      have push := pushed push
      obtain ⟨s,added_,is_s⟩ := section_pushed pods run
      rcases ih (i+1) (by omega) more h with bad | ⟨none_,more,slots,ht,hr,long,longs,each⟩
      · exact .inl bad
      · refine .inr ⟨none_,s :: more,sc.reserved1 :: slots,by rw [ht,added_]; simp,by rw [hr,push]; simp,by simp; omega,by simp; omega,?_⟩
        intro k s1 at_
        cases k with
        | zero =>
          cases at_
          exact ⟨sc,is,is_s,rfl⟩
        | succ k =>
          obtain ⟨sc1,is1,p1,r1⟩ := each k s1 (by simpa using at_)
          exact ⟨sc1,by rwa [show i+(k+1) = i+1+k by omega],p1,by simpa using r1⟩

theorem segment_ok (pods : Pods σ) {nm : Str} {d command : Slice Std.U8} {t t' : alloc.vec.Vec MachoSection} {r r' : alloc.vec.Vec Std.U32}
    (h : read_sections (σ := σ) nm d command false t r = ok (.Ok (),t',r')) :
    72 + 80*num command.val 64 4 ≤ command.val.length ∧ Added d.val command.val (num command.val 64 4) 0 t.val t'.val r.val r'.val := by
  unfold read_sections at h
  peel h with x head
  replace h := bind_ok.mp h
  obtain ⟨_,go,h⟩ := h
  rcases branched.mp go with ⟨it,rfl,rfl⟩ | ⟨_,_,rfl⟩
  case inr =>
    dsimp only at h
    peel h with r1 back
    cases same h
    exact (residual_ok back).elim
  unfold bald_macho_read.section_headers at head
  simp only [Bool.false_eq_true,ite_false] at head
  peel head with y read
  pass head with seg is
  subst is
  obtain ⟨_,count⟩ := read_ok pods.segment read
  rw [show (0#usize : Std.Usize).val = 0 from rfl,num_part _ _ _ _ _ (by decide)] at count
  peel head with c wide
  obtain rfl := same wide
  peel head with o size
  peel head with r1 fine
  pass head with bytes_ is
  subst is
  peel head with r2 bound
  pass head with e is
  subst is
  obtain ⟨sum,le⟩ := array_ok bound
  have product := Usize.checked_mul_bv_spec (UScalar.cast .Usize seg.nsects) 80#usize
  have size : Usize.checked_mul (UScalar.cast .Usize seg.nsects) 80#usize = some bytes_ := by
    rw [same size]
    cases o with
    | none => simp [core.option.Option.Insts.AnyhowContextTNever.context] at fine
    | some x => simpa [core.option.Option.Insts.AnyhowContextTNever.context] using fine
  rw [size] at product
  have product := product.2.1
  rw [widened,count] at product
  have room : 72 + 80*num command.val 64 4 ≤ command.val.length := by simp at sum product; omega
  refine ⟨room,?_⟩
  peel head with m map
  cases same head
  cases same map
  dsimp only at h
  peel h with z run
  obtain ⟨t1,r1,o⟩ := z
  rcases sections_loop pods _ 0 rfl ⟨room,by rw [widened]; exact count,rfl,rfl,rfl,rfl,rfl⟩ run with ⟨e,rfl⟩ | ⟨rfl,added_⟩
  · cases same h
  · cases same h
    exact added_

end MachoInput
