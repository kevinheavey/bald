import DsoAcceptDynamic
import DsoReference
import DsoRefs
import DsoScan

set_option linter.unusedSimpArgs false

/-! Bald accepts each symbol of a tidy library. -/
open Aeneas Aeneas.Std Result ParseRun HashedNames
namespace bald_dynamic
open bald_elf_abi (Sym)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The lists of a scan have at most `n` elements, and the names with versions have at most 2^33 bytes for each. -/
structure DynsymPart.Within (p : DynsymPart) (n : Nat) : Prop where
  keys : p.keys.keys.val.length ≤ n
  symbols : p.keys.symbols.val.length ≤ n
  versioned : p.keys.versioned.val.length ≤ n
  bytes : p.keys.bytes.val.length ≤ n * 2^33
  refs : p.refs.val.length ≤ n
  undefs : p.strong_undefs.val.length ≤ n
  /-- Only joining scans puts one behind another. -/
  later : p.keys.later.val = []

/-- The calls outside of the translation that reading a symbol needs. -/
structure SymbolCalls (σ : Type) [Foreign σ] [Calls σ] : Prop where
  scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n
  owner : ∀ s, ∃ o, bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) s = ok o
  /-- Allocate a versioned name of up to 16 GiB. -/
  slices : ∀ st (n : Std.Usize), n.val < 2^34 → ∃ s, bald_input_storage.LinkStorage.slice (σ := σ) core.marker.CopyU8 st n 64#u8 = ok s

/-- The allocated spelling has room for both names and the separator. -/
theorem spelling_accepts (joins : Joins σ) (calls : SymbolCalls σ) (st : bald_input_storage.LinkStorage (σ := σ))
    (text version : Slice Std.U8) (wide : 2^63 ≤ Std.Usize.max)
    (short : text.val.length < 2^32) (brief : version.val.length < 2^32) :
    Gives (versioned_reference st text version) (fun _ => True) := by
  obtain ⟨a,add1,add1',a_⟩ := Straight.plusSize (Slice.len text) 1#usize (by simp; omega)
  obtain ⟨n,add2,add2',n_⟩ := Straight.plusSize a (Slice.len version) (by rw [a_]; simp; omega)
  have size : n.val = text.val.length + 1 + version.val.length := by rw [n_,a_]; simp
  obtain ⟨dst,allocated⟩ := calls.slices st n (by omega)
  have room : dst.val.length = text.val.length + 1 + version.val.length := by rw [joins.fill allocated]; simp [size]
  obtain ⟨⟨⟨base,tail⟩,back⟩,cut,l,r,_⟩ := Straight.result (core.slice.Slice.split_at_mut.spec dst (Slice.len text) (by simp; omega))
  have length : tail.val.length = 1 + version.val.length := by
    change tail.val.length = dst.val.length - (Slice.len text).val at r
    simp [r,room,Nat.add_assoc]
  obtain ⟨⟨w,put⟩,at_,_,len,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨1#usize⟩ tail
    (by change 1 ≤ tail.val.length; omega))
  obtain ⟨_,copy,rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 base text l)
  obtain ⟨_,done,rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 w version (by
    change w.val.length = tail.val.length - 1 at len
    change w.val.length = version.val.length; omega))
  simp only [versioned_reference,add1,add1',add2,add2',lift,Std.bind_ok,allocated,cut,uncurry,copy,
    core.slice.index.Slice.index_mut,at_,done]
  exact ⟨_,rfl,trivial⟩

/-- Bald can read symbol `i`: its name is in the string table, and so are the versions that it wants. -/
structure Readable (d : Dynsyms (σ := σ)) (i : Nat) (y : Sym) : Prop where
  label : y.st_name.val < d.strtab.val.length
  /-- The version entry, without the bit that hides it. -/
  defined : ∀ n, d.library.versym.bind (·.val[i]?) = some n → y.st_info.val / 16 ≠ 0 → y.st_shndx ≠ 0#u16 →
    ¬ (y.st_other.val % 4 = 1 ∨ y.st_other.val % 4 = 2) → 1 < n.val % 32768 →
    ∃ v, held d.library.versions.val (n.val % 32768) = some v ∧ v.val.length < 2^32
  wanted : ∀ n, d.library.versym.bind (·.val[i]?) = some n → y.st_info.val / 16 ≠ 0 → y.st_shndx = 0#u16 → 1 < n.val % 32768 →
    ∃ v, held (needsOf d.library).val (n.val % 32768) = some v ∧ v.«name».val.length < 2^32
  /-- LLD refuses a local symbol after the first global one, and a definition with version index 0. -/
  strict : d.library.lld = true → d.first.val ≤ i → y.st_info.val / 16 ≠ 0 ∧ (y.st_shndx ≠ 0#u16 → ¬ (y.st_other.val % 4 = 1 ∨ y.st_other.val % 4 = 2) →
    d.library.versym.isSome → ∃ n, d.library.versym.bind (·.val[i]?) = some n ∧ n.val % 32768 ≠ 0)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem push_accepts {b : KeyListBuilder} {n : Nat} (k : b.keys.val.length ≤ n) (s : b.symbols.val.length ≤ n) (v : b.versioned.val.length ≤ n)
    (y : b.bytes.val.length ≤ n * 2^33) (few : n < 2^28) (wide : 2^63 ≤ Std.Usize.max) (text : Slice Std.U8) (i : Std.Usize) (hidden : Bool)
    (version : Option (Slice Std.U8)) (short : text.val.length < 2^32) (small : ∀ x, version = some x → x.val.length < 2^32) :
    ∃ b', b.push text i hidden version = ok b' ∧ b'.keys.val.length ≤ n+1 ∧ b'.symbols.val.length ≤ n+1 ∧ b'.versioned.val.length ≤ n+1 ∧
      b'.bytes.val.length ≤ (n+1) * 2^33 ∧ b'.later = b.later := by
  obtain ⟨k1,push1,k1_⟩ := push_gives b.keys text (by omega)
  obtain ⟨k2,push2,k2_⟩ := push_gives b.symbols (UScalar.cast .U32 i) (by omega)
  have first : ∃ p : alloc.vec.Vec (Slice Std.U8) × alloc.vec.Vec Std.U32, (if hidden then ok (b.keys,b.symbols) else do
      let v2 ← alloc.vec.Vec.push b.keys text
      let i ← lift (UScalar.cast .U32 i)
      let v3 ← alloc.vec.Vec.push b.symbols i
      ok (v2,v3)) = ok p ∧ p.1.val.length ≤ n+1 ∧ p.2.val.length ≤ n+1 := by
    cases hidden with
    | true => exact ⟨_,rfl,by dsimp only; omega,by dsimp only; omega⟩
    | false => exact ⟨(k1,k2),by simp only [Bool.false_eq_true,ite_false,push1,push2,lift,Std.bind_ok],show k1.val.length ≤ n+1 by omega,show k2.val.length ≤ n+1 by omega⟩
  obtain ⟨p,first,p1,p2⟩ := first
  unfold KeyListBuilder.push
  rw [show (if hidden then ok false else ok (core.option.Option.is_some version)) =
      ok (!hidden && version.isSome) by cases hidden <;> cases version <;> rfl,Std.bind_ok]
  simp only [first,Std.bind_ok,uncurry]
  cases version with
  | none => exact ⟨_,rfl,p1,p2,show b.versioned.val.length ≤ n+1 by omega,Nat.le_trans y (Nat.mul_le_mul_right _ (Nat.le_succ n)),rfl⟩
  | some x =>
    have small := small x rfl
    obtain ⟨a,add1,add1',a_⟩ := Straight.plusSize (Slice.len text) 1#usize (by simp; omega)
    obtain ⟨c,add2,add2',c_⟩ := Straight.plusSize a (Slice.len x) (by rw [a_]; simp; omega)
    obtain ⟨w,push3,w_⟩ := push_gives b.versioned (alloc.vec.Vec.len b.bytes,c,UScalar.cast .U32 i) (by omega)
    obtain ⟨y1,extend1,y1_⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 b.bytes text (fun _ _ => rfl) (by omega))
    have y1_ : y1.val.length = b.bytes.val.length + text.val.length := by rw [y1_]; simp
    obtain ⟨y2,push4,y2_⟩ := push_gives y1 64#u8 (by omega)
    obtain ⟨y3,extend2,y3_⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 y2 x (fun _ _ => rfl) (by omega))
    have y3_ : y3.val.length = y2.val.length + x.val.length := by rw [y3_]; simp
    simp only [add1,add1',add2,add2',lift,Std.bind_ok,push3,extend1,push4,extend2]
    exact ⟨_,rfl,p1,p2,show w.val.length ≤ n+1 by omega,show y3.val.length ≤ (n+1)*2^33 by omega,rfl⟩

theorem DynsymPart.Within.more {p : DynsymPart} {n m : Nat} (h : p.Within n) (le : n ≤ m) : p.Within m :=
  ⟨by have := h.keys; omega,by have := h.symbols; omega,by have := h.versioned; omega,Nat.le_trans h.bytes (Nat.mul_le_mul_right _ le),by have := h.refs; omega,
    by have := h.undefs; omega,h.later⟩

/-- The version entry without the bit that hides it. -/
theorem seen_index (x : Std.U16) : (x &&& ~~~ bald_elf_types.VERSYM_HIDDEN).val = x.val % 32768 := by
  rw [bald_elf_types.VERSYM_HIDDEN]
  show (x.bv &&& ~~~ 32768#16).toNat = _
  rw [show (~~~ 32768#16) = 32767#16 from rfl,BitVec.toNat_and,show (32767#16).toNat = 2^15-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem symbol_accepts (host : Host σ) (joins : Joins σ) (calls : SymbolCalls σ) {d : Dynsyms (σ := σ)}
    (needs : ∃ names, parse_verneed (σ := σ) d.library.data d.library.sections = ok names) (short : d.strtab.val.length < 2^32) {i : Std.Usize} {y : Sym}
    (read : Readable d i.val y) {part : DynsymPart} (kept : Kept d part) {n : Nat} (within : part.Within n) (few : n < 2^28) (wide : 2^63 ≤ Std.Usize.max) :
    ∃ part', d.symbol i y part = ok (.Ok (),part') ∧ part'.Within (n+1) ∧ Kept d part' := by
  suffices gives : Gives (d.symbol i y part) fun r => r.1 = .Ok () ∧ r.2.Within (n+1) ∧ Kept d r.2 by
    obtain ⟨⟨r,p⟩,run,rfl,rest⟩ := gives
    exact ⟨p,run,rest⟩
  have done : part.Within (n+1) := within.more (by omega)
  obtain ⟨b,bound,isB⟩ := binding_exact y
  obtain ⟨text,named⟩ := spells host calls.scans (t := d.strtab) (off := UScalar.cast .U64 y.st_name) (by
    have : (UScalar.cast .U64 y.st_name : Std.U64).val = y.st_name.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [this]; exact read.label)
  have len : text.val.length < 2^32 := by
    rw [(name_ok host named).2,spelled]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (List.takeWhile_prefix _).length_le (by simp)) short
  have whole : ({ part with keys := KeyListBuilder.mk part.keys.keys part.keys.symbols part.keys.versioned part.keys.bytes part.keys.later part.keys.pairs } : DynsymPart) = part := by rw [again]
  have return_ : Gives (ok (core.result.Result.Ok (T := Unit) (E := anyhow.Error) (),{ part with keys := KeyListBuilder.mk part.keys.keys part.keys.symbols part.keys.versioned part.keys.bytes part.keys.later part.keys.pairs }))
      fun r => r.1 = .Ok () ∧ r.2.Within (n+1) ∧ Kept d r.2 := by rw [whole]; exact .value ⟨rfl,done,kept⟩
  unfold Dynsyms.symbol
  refine .next (P := fun _ => True) (by
    split
    · exact ⟨_,by simp only [bald_elf_abi.Sym.sym_type,lift,Std.bind_ok]; rfl,trivial⟩
    · exact ⟨_,rfl,trivial⟩) fun reservation _ _ => ?_
  refine .either (fun _ => return_) fun high => ?_
  have strict := fun yes => read.strict yes (Nat.not_lt.mp high)
  refine .either (fun _ => return_) fun _ => ?_
  refine .next (P := fun x => x = b) ⟨_,bound,rfl⟩ fun x _ x_ => ?_
  subst x_
  refine .either (fun local_ => .either (fun yes => absurd (by rw [← isB,local_,bald_elf_types.STB_LOCAL]; rfl) (strict yes).1) fun _ => return_) fun global => ?_
  have global : y.st_info.val / 16 ≠ 0 := fun h => global (UScalar.eq_of_val_eq (by rw [isB,h,bald_elf_types.STB_LOCAL]; rfl))
  refine .next (P := fun vis => vis = y.st_other &&& 3#u8) ⟨_,rfl,rfl⟩ fun vis _ vis_ => ?_
  subst vis_
  refine .next (P := fun hides : Bool => ¬ hides = true → ¬ (y.st_other.val % 4 = 1 ∨ y.st_other.val % 4 = 2)) (by
    split
    · exact ⟨_,rfl,fun no => absurd rfl no⟩
    · exact ⟨_,rfl,fun no => absurd rfl no⟩
    · rename_i one two
      exact ⟨_,rfl,fun _ h => h.elim (fun h => one ((low_two _ 1 1#u8 rfl).mpr h)) fun h => two ((low_two _ 2 2#u8 rfl).mpr h)⟩) fun hides _ open_ => ?_
  refine .either (fun _ => return_) fun seen_ => ?_
  have open_ := open_ seen_
  refine .plain ?_
  refine .next (P := fun o => o = some text) ⟨_,named,rfl⟩ fun o _ o_ => ?_
  subst o_
  refine .next (P := fun r => r = .Ok text) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
  subst r_
  refine .next (P := fun r => r = .Continue text) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
  subst r_
  refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun empty _ _ => ?_
  dsimp only
  refine .either (fun _ => return_) fun _ => ?_
  refine .next (P := fun u => u = decide (y.st_shndx = 0#u16)) ⟨_,rfl,by simp [bald_elf_abi.SHN_UNDEF]⟩ fun u _ u_ => ?_
  -- The version entry of the symbol, if there is a table.
  have look : ∃ o, o = d.library.versym.bind (·.val[i.val]?) ∧
      core.option.Option.and_then Dynsyms.symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16 d.library.versym i = ok o ∧
      core.option.Option.and_then Dynsyms.symbol.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16 d.library.versym i = ok o := by
    cases d.library.versym with
    | none => exact ⟨_,rfl,rfl,rfl⟩
    | some v =>
      refine ⟨_,rfl,?_,?_⟩
      · show Dynsyms.symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once i v = _
        unfold Dynsyms.symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once
        simp only [get_index,Std.bind_ok]
        simp [core.option.Option.copied]
      · show Dynsyms.symbol.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once i v = _
        unfold Dynsyms.symbol.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once
        simp only [get_index,Std.bind_ok]
        simp [core.option.Option.copied]
  obtain ⟨entry_,entry_is,look1,look6⟩ := look
  refine .either (fun undefined => ?_) fun here => ?_
  · have undefined : y.st_shndx = 0#u16 := by rw [u_] at undefined; simpa using undefined
    refine .next (P := fun x => entry_ = x) ⟨_,look1,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next (P := fun k => k = (entry_.map fun x => x &&& ~~~ bald_elf_types.VERSYM_HIDDEN).getD 0#u16) (by
      cases entry_ with
      | none => exact ⟨_,rfl,rfl⟩
      | some x => exact ⟨_,by simp only [core.option.Option.map_or,Dynsyms.symbol.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U16.call_once,lift,Std.bind_ok,Option.map_some,Option.getD_some],rfl⟩)
      fun index _ index_ => ?_
    have finish (needs' : Option (alloc.vec.Vec (Option NeededVersion))) (same_ : needs' = none ∨ needs' = some (needsOf d.library)) (s : Slice Std.U8)
        (v : alloc.vec.Vec (Slice Std.U8 × Option NeededVersion)) (v_ : v.val.length ≤ n+1) (ref : DsoRef) :
        Gives (do
          let v1 ← alloc.vec.Vec.push part.refs ref
          ok (core.result.Result.Ok (T := Unit) (E := anyhow.Error) (),{ part with keys := KeyListBuilder.mk part.keys.keys part.keys.symbols part.keys.versioned part.keys.bytes part.keys.later part.keys.pairs, refs := v1, strong_undefs := v, verneed_names := needs' }))
          fun r => r.1 = .Ok () ∧ r.2.Within (n+1) ∧ Kept d r.2 := by
      have := within.refs
      obtain ⟨w,push,w_⟩ := push_gives part.refs ref (by omega)
      rw [push,Std.bind_ok]
      exact .value ⟨rfl,⟨done.keys,done.symbols,done.versioned,done.bytes,show w.val.length ≤ n+1 by omega,v_,done.later⟩,same_⟩
    have undef (e : Slice Std.U8 × Option NeededVersion) (w : Std.U8) : Gives (if w != bald_elf_types.STB_WEAK then alloc.vec.Vec.push part.strong_undefs e else ok part.strong_undefs)
        fun v => v.val.length ≤ n+1 := by
      have := within.undefs
      split
      · obtain ⟨v,push,v_⟩ := push_gives part.strong_undefs e (by omega)
        exact ⟨v,push,by omega⟩
      · exact .value (by omega)
    refine .either (fun big => ?_) fun _ => ?_
    · obtain ⟨x,x_⟩ : ∃ x, entry_ = some x := by
        cases entry_ with
        | none => rw [index_] at big; simp [bald_elf_types.VER_NDX_GLOBAL] at big
        | some x => exact ⟨x,rfl⟩
      subst x_
      have index_ : index = x &&& ~~~ bald_elf_types.VERSYM_HIDDEN := index_
      have seen := seen_index x
      rw [← index_] at seen
      have big : 1 < index.val := by simpa [bald_elf_types.VER_NDX_GLOBAL] using big
      obtain ⟨nv,nv_,brief⟩ := read.wanted x entry_is.symm global undefined (by omega)
      rw [← seen] at nv_
      refine .next (P := fun o => o = some (needsOf d.library)) (by
        rcases kept with none_ | some_
        · obtain ⟨names,run⟩ := needs
          rw [none_]
          exact ⟨_,by simp only [core.option.Option.is_none,ite_true,run,Std.bind_ok]; rfl,by rw [needsOf_ok run]⟩
        · rw [some_]; exact ⟨_,rfl,rfl⟩) fun o _ o_ => ?_
      subst o_
      refine .next (P := fun o => o = some (alloc.vec.Vec.deref (needsOf d.library))) ⟨_,by simp only [core.option.Option.as_deref,core.ops.deref.DerefVec,Std.bind_ok,bind_tc_ok],rfl⟩ fun o _ o_ => ?_
      subst o_
      refine .next (P := fun o => o = alloc.vec.Vec.deref (needsOf d.library)) ⟨_,rfl,rfl⟩ fun names _ names_ => ?_
      refine .next (P := fun _ => True) (.either (fun _ => .plain ⟨_,rfl,trivial⟩) fun _ => ⟨_,rfl,trivial⟩) fun gap _ _ => ?_
      refine .next (P := fun k => k.val = index.val) ⟨_,rfl,by simp⟩ fun k _ k_ => ?_
      refine .next (P := fun o => o.join = some nv) ⟨_,get_index _ _,by
        rw [names_,k_]
        rw [deref_val]; exact nv_⟩ fun o _ o_ => ?_
      refine .next (P := fun o' => o' = o) ⟨_,rfl,rfl⟩ fun o' _ o'_ => ?_
      subst o'_
      refine .next (P := fun q => q = some nv) ⟨_,rfl,o_⟩ fun q _ q_ => ?_
      subst q_
      refine .next (P := fun q => q = some nv) ⟨_,rfl,rfl⟩ fun q _ q_ => ?_
      subst q_
      refine .next (P := fun r => r = .Ok nv) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
      subst r_
      refine .next (P := fun r => r = .Continue nv) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
      subst r_
      dsimp only
      refine .next ⟨_,bound,trivial⟩ fun w _ (_ : True) => ?_
      refine .next (undef _ _) fun v _ v_ => ?_
      refine .plain (.plain ?_)
      refine .next (P := fun _ => True) (by
        show Gives (Dynsyms.symbol.closure_5.Insts.CoreOpsFunctionFnOnceTupleNeededVersionShared5SliceU8.call_once (d.library.storage,text) nv) _
        exact spelling_accepts joins calls d.library.storage text nv.«name» wide len brief) fun s _ _ => ?_
      refine .next (P := fun _ => True) (by split <;> exact ⟨_,rfl,trivial⟩) fun kind _ _ => ?_
      refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun typed _ _ => ?_
      exact finish _ (.inr rfl) s v v_ _
    · refine .next ⟨_,bound,trivial⟩ fun w _ (_ : True) => ?_
      refine .next (undef _ _) fun v _ v_ => ?_
      refine .plain (.plain ?_)
      refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun s _ _ => ?_
      refine .next (P := fun _ => True) (by split <;> exact ⟨_,rfl,trivial⟩) fun kind _ _ => ?_
      refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun typed _ _ => ?_
      exact finish part.verneed_names kept s v v_ _
  · have here : y.st_shndx ≠ 0#u16 := by rw [u_] at here; simpa using here
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun typed _ _ => ?_
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun common _ _ => ?_
    refine .next (P := fun x => entry_ = x) ⟨_,look6,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next (P := fun k => k = entry_.getD 0#u16) (by cases entry_ <;> exact ⟨_,rfl,rfl⟩) fun raw _ raw_ => ?_
    refine .next (P := fun k => k = raw &&& bald_elf_types.VERSYM_HIDDEN) ⟨_,rfl,rfl⟩ fun hide _ _ => ?_
    refine .next (P := fun k => k = ~~~ bald_elf_types.VERSYM_HIDDEN) ⟨_,rfl,rfl⟩ fun mask _ mask_ => ?_
    refine .next (P := fun k => k = raw &&& mask) ⟨_,rfl,rfl⟩ fun index _ index_ => ?_
    have marked : d.library.lld = true → index = 0#u16 → d.library.versym.isSome = true → False := by
      intro yes zero some_
      obtain ⟨x,is,seen⟩ := (strict yes).2 here open_ some_
      rw [entry_is,is] at raw_
      have := seen_index x
      rw [show x = raw from raw_.symm,← mask_,← index_,zero] at this
      exact seen (by rw [show x = raw from raw_.symm]; exact this.symm)
    refine .either (fun yes => .either (fun zero => .either (fun some_ => (marked yes zero some_).elim) fun _ => ?_) fun _ => ?_) fun _ => ?_
    all_goals
      have finish (held : Bool) (version : Option (Slice Std.U8)) (small : ∀ x, version = some x → x.val.length < 2^32) :
          Gives (do
            let klb ← KeyListBuilder.push (KeyListBuilder.mk part.keys.keys part.keys.symbols part.keys.versioned part.keys.bytes part.keys.later part.keys.pairs) text i
              (hide != 0#u16) version
            let b4 : Bool ← if held then do
                let i7 ← lift (y.st_other &&& 128#u8)
                ok (i7 != 0#u8)
              else ok false
            ok (core.result.Result.Ok (T := Unit) (E := anyhow.Error) (),{ part with keys := klb, any := (part.any || held), variant := (part.variant || b4), ifunc := (part.ifunc || (typed = bald_elf_types.STT_GNU_IFUNC)), common := (part.common || common), tls := (part.tls || (typed = bald_elf_types.STT_TLS)) }))
            fun r => r.1 = .Ok () ∧ r.2.Within (n+1) ∧ Kept d r.2 := by
        rw [again]
        obtain ⟨b,push,b1,b2,b3,b4,b5⟩ := push_accepts within.keys within.symbols within.versioned within.bytes few wide text i (hide != 0#u16) version len small
        refine .next (P := fun x => x = b) ⟨_,push,rfl⟩ fun x _ x_ => ?_
        subst x_
        refine .next (P := fun _ => True) (.either (fun _ => ⟨_,by simp only [lift,Std.bind_ok]; rfl,trivial⟩) fun _ => ⟨_,rfl,trivial⟩) fun marked _ _ => ?_
        exact .value ⟨rfl,⟨b1,b2,b3,b4,done.refs,done.undefs,(congrArg _ b5).trans done.later⟩,kept⟩
      refine .either (fun big => ?_) fun _ => ?_
      · obtain ⟨x,x_⟩ : ∃ x, entry_ = some x := by
          cases entry_ with
          | none => rw [index_,raw_] at big; simp [bald_elf_types.VER_NDX_GLOBAL] at big
          | some x => exact ⟨x,rfl⟩
        subst x_
        have raw_ : raw = x := raw_
        have seen := seen_index x
        rw [← raw_,← mask_,← index_,raw_] at seen
        have big : 1 < index.val := by simpa [bald_elf_types.VER_NDX_GLOBAL] using big
        obtain ⟨v,v_,small⟩ := read.defined x entry_is.symm global here open_ (by omega)
        rw [← seen] at v_
        refine .next (P := fun k => k.val = index.val) ⟨_,rfl,by simp⟩ fun k _ k_ => ?_
        refine .next (P := fun o => o.join = some v) ⟨_,get_index _ _,by
          rw [k_]
          exact v_⟩ fun o _ o_ => ?_
        refine .next (P := fun o' => o' = o) ⟨_,rfl,rfl⟩ fun o' _ o'_ => ?_
        subst o'_
        refine .next (P := fun q => q = some v) ⟨_,rfl,o_⟩ fun q _ q_ => ?_
        subst q_
        refine .next (P := fun r => r = .Ok v) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
        subst r_
        refine .next (P := fun r => r = .Continue v) ⟨_,rfl,rfl⟩ fun r _ r_ => ?_
        subst r_
        dsimp only
        refine .next (P := fun _ => True) (by split <;> exact ⟨_,rfl,trivial⟩) fun held _ _ => ?_
        exact finish held (some v) fun x is => by cases is; exact small
      · refine .next (P := fun _ => True) (by split <;> exact ⟨_,rfl,trivial⟩) fun held _ _ => ?_
        exact finish held none fun x is => nomatch is

#print axioms push_accepts
#print axioms symbol_accepts
end bald_dynamic
