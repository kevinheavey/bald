import MachoThunkPlaces
import MachoLinkThunkCode

/-! Where Bald sends a branch, and the thunk that it writes. -/
open Aeneas Aeneas.Std Result bald_macho_thunks PartialLoop
open bald_macho_ids (AtomId OutputSectionId)
open MachoLink.Bald (ThunkCode)
open MachoLink.Tables (le)
open MachoBytes (raw splice)
namespace MachoThunkRoutes
open MachoThunkPlaces
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

abbrev Out := bald_macho_core.OutSec
abbrev View := bald_parallel_write.image.ImageMut

/-- The words of a thunk are code that jumps to the target. -/
theorem words_code {v t : Nat} {ws : List Nat} (h : MachoThunk.words v t = .ok ws) : ThunkCode v t (ws.flatMap (le 4)) := by
  unfold MachoThunk.words at h
  obtain ⟨_,h⟩ := MachoLink.Reloc.require_then h
  split at h
  · rename_i w near
    cases h
    simpa using ThunkCode.near near (le 4 0xd4200000 ++ le 4 0xd4200000) (by simp)
  · cases page : MachoLink.Reloc.Form.page.write 0x90000010 v t with
    | error e => rw [page] at h; cases h
    | ok w =>
      cases low : MachoLink.Reloc.Form.low.write 0x91000210 ((v : Int)+4) t with
      | error e => rw [page,low] at h; cases h
      | ok x =>
        rw [page,low] at h
        cases h
        simpa using ThunkCode.far page (by exact_mod_cast low)

/-- Bald only writes code that jumps to the target. -/
theorem code_is {v t : Std.U64} : Gives (bald_macho_thunks.code v t) fun r => ∀ bytes, r = .Ok bytes → ThunkCode v.val t.val (raw bytes.val) := by
  intro r run bytes is
  subst is
  obtain ⟨r,made,held⟩ := MachoThunk.thunk v t
  simp only [bald_macho_thunks.code,made,bind_ok] at run
  cases r with
  | Err e => cases e <;> · obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; obtain ⟨_,_,run⟩ := bound run; simp at run
  | Ok b =>
    have : b = bytes := by simpa using run
    subst this
    cases words : MachoThunk.words v.val t.val with
    | error e => rw [words] at held; obtain ⟨_,no⟩ := held; cases no
    | ok ws =>
      rw [words] at held
      obtain ⟨_,same,is⟩ := held
      cases same
      exact is ▸ words_code words

/-- **A thunk is written** at its place, and nothing else changes. -/
theorem write_is {image : View} {field : Std.Usize} {v t : Std.U64} (room : field.val + 12 ≤ Std.Usize.max) : Gives (write image field v t) fun r =>
    r.1 = .Ok () → field.val + 12 ≤ image.bytes.ptr.val.length ∧
      ∃ bytes, ThunkCode v.val t.val bytes ∧ bytes.length = 12 ∧ raw r.2.bytes.ptr.val = splice (raw image.bytes.ptr.val) field.val bytes := by
  have twelve : (UScalar.cast .Usize THUNK_SIZE : Std.Usize).val = 12 := by
    rw [UScalar.cast_val_eq]; unfold THUNK_SIZE; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨z,sum,sum',vz⟩ := Straight.plusSize field (UScalar.cast .Usize THUNK_SIZE) (by rw [twelve]; exact room)
  rw [twelve] at vz
  unfold write
  simp only [lift,bind_ok,sum,sum',bald_parallel_write.image.ImageMut.get_mut]
  by_cases fits : field.val ≤ z.val ∧ z.val ≤ image.bytes.ptr.val.length
  · intro r run good
    have inside : field.val + 12 ≤ image.bytes.ptr.val.length := by omega
    refine ⟨inside,?_⟩
    rw [ite_eq_left (show field ≤ z ∧ z ≤ image.bytes.ptr.len from ⟨fits.1,by simpa [Slice.len] using fits.2⟩)] at run
    obtain ⟨⟨o,back⟩,cut,run⟩ := bound run
    obtain ⟨⟨w,back'⟩,cut',cut⟩ := bound cut
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same cut)
    simp only [uncurry] at run
    obtain ⟨c,made,run⟩ := bound run
    cases c with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨_,failed,run⟩ := bound run
      obtain ⟨_,rfl⟩ := fails _ failed
      rw [← ParseRun.same run] at good; cases good
    | Ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      have is := code_is _ made b rfl
      have len : (Array.to_slice b).val.length = 12 := by simp [Array.to_slice]
      obtain ⟨n,w',back1,r1,add,wadd,cut1,copy,put,bytes,_⟩ := MachoBytes.store image.bytes.ptr (Array.to_slice b) field 12#usize len.symm (by omega)
      have : n = z := UScalar.eq_of_val_eq (by have := ParseRun.plus add; rw [this,vz]; rfl)
      subst this
      rw [show core.slice.index.SliceIndexRangeUsizeSlice.index_mut _ _ = _ from cut1] at cut'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same cut')
      rw [copy,bind_ok] at run
      have := ParseRun.same run
      subst this
      exact ⟨raw b.val,is,by simp,by simpa [put] using bytes⟩
  · intro r run good
    rw [ite_eq_right (fun h => fits ⟨h.1,by simpa [Slice.len] using h.2⟩)] at run
    simp only [bind_ok,uncurry] at run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    rw [← ParseRun.same run] at good; cases good

/-- What a branch gets: its target where it reaches, or else its thunk. The one that writes the thunk has done so. -/
def Sent (image : Islands) (outs : List Out) (th : BranchThunks) (key : Key) (place target w : Std.U64) : Prop :=
  match look th.sites key with
  | none => w = target
  | some slot => ∃ sec, outs[slot.out_sec.val]? = some sec ∧
      (∃ b, direct place target = ok b ∧ w.val = if b then target.val else sec.addr.val + slot.offset.val) ∧
      (slot.writes = true → ∃ (v : Std.U64) (field : Std.Usize) (r : _ × View), v.val = sec.addr.val + slot.offset.val ∧
        field.val = sec.offset.val + slot.offset.val ∧ write ⟨image⟩ field v target = ok r ∧ r.1 = .Ok ())

theorem pair_eq (a b : Key) : (Pair.Insts.CoreCmpEq bald_macho_ids.AtomId.Insts.CoreCmpEq core.cmp.EqU32).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a,r⟩ := a
  obtain ⟨b,q⟩ := b
  have atoms : bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId.eq a b = ok (decide (a = b)) := atom_eq a b
  simp only [Pair.Insts.CoreCmpPartialEqPair,core.tuple.PartialEqPair.eq,atoms,bind_ok]
  by_cases x : a = b <;> by_cases y : r = q <;> simp [x,y,core.cmp.impls.PartialEqU32.eq]

theorem route_is {image : Islands} {outs : Slice Out} {th : BranchThunks} {a : AtomId} {index : Std.Usize} {i : Std.U32} {place target : Std.U64}
    (is : i = UScalar.cast .U32 index)
    (small : ∀ slot sec, look th.sites (a,i) = some slot → outs.val[slot.out_sec.val]? = some sec → sec.addr.val + slot.offset.val < 2^63 ∧ slot.offset.val < 2^62) :
    Gives (route image outs th (a,index) place target) fun r => ∀ w, r = .Ok w → Sent image outs.val th (a,i) place target w := by
  subst is
  intro r run w good
  subst good
  unfold route at run
  simp only [uncurry,lift,bind_ok,get_is pair_eq] at run
  unfold Sent
  cases had : look th.sites (a,UScalar.cast .U32 index) with
  | none => rw [had] at run; exact (by simpa using run : target = w).symm
  | some slot =>
    rw [had] at run
    dsimp only at run ⊢
    obtain ⟨j,sect,run⟩ := bound run
    obtain ⟨sec,got,run⟩ := bound run
    have vj : j.val = slot.out_sec.val := by rw [← ParseRun.same sect]; exact ParseRun.widened _
    have at_ : outs.val[slot.out_sec.val]? = some sec := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,vj] at got
      split at got
      · simp at got
      · rename_i y at_
        rw [at_,ParseRun.same got]
    obtain ⟨fits,low⟩ := small slot sec had at_
    obtain ⟨v,sum,sum',vv⟩ := Straight.plus64 sec.addr slot.offset (by rw [most]; omega)
    simp only [sum,sum',bind_ok] at run
    obtain ⟨b,near,_⟩ := MachoThunk.direct_iff place target 0x14000000 (by decide)
    have ends (run : (if b then ok (core.result.Result.Ok target) else ok (core.result.Result.Ok v)) =
        (ok (.Ok w) : Result (core.result.Result Std.U64 anyhow.Error))) : w.val = if b then target.val else sec.addr.val + slot.offset.val := by
      cases b with
      | true => rw [show target = w by simpa using run]; rfl
      | false => rw [← vv,show v = w by simpa using run]; rfl
    refine ⟨sec,at_,?_⟩
    cases writes : slot.writes with
    | false =>
      simp only [writes,near,bind_ok,Bool.false_eq_true,ite_false] at run
      exact ⟨⟨b,near,ends run⟩,nofun⟩
    | true =>
      simp only [writes,ite_true] at run
      obtain ⟨p,sum2,sum2',vp⟩ := Straight.plus64 (core.convert.num.FromU64U32.from sec.offset) slot.offset (by
        rw [most]
        have : (core.convert.num.FromU64U32.from sec.offset).val = sec.offset.val := U32.cast_U64_val_eq _
        have := sec.offset.hBounds
        have : Std.U32.max = 2^32 - 1 := by simp [Std.U32.max,U32.numBits]
        scalar_tac)
      simp only [sum2,sum2',bind_ok] at run
      obtain ⟨c,tried,run⟩ := bound run
      have tried := WP.spec_ok _ |>.mp (tried ▸ core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec p)
      cases c with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        obtain ⟨_,_,run⟩ := bound run
        cases ParseRun.same run
      | Ok field =>
        have vf : field.val = p.val := by
          by_cases h : p.val ≤ Usize.max
          · obtain ⟨x,is,vx⟩ := tried.1 h; cases is; exact vx
          · cases tried.2 (by omega)
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bald_parallel_write.image.ImageMut.from_shared] at run
        obtain ⟨⟨r,image1⟩,wrote,run⟩ := bound run
        simp only [uncurry] at run
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
          obtain ⟨_,no⟩ := fails _ run
          cases no
        | Ok u =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,near] at run
          exact ⟨⟨b,near,ends run⟩,fun _ => ⟨v,field,_,vv,by rw [vf,vp]; exact congrArg (· + _) (U32.cast_U64_val_eq _),wrote,rfl⟩⟩

/-! ### What a thunk jumps to -/

/-- The addend that the record before number `index` carries. -/
def Carried (relocs : List bald_macho_types.RelocationInfo) (index : Nat) (n : Std.I64) : Prop :=
  match index with
  | 0 => n = 0#i64
  | i+1 => ∃ r t, relocs[i]? = some r ∧ bald_macho_types.RelocationInfo.r_type r = ok t ∧
      if t = bald_macho_types.ARM64_RELOC_ADDEND then bald_macho_types.RelocationInfo.arm64_addend r = ok n else n = 0#i64

/-- What a branch jumps to: a name, a symbol of its object with an addend, or only what this branch says. -/
def Aims (object : bald_macho_input.MachoObject) (names : bald_macho_names.ObjectNames) (a : AtomId) (index : Std.U32)
    (r : bald_macho_types.RelocationInfo) (n : Std.I64) : Target → Prop
  | .Name «name» => bald_macho_types.RelocationInfo.is_extern r = ok true ∧ n = 0#i64 ∧ ∃ (k : Std.U32) (y : bald_macho_types.Nlist64),
      bald_macho_types.RelocationInfo.symbolnum r = ok k ∧ object.symbols.val[k.val]? = some y ∧ bald_macho_types.Nlist64.is_ext y = ok true ∧
        bald_macho_names.ObjectNames.get names ⟨a.object,k⟩ = ok «name»
  | .Local o k n' => bald_macho_types.RelocationInfo.is_extern r = ok true ∧ o = a.object ∧ n' = n ∧ bald_macho_types.RelocationInfo.symbolnum r = ok k
  | .Unique b i => b = a ∧ i = index

theorem site_is {sec : bald_macho_input.MachoSection} {object : bald_macho_input.MachoObject} {names : bald_macho_names.ObjectNames} {a : AtomId}
    {index : Std.Usize} {r : bald_macho_types.RelocationInfo} :
    Gives (sites.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1RelocationInfoSite.call_mut (sec,object,names,a) (index,r)) fun x =>
      x.2 = (sec,object,names,a) ∧ x.1.relocation = UScalar.cast .U32 index ∧
        ∃ n, Carried sec.relocs.val index.val n ∧ Aims object names a (UScalar.cast .U32 index) r n x.1.target := by
  unfold sites.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1RelocationInfoSite.call_mut
  simp only [uncurry,lift,bind_ok]
  refine Gives.step fun before had => Gives.step fun kept filter => Gives.step fun n add => ?_
  have carried : Carried sec.relocs.val index.val n := by
    have spec := Usize.checked_sub_bv_spec index 1#usize
    cases prev : Usize.checked_sub index 1#usize with
    | none =>
      rw [prev] at had spec
      obtain rfl := ParseRun.same had
      obtain rfl := ParseRun.same filter
      obtain rfl := ParseRun.same add
      have : index.val = 0 := by scalar_tac
      rw [this]; rfl
    | some i =>
      rw [prev] at had spec
      have vi : index.val = i.val + 1 := by have := spec.1; have := spec.2.1; scalar_tac
      simp only [core.option.Option.map] at had
      obtain ⟨q,at_,had⟩ := bound had
      obtain rfl := ParseRun.same had
      have at_ : sec.relocs.val[i.val]? = some q := got q at_
      simp only [core.option.Option.filter] at filter
      obtain ⟨t,kind,filter⟩ := bound filter
      obtain ⟨c,type_,kind⟩ := bound kind
      obtain rfl := ParseRun.same kind
      rw [vi]
      refine ⟨q,c,at_,type_,?_⟩
      by_cases is : c = bald_macho_types.ARM64_RELOC_ADDEND
      · simp only [is,decide_true,ite_true] at filter ⊢
        obtain rfl := ParseRun.same filter
        exact add
      · simp only [is,decide_false,Bool.false_eq_true,ite_false] at filter ⊢
        obtain rfl := ParseRun.same filter
        exact (ParseRun.same add).symm
  refine Gives.step fun k num => Gives.step fun k' raw_ => Gives.step fun j cast => ?_
  obtain rfl := ParseRun.same raw_
  have vj : j.val = k.val := by rw [← ParseRun.same cast]; exact ParseRun.widened _
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,vj,bind_ok]
  refine Gives.step fun target aims => Gives.ret ⟨rfl,rfl,n,carried,?_⟩
  dsimp only
  cases sym : (alloc.vec.Vec.deref object.symbols).val[k.val]? with
  | none =>
    rw [sym] at aims
    obtain rfl := ParseRun.same aims
    exact ⟨rfl,rfl⟩
  | some y =>
    rw [sym] at aims
    obtain ⟨b,extern,aims⟩ := bound aims
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at aims
      obtain rfl := ParseRun.same aims
      exact ⟨rfl,rfl⟩
    | true =>
      simp only [ite_true,bald_macho_ids.AtomId.impl.object,bind_ok] at aims
      obtain ⟨e,shared,aims⟩ := bound aims
      have own (h : (ok (Target.Local a.object k n) : Result Target) = ok target) : Aims object names a (UScalar.cast .U32 index) r n target := by
        obtain rfl := ParseRun.same h
        exact ⟨extern,rfl,rfl,num⟩
      cases e with
      | false => simp only [Bool.false_eq_true,ite_false] at aims; exact own aims
      | true =>
        simp only [ite_true] at aims
        split at aims
        · rename_i zero
          obtain ⟨q,new,aims⟩ := bound aims
          obtain rfl := ParseRun.same new
          obtain ⟨id,named,aims⟩ := bound aims
          obtain rfl := ParseRun.same aims
          exact ⟨extern,zero,k,y,num,by simpa [alloc.vec.Vec.deref] using sym,shared,named⟩
        · exact own aims

/-! ### Where the islands lie -/

variable {objects : Slice bald_macho_input.MachoObject} {parts : List Part} {D : Done} {m : std.collections.hash.map.HashMap Key Slot}

/-- How far what was at `p` moves: past each island after an atom that ended by then. -/
def moved (islands : List (Std.U64 × Std.U64)) (p : Nat) : Nat := prior islands (islands.countP fun e => decide (e.1.val ≤ p))

theorem ends_sorted {l : List (Std.U64 × Std.U64)} (sorted : l.Pairwise fun e f => e.1.val ≤ f.1.val) (p : Nat) :
    ∀ i (h : i < l.length), l[i].1.val ≤ p ↔ i < l.countP fun e => decide (e.1.val ≤ p) := by
  induction l with
  | nil => intro i h; simp at h
  | cons e l ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    intro i h
    by_cases le : e.1.val ≤ p
    · cases i with
      | zero => simp [le]
      | succ i => simp only [List.getElem_cons_succ,ih sorted i (by simpa using h)]; simp [le]
    · have none_ : l.countP (fun e => decide (e.1.val ≤ p)) = 0 := by
        rw [List.countP_eq_zero]
        intro f mem
        have := first f mem
        simp; omega
      cases i with
      | zero => simp [le,none_]
      | succ i =>
        have := first _ (List.getElem_mem (show i < l.length by simpa using h))
        simp only [List.getElem_cons_succ]
        simp [le,none_]; omega

theorem shift_is {islands : Slice (Std.U64 × Std.U64)} (sorted : islands.val.Pairwise fun e f => e.1.val ≤ f.1.val) (p : Std.U64) :
    Gives (island_shift islands p) fun z => z.val = moved islands.val p.val := by
  intro z run
  unfold island_shift at run
  obtain ⟨n,cut,run⟩ := bound run
  have vn : n.val = islands.val.countP fun e => decide (e.1.val ≤ p.val) := by
    have := core.slice.Slice.partition_point.spec island_shift.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool islands p _
      List.countP_le_length (fun i h => by
        simp only [island_shift.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool,
          island_shift.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut,uncurry]
        exact congrArg (fun b => ok (b,p)) (decide_eq_decide.mpr (ends_sorted sorted p.val i h)))
    rw [cut,WP.spec_ok] at this
    exact this
  simp only [lift,bind_ok] at run
  have spec := Usize.checked_sub_bv_spec n 1#usize
  unfold moved
  rw [← vn]
  cases prev : Usize.checked_sub n 1#usize with
  | none =>
    rw [prev] at run spec
    obtain rfl := ParseRun.same run
    have : n.val = 0 := by scalar_tac
    simp [prior,this]
  | some i =>
    rw [prev] at run spec
    have vi : n.val = i.val + 1 := by have := spec.1; have := spec.2.1; scalar_tac
    obtain ⟨⟨e,sh⟩,at_,run⟩ := bound run
    obtain rfl := ParseRun.same run
    have at_ : islands.val[i.val]? = some (e,sh) := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at at_
      split at at_
      · simp at at_
      · rename_i y got; rw [got,ParseRun.same at_]
    simp only [prior,vi,List.take_add_one,at_,Option.toList_some,List.getLast?_append]
    simp

theorem prior_at {islands : List (Std.U64 × Std.U64)} {j : Nat} {e sh : Std.U64} (at_ : islands[j]? = some (e,sh)) : prior islands (j+1) = sh.val := by
  simp [prior,List.take_add_one,at_]

variable {islands : List (Std.U64 × Std.U64)} {shift : Nat}

theorem climbs (laid : Laid objects parts islands shift D m) : ∀ {i j : Nat}, i ≤ j → j ≤ islands.length → prior islands i ≤ prior islands j := by
  intro i j le top
  induction le with
  | refl => exact Nat.le_refl _
  | @step j le ih =>
    have lt : j < islands.length := top
    have at_ : islands[j]? = some islands[j] := List.getElem?_eq_getElem lt
    rw [prior_at (e := islands[j].1) (sh := islands[j].2) at_]
    exact (ih (by omega)).trans (laid.grows j _ _ at_)

/-- **No thunk lies on an atom.** What Bald placed at `p` with `n` bytes, and which no atom with an island ended inside of, is beside every thunk once
Bald has moved it. -/
theorem thunk_beside (laid : Laid objects parts islands shift D m) {p n : Nat} (whole : ∀ q ∈ parts, p + n ≤ endOf objects q ∨ endOf objects q ≤ p)
    {x} (mem : x ∈ D) {slot : Slot} (at_ : look m x.1 = some slot) (writes : slot.writes = true) :
    slot.offset.val + 12 ≤ p + moved islands p ∨ p + moved islands p + n ≤ slot.offset.val := by
  obtain ⟨j,e,sh,island,low,high⟩ := laid.inside x mem slot at_ writes
  have lt := (List.getElem?_eq_some_iff.mp island).1
  have here : islands[j].1 = e := by rw [(List.getElem?_eq_some_iff.mp island).2]
  have count := ends_sorted laid.sorted p j lt
  rw [here] at count
  have top := List.countP_le_length (p := fun e : Std.U64 × Std.U64 => decide (e.1.val ≤ p)) (l := islands)
  obtain ⟨q,mq,is⟩ := laid.ends _ (List.mem_of_getElem? island)
  dsimp only at is
  by_cases before : e.val ≤ p
  · left
    have := climbs laid (count.mp before) top
    rw [prior_at island] at this
    unfold moved; omega
  · right
    have := climbs laid (Nat.not_lt.mp (mt count.mpr before)) (Nat.le_of_lt lt)
    have := whole q mq
    unfold moved; omega

/-! ### The thunks in the file -/

theorem holds_of {b : ByteArray} : ∀ {l : List UInt8} {p : Nat}, p ≤ b.size → (∀ i (h : i < l.length), b.data.toList[p+i]? = some l[i]) →
    MachoLink.Tables.Holds b p l
  | [], _, start, _ => start
  | c :: l, p, _, same => by
    have first := same 0 (by simp)
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp first
    have lt : p < b.size := by simpa using lt
    refine ⟨lt,?_,holds_of lt fun i h => ?_⟩
    · rw [MachoLink.Tables.byte_getElem lt]; exact congrArg UInt8.toNat (by simpa using is)
    · have := same (i+1) (by simpa using h)
      rw [show p+1+i = p+(i+1) by omega]; simpa using this

/-- The file keeps what each branch that writes a thunk has written there. -/
def Kept (image : Islands) (outs : List Out) (th : BranchThunks) (D : Done) (target : Key → Std.U64) (file : ByteArray) : Prop :=
  ∀ x ∈ D, ∀ slot sec, look th.sites x.1 = some slot → slot.writes = true → outs[slot.out_sec.val]? = some sec →
    ∀ (v : Std.U64) (field : Std.Usize) (r : _ × View), v.val = sec.addr.val + slot.offset.val → field.val = sec.offset.val + slot.offset.val →
      write ⟨image⟩ field v (target x.1) = ok r → r.1 = .Ok () →
        ∀ i, field.val ≤ i → i < field.val + 12 → file.data.toList[i]? = (raw r.2.bytes.ptr.val)[i]?

/-- **Each branch arrives.** Bald sends it to its target, or to a thunk where the file has code that jumps to its target, whichever branch wrote it. -/
theorem thunks_arrive {image : Islands} {outs : List Out} {th : BranchThunks} {out : OutputSectionId} {place target w : Key → Std.U64} {file : ByteArray} {x}
    (served : Served out D th.sites) (sent : ∀ x ∈ D, Sent image outs th x.1 (place x.1) (target x.1) (w x.1))
    (agree : ∀ x ∈ D, ∀ y ∈ D, x.2 = y.2 → target x.1 = target y.1) (kept : Kept image outs th D target file)
    (low : ∀ slot sec, look th.sites x.1 = some slot → outs[out.val]? = some sec → sec.offset.val + slot.offset.val + 12 ≤ Std.Usize.max) (mem : x ∈ D) :
    w x.1 = target x.1 ∨ ∃ sec slot code, look th.sites x.1 = some slot ∧ outs[out.val]? = some sec ∧ (w x.1).val = sec.addr.val + slot.offset.val ∧
      ThunkCode (w x.1).val (target x.1).val code ∧ MachoLink.Tables.Holds file (sec.offset.val + slot.offset.val) code := by
  obtain ⟨slot,had,sect,y,my,same,writer⟩ := served x mem
  have mine := sent x mem
  have theirs := sent y my
  unfold Sent at mine theirs
  rw [had] at mine
  rw [writer] at theirs
  dsimp only at mine theirs
  obtain ⟨sec,at_,⟨b,_,is⟩,_⟩ := mine
  obtain ⟨sec,at',_,wrote⟩ := theirs
  rw [sect,at'] at at_
  cases at_
  cases b with
  | true => exact .inl (UScalar.eq_of_val_eq is)
  | false =>
    right
    simp only [Bool.false_eq_true,ite_false] at is
    obtain ⟨v,field,r,vv,vf,run,good⟩ := wrote rfl
    have same_ := kept y my _ _ writer rfl at' v field r vv vf run good
    have room : field.val + 12 ≤ Std.Usize.max := by rw [vf]; exact low slot sec had at'
    obtain ⟨inside,code,jumps,len,bytes⟩ := write_is room r run good
    refine ⟨sec,slot,code,had,at',is,?_,?_⟩
    · rw [is,← vv,agree x mem y my same.symm]; exact jumps
    · rw [← vf]
      have here (i : Nat) (h : i < code.length) : file.data.toList[field.val+i]? = some code[i] := by
        rw [same_ _ (by omega) (by omega),bytes]
        have own := congrArg (·[i]?) (MachoBytes.splice_self (l := raw image.ptr.val) (k := field.val) (w := code) (by simp; dsimp only at inside; omega))
        simpa only [List.getElem?_take_of_lt h,List.getElem?_drop,List.getElem?_eq_getElem h] using own
      refine holds_of ?_ here
      have := (List.getElem?_eq_some_iff.mp (here 0 (by omega))).1
      have : field.val < file.size := by simpa using this
      omega

#print axioms thunks_arrive
#print axioms write_is
#print axioms route_is
#print axioms site_is
#print axioms shift_is
#print axioms thunk_beside

end MachoThunkRoutes
