import DsoNameText
import DsoVersym

/-! `.gnu.version_r`: the versions that a library asks others for. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open HashedNames (get_index)
open Relr.Elf (number)
open Relr.Elf.Objects (Section)
open SystemLink (nameText versionAsksFrom versionNeedsFrom versionNeeds)
variable {σ : Type} [Foreign σ] [Calls σ]

structure VerneedOf (l : List Std.U8) (v : bald_elf_abi.Verneed) : Prop where
  count : v.vn_cnt.val = unsigned (field l 2 2)
  aux : v.vn_aux.val = unsigned (field l 8 4)
  next : v.vn_next.val = unsigned (field l 12 4)

structure VernauxOf (l : List Std.U8) (v : bald_elf_abi.Vernaux) : Prop where
  other : v.vna_other.val = unsigned (field l 6 2)
  label : v.vna_name.val = unsigned (field l 8 4)
  next : v.vna_next.val = unsigned (field l 12 4)

/-- A cast of `n` bytes of the file succeeds at each multiple of 4: the file itself is aligned in memory. -/
def Placed (σ : Type) [Foreign σ] [Calls σ] {T : Type} (pod : bytemuck.pod.Pod T) (n : Nat) (d : List Std.U8) : Prop :=
  ∀ (s : Slice Std.U8) (p : Nat), p % 4 = 0 → p + n ≤ d.length → s.val = field d p n →
    ∃ t, bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok (.Ok t)

/-- The records have the layout of the C structures that they mirror. -/
structure NeededLayouts (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) : Prop where
  verneed : Casts σ bald_elf_abi.Verneed.Insts.BytemuckPodPod 16 VerneedOf
  vernaux : Casts σ bald_elf_abi.Vernaux.Insts.BytemuckPodPod 16 VernauxOf
  need_at : Placed σ bald_elf_abi.Verneed.Insts.BytemuckPodPod 16 d
  aux_at : Placed σ bald_elf_abi.Vernaux.Insts.BytemuckPodPod 16 d

theorem cast_fits {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (host : Host σ) (c : Casts σ pod n R) {d : Slice Std.U8}
    (placed : Placed σ pod n d.val) {off : Std.U64} {what r} (aligned : off.val % 4 = 0) (fits : off.val + n ≤ d.val.length)
    (h : cast_slice pod d off 1#usize what = ok r) : ∃ t, r = .Ok t := by
  unfold cast_slice at h
  peel h with start cast
  have start_ : start.val = off.val := by rw [← same cast]; exact host.kept off
  peel h with m size
  have size := c.size m size
  have top : d.val.length ≤ Std.Usize.max := d.property
  have one : (1#usize : Std.Usize).val = 1 := rfl
  peel h with o times
  have product := Usize.checked_mul_bv_spec 1#usize m
  rw [same times] at product
  cases o with
  | none => simp only at product; rw [one] at product; omega
  | some len =>
    have len_ : len.val = n := by rw [product.2.1,one,size]; omega
    peel h with r1 kept
    obtain rfl : r1 = .Ok len := (same kept).symm
    peel h with cf go
    cases same go
    peel h with o1 plus_
    have sum := Usize.checked_add_bv_spec start len
    rw [same plus_] at sum
    cases o1 with
    | none => simp only at sum; omega
    | some stop =>
      have stop_ : stop.val = off.val + n := by rw [sum.2.1]; omega
      peel h with r2 kept2
      obtain rfl : r2 = .Ok stop := (same kept2).symm
      peel h with cf go
      cases same go
      rcases tested h with ⟨far,_⟩ | ⟨_,h⟩
      · exact absurd far (by scalar_tac)
      peel h with s cut
      obtain ⟨_,_,eq⟩ := cut_ok cut
      peel h with r3 tried
      obtain ⟨t,good⟩ := placed s off.val aligned fits (by rw [eq,stop_,start_]; congr 1; omega)
      obtain rfl := same (tried.symm.trans good)
      exact ⟨t,by cases same h; rfl⟩

/-- The versions by index are the ones that the reference has collected. -/
def Agree (names : alloc.vec.Vec (Option NeededVersion)) (out : List (Nat × String)) : Prop :=
  ∀ i, (held names.val i).map (fun v => letters v.«name».val) = out.lookup i

/-- Reading a string fails only behind the end of its table. -/
theorem name_none {t : Slice Std.U8} {off : Std.U64} (h : bald_elf_string_table.c_str (σ := σ) t off = ok none) :
    t.val.length ≤ off.val := by
  unfold bald_elf_string_table.c_str at h
  peel h with r fits
  by_contra near
  have small : off.val ≤ Std.Usize.max := by have := t.property; omega
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec off
  rw [fits] at spec
  simp only [WP.spec_ok] at spec
  obtain ⟨y,rfl,isY⟩ := spec.1 small
  peel h with o kept
  cases same kept
  peel h with cf go
  cases same go
  peel h with o1 cut
  cases o1 with
  | none =>
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at cut
    split at cut
    · cases same cut
    · rename_i far; exact far (show y.val ≤ t.val.length by omega)
  | some rest =>
    peel h with cf go
    cases same go
    peel h with b empty
    unfold core.slice.Slice.is_empty at empty
    have empty := same empty
    rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
    · have : rest.val = [] := by rw [← empty] at yes; simpa using yes
      rw [(tail_ok cut).2] at this
      have := List.drop_eq_nil_iff.mp this
      omega
    · peel h with s1 named
      cases same h

theorem put_need_ok (host : Host σ) {names names' : alloc.vec.Vec (Option NeededVersion)} {strtab : Slice Std.U8} {v a out n}
    (run : put_need (σ := σ) names strtab v a = ok names') (inside : a.vna_name.val < strtab.val.length)
    (is : n = letters (spelled strtab.val a.vna_name.val)) (agree : Agree names out) :
    Agree names' ((a.vna_other.val % 0x8000,n) :: out) := by
  unfold put_need at run
  peel run with i wide
  peel run with o text
  have wide_ : i.val = a.vna_name.val := by
    cases same wide; simp
  cases o with
  | none => have := name_none text; omega
  | some name_ =>
    peel run with i1 wide1
    peel run with o1 text1
    peel run with file given_
    peel run with i2 mask
    peel run with i3 strip
    cases same mask
    have index : i3.val = a.vna_other.val % 0x8000 := by
      rw [← same strip,bald_elf_types.VERSYM_HIDDEN]
      show (a.vna_other.bv &&& ~~~ 32768#16).toNat = a.vna_other.bv.toNat % 2^15
      rw [show ~~~ 32768#16 = 32767#16 from rfl,BitVec.toNat_and,show (32767#16).toNat = 2^15-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    intro j
    rw [put_exact _ run j,index,List.lookup_cons]
    by_cases h : j = a.vna_other.val % 0x8000
    · rw [ite_eq_left h,h]
      simp only [beq_self_eq_true,Option.map_some]
      rw [is,← wide_,(name_ok host text).2]
    · rw [ite_eq_right h,agree j,beq_false_of_ne h]

/-- Each record of a chain starts at a multiple of 4. -/
def aligned_asks (b : ByteArray) : Nat → Nat → Prop
  | 0, _ => True
  | count+1, q => q % 4 = 0 ∧ (number b (q+12) 4 ≠ 0 → aligned_asks b count (q + number b (q+12) 4))

theorem field_cell {l : List Std.U8} {p k n : Nat} (fits : p+16 ≤ l.length) (room : k+n ≤ 16) :
    unsigned (field (field l p 16) k n) = number (bytes l) (p+k) n := cell fits room

/-- A range before one of its numbers, and at its end. -/
theorem more16 (a b : Std.U16) (h : a.val < b.val) :
    ∃ n : Std.U16, n.val = a.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepU16 ⟨a,b⟩ = ok (some a,⟨n,b⟩) := by
  have small : a.val < Std.U16.max := Nat.lt_of_lt_of_le h (by scalar_tac)
  let n := UScalar.ofNatCore (ty := .U16) (a.val + 1) (Nat.lt_of_le_of_lt h b.bv.isLt)
  have val : n.val = a.val + 1 := rfl
  refine ⟨n,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU16.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

theorem last16 (a b : Std.U16) (h : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU16 ⟨a,b⟩ = ok (none,⟨a,b⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU16.lt,h]

/-- A range before one of its numbers, and at its end. -/
theorem more32 (a b : Std.U32) (h : a.val < b.val) :
    ∃ n : Std.U32, n.val = a.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨a,b⟩ = ok (some a,⟨n,b⟩) := by
  have small : a.val < Std.U32.max := Nat.lt_of_lt_of_le h (by scalar_tac)
  let n := UScalar.ofNatCore (ty := .U32) (a.val + 1) (Nat.lt_of_le_of_lt h b.bv.isLt)
  have val : n.val = a.val + 1 := rfl
  refine ⟨n,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

theorem last32 (a b : Std.U32) (h : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨a,b⟩ = ok (none,⟨a,b⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,h]

/-- The next record, unless it is too far for any file. -/
theorem onward (a : Std.U64) (n : Std.U32) (h : a.val + n.val ≤ Std.U64.max) :
    (core.num.U64.saturating_add a (core.convert.num.FromU64U32.from n)).val = a.val + n.val := by
  have wide : (core.convert.num.FromU64U32.from n).val = n.val := by simp
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (a.val + (core.convert.num.FromU64U32.from n).val))).toNat = _
  rw [wide,BitVec.toNat_ofNat]
  scalar_tac

theorem in_file (d : Slice Std.U8) : d.val.length ≤ Std.U64.max := by
  refine Nat.le_trans d.property ?_
  rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.U64.max,Std.Usize.numBits,Std.U64.numBits,h]

theorem asks_ok {d : Slice Std.U8} (host : Host σ) (layouts : NeededLayouts σ d.val) {strtab : Slice Std.U8} {strings : Section}
    (is : strtab.val = field d.val strings.start strings.size) {stop : Nat} (ends : stop ≤ d.val.length) {i i1 i2 i3 i4} :
    ∀ (count q : Nat) (a z : Std.U16) (names names' : alloc.vec.Vec (Option NeededVersion)) (aux : Std.U64) (out out' : List (Nat × String)),
      count = z.val - a.val → (count ≠ 0 → aux.val = q) → Agree names out → aligned_asks (bytes d.val) count q →
      versionAsksFrom number (bytes d.val) strings stop count q out = .ok out' →
      parse_verneed_loop0_loop0 (σ := σ) ⟨a,z⟩ d names strtab i i1 i2 i3 i4 aux = ok names' → Agree names' out' := by
  intro count
  induction count with
  | zero =>
    intro q a z names names' aux out out' left _ agree _ ref run
    cases ref
    unfold parse_verneed_loop0_loop0 at run
    rw [LoopRounds.last (y := names) (by
      unfold parse_verneed_loop0_loop0.body
      exact Straight.pass (last16 a z (by omega)) _)] at run
    cases same run
    exact agree
  | succ count ih =>
    intro q a z names names' aux out out' left at_ agree aligned ref run
    have here := at_ (Nat.succ_ne_zero _)
    unfold versionAsksFrom at ref
    obtain ⟨_,room,ref⟩ := CoreLink.bind_ok.mp ref
    have room := of_decide_eq_true (CoreLink.require_ok.mp room)
    obtain ⟨n,named,ref⟩ := CoreLink.bind_ok.mp ref
    unfold parse_verneed_loop0_loop0 at run
    rw [loop.eq_def] at run
    peel run with y body
    unfold parse_verneed_loop0_loop0.body at body
    obtain ⟨a',isA,go⟩ := more16 a z (by omega)
    peel body with r next
    cases same (go.symm.trans next)
    peel body with r cast
    obtain ⟨t,rfl⟩ := cast_fits host layouts.vernaux layouts.aux_at (by rw [here]; exact aligned.1) (by rw [here]; omega) cast
    dsimp only at body
    have len := (cast_ok host layouts.vernaux cast (by decide)).1
    rcases tested body with ⟨_,body⟩ | ⟨no,_⟩
    swap
    · exact absurd (UScalar.eq_of_val_eq (by simpa using len)) no
    peel body with v read
    obtain ⟨fits,v_⟩ := record_ok host layouts.vernaux cast (by decide) read
    rw [here] at fits v_
    have other := v_.other.trans (field_cell fits (by decide))
    have label := v_.label.trans (field_cell fits (by decide))
    have next_ := v_.next.trans (field_cell fits (by decide))
    obtain ⟨inside,text_⟩ := text_ok is named
    rw [← label] at inside text_
    peel body with names1 put
    have agree1 := put_need_ok host put inside text_ agree
    rw [other] at agree1
    rcases tested body with ⟨done_,body⟩ | ⟨more_,body⟩
    · cases same body
      cases same run
      have zero : number (bytes d.val) (q+12) 4 = 0 := by rw [← next_,done_]; rfl
      rw [zero] at ref
      cases ref
      exact agree1
    · have some_ : number (bytes d.val) (q+12) 4 ≠ 0 := by
        rw [← next_]; exact fun h => more_ (UScalar.eq_of_val_eq h)
      peel body with w wide
      cases same wide
      peel body with aux1 sum
      cases same sum
      cases same body
      dsimp only at run
      rw [ite_eq_right (by simpa using some_)] at ref
      refine ih (q + number (bytes d.val) (q+12) 4) a' z names1 names' _ _ out' (by omega) ?_ agree1 (aligned.2 some_) ref run
      intro nonzero
      obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
      unfold versionAsksFrom at ref
      obtain ⟨_,room',_⟩ := CoreLink.bind_ok.mp ref
      have room' := of_decide_eq_true (CoreLink.require_ok.mp room')
      have top := in_file d
      rw [onward _ _ (by rw [next_,here]; omega),next_,here]

/-- The same for the records of all libraries. -/
def aligned_needs (b : ByteArray) : Nat → Nat → Prop
  | 0, _ => True
  | count+1, p => p % 4 = 0 ∧ aligned_asks b (number b (p+2) 2) (p + number b (p+8) 4) ∧
      (number b (p+12) 4 ≠ 0 → aligned_needs b count (p + number b (p+12) 4))

theorem needs_ok {d : Slice Std.U8} (host : Host σ) (layouts : NeededLayouts σ d.val) {strtab : Slice Std.U8} {strings : Section}
    (is : strtab.val = field d.val strings.start strings.size) {stop : Std.U64} (ends : stop.val ≤ d.val.length) :
    ∀ (count p : Nat) (a z : Std.U32) (names names' : alloc.vec.Vec (Option NeededVersion)) (need : Std.U64) (out out' : List (Nat × String)),
      count = z.val - a.val → (count ≠ 0 → need.val = p) → Agree names out → aligned_needs (bytes d.val) count p →
      versionNeedsFrom number (bytes d.val) strings stop.val count p out = .ok out' →
      parse_verneed_loop0 (σ := σ) ⟨a,z⟩ d names strtab need stop = ok names' → Agree names' out' := by
  intro count
  induction count with
  | zero =>
    intro p a z names names' need out out' left _ agree _ ref run
    cases ref
    unfold parse_verneed_loop0 at run
    rw [LoopRounds.last (y := names) (by
      unfold parse_verneed_loop0.body
      exact Straight.pass (last32 a z (by omega)) _)] at run
    cases same run
    exact agree
  | succ count ih =>
    intro p a z names names' need out out' left at_ agree aligned ref run
    have here := at_ (Nat.succ_ne_zero _)
    have top := in_file d
    unfold versionNeedsFrom at ref
    obtain ⟨_,room,ref⟩ := CoreLink.bind_ok.mp ref
    have room := of_decide_eq_true (CoreLink.require_ok.mp room)
    obtain ⟨out1,asks,ref⟩ := CoreLink.bind_ok.mp ref
    unfold parse_verneed_loop0 at run
    rw [loop.eq_def] at run
    peel run with y body
    unfold parse_verneed_loop0.body at body
    obtain ⟨a',isA,go⟩ := more32 a z (by omega)
    peel body with r next
    cases same (go.symm.trans next)
    peel body with r cast
    obtain ⟨t,rfl⟩ := cast_fits host layouts.verneed layouts.need_at (by rw [here]; exact aligned.1) (by rw [here]; omega) cast
    dsimp only at body
    have len := (cast_ok host layouts.verneed cast (by decide)).1
    rcases tested body with ⟨_,body⟩ | ⟨no,_⟩
    swap
    · exact absurd (UScalar.eq_of_val_eq (by simpa using len)) no
    peel body with v read
    obtain ⟨fits,v_⟩ := record_ok host layouts.verneed cast (by decide) read
    rw [here] at fits v_
    have count_ := v_.count.trans (field_cell fits (by decide))
    have aux_ := v_.aux.trans (field_cell fits (by decide))
    have next_ := v_.next.trans (field_cell fits (by decide))
    peel body with w wide
    cases same wide
    peel body with aux1 sum
    cases same sum
    peel body with names1 inner
    have agree1 : Agree names1 out1 := by
      refine asks_ok host layouts is ends _ (p + number (bytes d.val) (p+8) 4) _ _ names names1 _ out out1
        (by rw [← count_]; rfl) (fun nonzero => ?_) agree aligned.2.1 asks inner
      obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
      rw [hc] at asks
      unfold versionAsksFrom at asks
      obtain ⟨_,room',_⟩ := CoreLink.bind_ok.mp asks
      have room' := of_decide_eq_true (CoreLink.require_ok.mp room')
      rw [onward _ _ (by rw [aux_,here]; omega),aux_,here]
    rcases tested body with ⟨done_,body⟩ | ⟨more_,body⟩
    · cases same body
      cases same run
      have zero : number (bytes d.val) (p+12) 4 = 0 := by rw [← next_,done_]; rfl
      rw [zero] at ref
      cases ref
      exact agree1
    · have some_ : number (bytes d.val) (p+12) 4 ≠ 0 := by
        rw [← next_]; exact fun h => more_ (UScalar.eq_of_val_eq h)
      rw [ite_eq_right (by simpa using some_)] at ref
      peel body with w wide
      cases same wide
      peel body with need1 sum
      cases same sum
      have after : count ≠ 0 → (core.num.U64.saturating_add need (core.convert.num.FromU64U32.from v.vn_next)).val =
          p + number (bytes d.val) (p+12) 4 ∧ p + number (bytes d.val) (p+12) 4 + 16 ≤ stop.val := by
        intro nonzero
        obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
        unfold versionNeedsFrom at ref
        obtain ⟨_,room',_⟩ := CoreLink.bind_ok.mp ref
        have room' := of_decide_eq_true (CoreLink.require_ok.mp room')
        exact ⟨by rw [onward _ _ (by rw [next_,here]; omega),next_,here],room'⟩
      rcases tested body with ⟨far,body⟩ | ⟨_,body⟩
      · cases same body
        cases same run
        cases count with
        | zero => cases ref; exact agree1
        | succ c =>
          obtain ⟨h1,h2⟩ := after (Nat.succ_ne_zero _)
          have : stop.val ≤ _ := far
          omega
      · cases same body
        exact ih _ a' z names1 names' _ _ out' (by omega) (fun h => (after h).1) agree1 (aligned.2.2 some_) ref run

theorem usize_of {x : Std.U64} {r} (small : x.val ≤ Std.Usize.max)
    (h : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok r) : ∃ y, r = .Ok y ∧ y.val = x.val := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  exact spec.1 small

theorem strings_ok {d : Slice Std.U8} {t : bald_elf_abi.Shdr} {o} (inside : t.sh_offset.val + t.sh_size.val ≤ d.val.length)
    (run : parse_verneed.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ShdrOptionShared1SliceU8.call_once d t = ok o) :
    ∃ s, o = some s ∧ s.val = field d.val t.sh_offset.val t.sh_size.val := by
  have top := d.property
  unfold parse_verneed.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ShdrOptionShared1SliceU8.call_once at run
  peel run with r one
  obtain ⟨a,rfl,isA⟩ := usize_of (by omega) one
  peel run with o1 kept
  cases same kept
  peel run with cf go
  cases same go
  peel run with r two
  obtain ⟨n,rfl,isN⟩ := usize_of (by omega) two
  peel run with o1 kept
  cases same kept
  peel run with cf go
  cases same go
  peel run with o2 plus_
  have sum := Usize.checked_add_bv_spec a n
  rw [same plus_] at sum
  cases o2 with
  | none => simp only at sum; omega
  | some z =>
    have z_ := sum.2.1
    peel run with cf go
    cases same go
    cases o with
    | none =>
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at run
      split at run
      · cases same run
      · rename_i no; exact absurd ⟨show a.val ≤ z.val by omega,show z.val ≤ d.val.length by omega⟩ no
    | some s =>
      refine ⟨s,rfl,?_⟩
      rw [(piece_ok run).2.2,z_,isA,isN,Nat.add_sub_cancel_left]

/-- The versions by index are those of the reference, if it can read them all and each record is at a multiple of 4. -/
theorem parse_verneed_ok {d : Slice Std.U8} (host : Host σ) (layouts : NeededLayouts σ d.val) {hs : Slice bald_elf_abi.Shdr} {names out}
    {header strings : Section} {x t : bald_elf_abi.Shdr} (found : hs.val.find? (fun s => s.sh_type.val = 0x6ffffffe) = some x)
    (linked : hs.val[x.sh_link.val]? = some t)
    (start : header.start = x.sh_offset.val) (size : header.size = x.sh_size.val) (info : header.info = x.sh_info.val)
    (starts : strings.start = t.sh_offset.val) (sizes : strings.size = t.sh_size.val)
    (inside : strings.start + strings.size ≤ d.val.length) (ends : header.start + header.size ≤ d.val.length)
    (aligned : aligned_needs (bytes d.val) header.info header.start)
    (ref : versionNeeds number (bytes d.val) strings header = .ok out)
    (run : parse_verneed (σ := σ) d hs = ok names) : Agree names out := by
  have top := in_file d
  unfold parse_verneed at run
  peel run with i iter
  peel run with r look
  obtain ⟨o,it⟩ := r
  have o_ := kind_found (kind := bald_elf_types.SHT_GNU_VERNEED) (fun a => rfl) iter look
  have same_ : hs.val.find? (fun s => decide (s.sh_type = bald_elf_types.SHT_GNU_VERNEED)) = some x := by
    rw [← found]
    congr 1; funext s
    rw [decide_eq_decide,bald_elf_types.SHT_GNU_VERNEED]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  rw [same_] at o_
  subst o_
  peel run with i1 cast
  have i1_ : i1.val = x.sh_link.val := by rw [← same cast]; exact widened _
  peel run with o1 get
  rw [get_index,i1_,linked] at get
  cases same get
  peel run with o2 table
  obtain ⟨s,rfl,isS⟩ := strings_ok (by omega) table
  peel run with strtab given_
  obtain rfl : s = strtab := same given_
  peel run with stop sum
  cases same sum
  have stop_ : (core.num.U64.saturating_add x.sh_offset x.sh_size).val = header.start + header.size := by
    show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.sh_offset.val + x.sh_size.val))).toNat = _
    rw [BitVec.toNat_ofNat]
    scalar_tac
  refine needs_ok host layouts (strings := strings) (by rw [isS,starts,sizes]) (by rw [stop_]; exact ends) header.info header.start _ _ _ names _ [] out
    (by rw [info]; rfl) (fun _ => start.symm) (fun i => by simp [held]) aligned (by rw [stop_]; exact ref) run

#print axioms needs_ok
#print axioms parse_verneed_ok

end bald_dynamic.bald_dso_tables
