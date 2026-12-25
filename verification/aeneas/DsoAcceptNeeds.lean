import DsoAccept
import DsoVerneed

set_option linter.unusedSimpArgs false

/-! Reading `.gnu.version_r` returns for a library that the reference reads, too. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (Section)
open LinkBytes (bytes)
open SystemLink (versionAsksFrom versionNeedsFrom versionNeeds)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What reading the needed versions wants of the calls outside of the translation. -/
structure NeededAt (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) : Prop where
  verneed : CastsAt σ bald_elf_abi.Verneed.Insts.BytemuckPodPod 16 4 d
  vernaux : CastsAt σ bald_elf_abi.Vernaux.Insts.BytemuckPodPod 16 4 d
  scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n

/-- Looking for a name returns, also if there is none. -/
theorem looks (host : Host σ) (scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n) (t : Slice Std.U8) (off : Std.U64) :
    ∃ o, bald_elf_string_table.c_str (σ := σ) t off = ok o := by
  by_cases inside : off.val < t.val.length
  · obtain ⟨s,run⟩ := spells host scans inside; exact ⟨_,run⟩
  obtain ⟨k,fits,k_⟩ := host.whole off
  refine ⟨none,?_⟩
  unfold bald_elf_string_table.c_str
  simp only [fits,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  · rename_i le
    have le : k.val ≤ t.val.length := le
    have empty : (t.drop k).length = 0 := by simp; omega
    simp only [Std.bind_ok,core.slice.Slice.is_empty,empty,decide_true,ite_true]
  · simp only [Std.bind_ok,core.option.FromResidual.from_residual]

theorem put_need_gives (host : Host σ) (scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n) (names strtab v a) :
    ∃ names', put_need (σ := σ) names strtab v a = ok names' := by
  obtain ⟨o,one⟩ := looks host scans strtab (core.convert.num.FromU64U32.from a.vna_name)
  obtain ⟨o',two⟩ := looks host scans strtab (core.convert.num.FromU64U32.from v.vn_file)
  unfold put_need
  simp only [lift,Std.bind_ok,one]
  cases o with
  | none => exact ⟨_,rfl⟩
  | some text =>
    simp only [two,Std.bind_ok]
    obtain ⟨file,is⟩ : ∃ file, core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o' = ok file := by
      cases o' <;> exact ⟨_,rfl⟩
    simp only [is,Std.bind_ok]
    exact puts _ _ _ _

theorem asks_gives {d : Slice Std.U8} (host : Host σ) (layouts : NeededLayouts σ d.val) (at_ : NeededAt σ d.val) {strtab : Slice Std.U8} {strings : Section}
    {stop : Nat} (ends : stop ≤ d.val.length) {i i1 i2 i3 i4} :
    ∀ (count q : Nat) (a z : Std.U16) (names : alloc.vec.Vec (Option NeededVersion)) (aux : Std.U64) (out out' : List (Nat × String)),
      count = z.val - a.val → (count ≠ 0 → aux.val = q) → aligned_asks (bytes d.val) count q →
      versionAsksFrom number (bytes d.val) strings stop count q out = .ok out' →
      ∃ names', parse_verneed_loop0_loop0 (σ := σ) ⟨a,z⟩ d names strtab i i1 i2 i3 i4 aux = ok names' := by
  intro count
  induction count with
  | zero =>
    intro q a z names aux out out' left _ _ _
    refine ⟨names,?_⟩
    unfold parse_verneed_loop0_loop0
    rw [LoopRounds.last (y := names) (by
      unfold parse_verneed_loop0_loop0.body
      exact Straight.pass (last16 a z (by omega)) _)]
  | succ count ih =>
    intro q a z names aux out out' left here_ aligned ref
    have here := here_ (Nat.succ_ne_zero _)
    unfold versionAsksFrom at ref
    obtain ⟨_,room,ref⟩ := CoreLink.bind_ok.mp ref
    have room := of_decide_eq_true (CoreLink.require_ok.mp room)
    obtain ⟨n,named,ref⟩ := CoreLink.bind_ok.mp ref
    obtain ⟨a',isA,go⟩ := more16 a z (by omega)
    obtain ⟨t,cast,v,read,v_⟩ := records host layouts.vernaux at_.vernaux (off := aux) (what := toStr "vernaux") (by rw [here]; exact aligned.1)
      (by omega) (by decide)
    have len := (cast_ok host layouts.vernaux cast (by decide)).1
    have len : Slice.len t = 1#usize := UScalar.eq_of_val_eq (by simpa using len)
    rw [here] at v_
    have next_ := v_.next.trans (field_cell (by omega) (by decide))
    obtain ⟨names1,put⟩ := put_need_gives host at_.scans names strtab ⟨i,i1,i2,i3,i4⟩ v
    unfold parse_verneed_loop0_loop0
    by_cases last : v.vna_next = 0#u32
    · exact ⟨names1,LoopRounds.last (by
        unfold parse_verneed_loop0_loop0.body
        simp only [go,Std.bind_ok,uncurry,cast,len,ite_true,read,put,last])⟩
    · rw [LoopRounds.more (y := (⟨a',z⟩,names1,core.num.U64.saturating_add aux (core.convert.num.FromU64U32.from v.vna_next))) (by
        unfold parse_verneed_loop0_loop0.body
        simp only [go,Std.bind_ok,uncurry,cast,len,ite_true,read,put,last,ite_false,lift])]
      have some_ : number (bytes d.val) (q+12) 4 ≠ 0 := by
        rw [← next_]; exact fun h => last (UScalar.eq_of_val_eq h)
      rw [ite_eq_right (by simpa using some_)] at ref
      obtain ⟨names',run⟩ := ih (q + number (bytes d.val) (q+12) 4) a' z names1 (core.num.U64.saturating_add aux (core.convert.num.FromU64U32.from v.vna_next))
        _ out' (by omega) (by
          intro nonzero
          obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
          unfold versionAsksFrom at ref
          obtain ⟨_,room',_⟩ := CoreLink.bind_ok.mp ref
          have room' := of_decide_eq_true (CoreLink.require_ok.mp room')
          have top := in_file d
          rw [onward _ _ (by rw [next_,here]; omega),next_,here]) (aligned.2 some_) ref
      exact ⟨names',run⟩

theorem needs_gives {d : Slice Std.U8} (host : Host σ) (layouts : NeededLayouts σ d.val) (at_ : NeededAt σ d.val) {strtab : Slice Std.U8} {strings : Section}
    {stop : Std.U64} (ends : stop.val ≤ d.val.length) :
    ∀ (count p : Nat) (a z : Std.U32) (names : alloc.vec.Vec (Option NeededVersion)) (need : Std.U64) (out out' : List (Nat × String)),
      count = z.val - a.val → (count ≠ 0 → need.val = p) → aligned_needs (bytes d.val) count p →
      versionNeedsFrom number (bytes d.val) strings stop.val count p out = .ok out' →
      ∃ names', parse_verneed_loop0 (σ := σ) ⟨a,z⟩ d names strtab need stop = ok names' := by
  intro count
  induction count with
  | zero =>
    intro p a z names need out out' left _ _ _
    refine ⟨names,?_⟩
    unfold parse_verneed_loop0
    rw [LoopRounds.last (y := names) (by
      unfold parse_verneed_loop0.body
      exact Straight.pass (last32 a z (by omega)) _)]
  | succ count ih =>
    intro p a z names need out out' left here_ aligned ref
    have here := here_ (Nat.succ_ne_zero _)
    have top := in_file d
    unfold versionNeedsFrom at ref
    obtain ⟨_,room,ref⟩ := CoreLink.bind_ok.mp ref
    have room := of_decide_eq_true (CoreLink.require_ok.mp room)
    obtain ⟨out1,asks,ref⟩ := CoreLink.bind_ok.mp ref
    obtain ⟨a',isA,go⟩ := more32 a z (by omega)
    obtain ⟨t,cast,v,read,v_⟩ := records host layouts.verneed at_.verneed (off := need) (what := toStr "verneed") (by rw [here]; exact aligned.1)
      (by omega) (by decide)
    have len := (cast_ok host layouts.verneed cast (by decide)).1
    have len : Slice.len t = 1#usize := UScalar.eq_of_val_eq (by simpa using len)
    rw [here] at v_
    have count_ := v_.count.trans (field_cell (by omega) (by decide))
    have aux_ := v_.aux.trans (field_cell (by omega) (by decide))
    have next_ := v_.next.trans (field_cell (by omega) (by decide))
    obtain ⟨names1,inner⟩ := asks_gives host layouts at_ (strtab := strtab) (strings := strings) ends (i := v.vn_version) (i1 := v.vn_cnt) (i2 := v.vn_file)
      (i3 := v.vn_aux) (i4 := v.vn_next) _ (p + number (bytes d.val) (p+8) 4) 0#u16 v.vn_cnt names
      (core.num.U64.saturating_add need (core.convert.num.FromU64U32.from v.vn_aux)) out out1 (by rw [← count_]; rfl) (by
        intro nonzero
        obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
        rw [hc] at asks
        unfold versionAsksFrom at asks
        obtain ⟨_,room',_⟩ := CoreLink.bind_ok.mp asks
        have room' := of_decide_eq_true (CoreLink.require_ok.mp room')
        rw [onward _ _ (by rw [aux_,here]; omega),aux_,here]) aligned.2.1 asks
    unfold parse_verneed_loop0
    by_cases last : v.vn_next = 0#u32
    · rw [last] at inner
      exact ⟨names1,LoopRounds.last (by
        unfold parse_verneed_loop0.body
        simp only [go,Std.bind_ok,uncurry,cast,len,ite_true,read,lift,last,inner])⟩
    · by_cases far : core.num.U64.saturating_add need (core.convert.num.FromU64U32.from v.vn_next) ≥ stop
      · exact ⟨names1,LoopRounds.last (by
          unfold parse_verneed_loop0.body
          simp only [go,Std.bind_ok,uncurry,cast,len,ite_true,read,lift,inner,last,ite_false,far])⟩
      rw [LoopRounds.more (y := (⟨a',z⟩,names1,core.num.U64.saturating_add need (core.convert.num.FromU64U32.from v.vn_next))) (by
        unfold parse_verneed_loop0.body
        simp only [go,Std.bind_ok,uncurry,cast,len,ite_true,read,lift,inner,last,ite_false,far])]
      have some_ : number (bytes d.val) (p+12) 4 ≠ 0 := by
        rw [← next_]; exact fun h => last (UScalar.eq_of_val_eq h)
      rw [ite_eq_right (by simpa using some_)] at ref
      obtain ⟨names',run⟩ := ih (p + number (bytes d.val) (p+12) 4) a' z names1 (core.num.U64.saturating_add need (core.convert.num.FromU64U32.from v.vn_next))
        _ out' (by omega) (by
          intro nonzero
          obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
          unfold versionNeedsFrom at ref
          obtain ⟨_,room',_⟩ := CoreLink.bind_ok.mp ref
          have room' := of_decide_eq_true (CoreLink.require_ok.mp room')
          rw [onward _ _ (by rw [next_,here]; omega),next_,here]) (aligned.2.2 some_) ref
      exact ⟨names',run⟩

/-- The table of needed versions can be read. -/
theorem parse_verneed_gives {d : Slice Std.U8} (host : Host σ) (layouts : NeededLayouts σ d.val) (at_ : NeededAt σ d.val) {hs : Slice bald_elf_abi.Shdr}
    (whole : ∀ x, hs.val.find? (fun s => s.sh_type.val = 0x6ffffffe) = some x → ∃ t strings out, hs.val[x.sh_link.val]? = some t ∧
      t.sh_offset.val + t.sh_size.val ≤ d.val.length ∧ x.sh_offset.val + x.sh_size.val ≤ d.val.length ∧
      aligned_needs (bytes d.val) x.sh_info.val x.sh_offset.val ∧
      versionNeedsFrom number (bytes d.val) strings (x.sh_offset.val + x.sh_size.val) x.sh_info.val x.sh_offset.val [] = .ok out) :
    ∃ names, parse_verneed (σ := σ) d hs = ok names := by
  have top := in_file d
  have most := d.property
  obtain ⟨i,it,iter,found⟩ := kind_finds hs (kind := bald_elf_types.SHT_GNU_VERNEED)
    (inst := parse_verneed.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0ShdrBool) (f := ()) (fun a => rfl)
  have same_ : hs.val.find? (fun s => decide (s.sh_type = bald_elf_types.SHT_GNU_VERNEED)) = hs.val.find? (fun s => s.sh_type.val = 0x6ffffffe) := by
    congr 1; funext s
    rw [decide_eq_decide,bald_elf_types.SHT_GNU_VERNEED]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  rw [same_] at found
  unfold parse_verneed
  simp only [iter,Std.bind_ok,found,uncurry]
  cases is : hs.val.find? (fun s => s.sh_type.val = 0x6ffffffe) with
  | none => exact ⟨_,rfl⟩
  | some x =>
    obtain ⟨t,strings,out,link,fits,ends,aligned,ref⟩ := whole x is
    have link' : hs.val[(UScalar.cast .Usize x.sh_link : Std.Usize).val]? = some t := by rw [widened]; exact link
    obtain ⟨a,start,a_⟩ := host.whole t.sh_offset
    obtain ⟨n,size,n_⟩ := host.whole t.sh_size
    obtain ⟨z,plus_,z_⟩ := adds (x := a) (y := n) (by omega)
    obtain ⟨s,cut⟩ := gets (d := d) (a := a) (z := z) (by omega) (by omega)
    have piece : parse_verneed.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ShdrOptionShared1SliceU8.call_once d t = ok (some s) := by
      unfold parse_verneed.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0ShdrOptionShared1SliceU8.call_once
      simp only [start,size,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,lift,plus_,cut]
    have stop_ : (core.num.U64.saturating_add x.sh_offset x.sh_size).val = x.sh_offset.val + x.sh_size.val := by
      show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.sh_offset.val + x.sh_size.val))).toNat = _
      rw [BitVec.toNat_ofNat]
      scalar_tac
    obtain ⟨names,run⟩ := needs_gives host layouts at_ (strtab := s) (strings := strings) (stop := core.num.U64.saturating_add x.sh_offset x.sh_size)
      (by rw [stop_]; exact ends) x.sh_info.val x.sh_offset.val 0#u32 x.sh_info (alloc.vec.Vec.new (Option NeededVersion)) x.sh_offset [] out rfl
      (fun _ => rfl) aligned (by rw [stop_]; exact ref)
    refine ⟨names,?_⟩
    simp only [lift,Std.bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,link',core.option.Option.and_then,piece,
      core.option.Option.unwrap_or_default,run]

#print axioms parse_verneed_gives
#print axioms asks_gives
#print axioms needs_gives
end bald_dynamic.bald_dso_tables
