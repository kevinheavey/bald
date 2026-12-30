import MachoLinkBaldUnwind
import UnwindImage

/-! Bald's compact records, against what the claim reads. Here an object of the Rust stands for the plain `Held` of the claim. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open bald_macho_types (RelocationInfo)
open bald_macho_input (MachoObject MachoSection)
open MachoLink.Bald (Held Parts Goes Which Pointers)
open UnwindFields (Went Leads external number stored Holds)
open UnwindObject (IsFor)
open PartialLoop (bound)
open UnwindFinish (step_eq)
namespace UnwindHeld

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def recordOf (r : RelocationInfo) : MachoLink.Reloc.Record :=
  ⟨r.r_address.val.toNat,r.r_info.val % 2^24,r.r_info.val/2^24 % 2 == 1,r.r_info.val/2^25 % 4,r.r_info.val/2^27 % 2 == 1,r.r_info.val/2^28⟩

/-- **The Rust's object `m` is `x`**, which has its sections, records and symbols in plain types. -/
structure Means (m : MachoObject) (x : Parts) : Prop where
  sections : ∀ k : Nat, x.held.sections[k]?.isSome = m.sections.val[k]?.isSome ∧ ∀ s p, m.sections.val[k]? = some s → x.held.sections[k]? = some p → p.address = s.addr.val ∧ p.size = s.size.val ∧
    ∀ d, MachoObject.section_bytes m s = ok d → p.data = LinkBytes.bytes d.val
  records : ∀ k : Nat, x.held.records[k]? = (m.sections.val[k]?).map fun s => s.relocs.val.map recordOf
  rows : ∀ k : Nat, x.held.rows[k]?.isSome = m.symbols.val[k]?.isSome ∧ ∀ y r, m.symbols.val[k]? = some y → x.held.rows[k]? = some r → r.type = y.n_type.val ∧ r.value = y.n_value.val
  home : x.home = m.sym_sect.val.map UScalar.val
  /-- Fields lie in their sections. -/
  low : ∀ s ∈ m.sections.val, ∀ r ∈ s.relocs.val, 0 ≤ r.r_address.val

/-- The map has the last record of each field. -/
theorem by_offset_run {l : Slice RelocationInfo} {m} (h : by_offset l = ok m) (q : Std.I64) :
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Std.I64) core.cmp.EqI64 m q = ok (l.val.reverse.find? fun r => r.r_address.val == q.val) := by
  have compare : ∀ x, core.cmp.EqI64.partialEqInst.eq q x = ok (decide (q = x)) := fun x => by simp [core.cmp.EqI64,core.cmp.PartialEqI64]
  rw [std.collections.hash.map.HashMap.get.spec _ _ m q id (fun _ _ => rfl) compare]
  congr 1
  unfold by_offset at h
  obtain ⟨m0,h0,h⟩ := bound h
  obtain ⟨iter,h1,h⟩ := bound h
  cases ParFold.same h1
  cases ParFold.same h0
  unfold by_offset_loop at h
  refine PartialLoop.returns (body := fun x : core.slice.iter.Iter RelocationInfo × std.collections.hash.map.HashMap Std.I64 RelocationInfo => by_offset_loop.body x.1 x.2)
    (fun x => x.1.slice = l ∧ (x.2.entries.find? fun e => decide (q = id e.1)).map Prod.snd = (l.val.take x.1.i).reverse.find? fun r => r.r_address.val == q.val)
    (fun y => (y.entries.find? fun e => decide (q = id e.1)).map Prod.snd = l.val.reverse.find? fun r => r.r_address.val == q.val) ?_ (x := (⟨l,0⟩,_)) ⟨rfl,by simp⟩ h
  rintro ⟨⟨sl,i⟩,m⟩ r ⟨rfl,now⟩ run
  simp only at now run
  unfold by_offset_loop.body at run
  cases left : sl.val.drop i with
  | nil =>
    rw [LoopRounds.noItem _ i left] at run
    simp only [step_eq,bind_ok,uncurry,ok.injEq] at run
    subst run
    rw [List.take_of_length_le (List.drop_eq_nil_iff.mp left)] at now
    exact now
  | cons p rest =>
    obtain ⟨next,-,-⟩ := LoopRounds.item _ i p rest left
    rw [next] at run
    simp only [step_eq,bind_ok,uncurry,lift] at run
    obtain ⟨⟨o,m'⟩,put,run⟩ := bound run
    cases ParFold.same run
    refine ⟨rfl,?_⟩
    unfold std.collections.hash.map.HashMap.insert at put
    obtain ⟨old,_,put⟩ := bound put
    have put := ParFold.same put
    simp only [Prod.mk.injEq] at put
    rw [← put.2]
    have lt : i < sl.val.length := by
      by_contra ge
      rw [List.drop_eq_nil_of_le (by omega)] at left; cases left
    have at_ : sl.val[i] = p := by
      rw [List.drop_eq_getElem_cons lt] at left; exact (List.cons.inj left).1
    rw [List.take_succ_eq_append_getElem lt,at_,List.reverse_append,List.reverse_singleton,List.singleton_append,List.find?_cons,List.find?_cons]
    have same : (core.convert.num.FromI64I32.from p.r_address).val = p.r_address.val := by simp
    by_cases e : p.r_address.val = q.val
    · have a : decide (q = id (core.convert.num.FromI64I32.from p.r_address)) = true := decide_eq_true (IScalar.eq_of_val_eq (by rw [id,same,e]))
      have b : (p.r_address.val == q.val) = true := by simpa using e
      simp only [a,b,Option.map_some]
    · have a : decide (q = id (core.convert.num.FromI64I32.from p.r_address)) = false := decide_eq_false fun h => e (by rw [h,id,same])
      have b : (p.r_address.val == q.val) = false := by simpa using e
      simp only [a,b]
      exact now

/-- The relocation of a field, if no two are of the same field. -/
theorem relocation_iff {self : CuResolver} {l : Slice RelocationInfo} (map : by_offset l = ok self.relocations) (once : l.val.Pairwise fun a b => a.r_address.val ≠ b.r_address.val) {i : Std.Usize}
    (small : i.val < 2^31) (r : RelocationInfo) : CuResolver.relocation self i = ok (some r) ↔ r ∈ l.val ∧ r.r_address.val = i.val := by
  have cast : (UScalar.hcast .I64 i).val = i.val := by
    simp only [UScalar.hcast_val_eq,IScalarTy.I64_numBits_eq]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold CuResolver.relocation
  simp only [lift,step_eq,bind_ok,by_offset_run map,cast,ok.injEq]
  constructor
  · intro h
    have hit := List.find?_some h
    exact ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),by simpa using hit⟩
  · rintro ⟨mem,is⟩
    cases f : l.val.reverse.find? (fun r => r.r_address.val == (i.val : Int)) with
    | none => exact absurd is (by simpa using List.find?_eq_none.mp f r (List.mem_reverse.mpr mem))
    | some q =>
      have hit := List.find?_some f
      have mq := List.mem_reverse.mp (List.mem_of_find?_eq_some f)
      have hit : q.r_address.val = i.val := by simpa using hit
      obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp mem
      obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp mq
      have pairs := List.pairwise_iff_getElem.mp once
      rcases Nat.lt_trichotomy u v with lt | rfl | lt
      · exact absurd (is.trans hit.symm) (pairs u v hu hv lt)
      · rfl
      · exact absurd (hit.trans is.symm) (pairs v u hv hu lt)

/-- Where sections of object `o` went, by plain numbers. -/
def went (out : Slice bald_macho_core.OutSec) (places : bald_macho_core.MachoPlacements) (o : bald_macho_ids.ObjectId) (n w : Nat) : Prop :=
  ∃ k : bald_macho_ids.InputSectionId, UScalar.val k = n ∧ Went out places o k w

theorem kind_is (b : Std.U8) : b.val/2%8 = 7 ↔ b.val &&& 0xe = 0xe := by
  have : ∀ v : BitVec 8, v.toNat/2%8 = 7 ↔ v.toNat &&& 0xe = 0xe := by decide
  exact this b.bv

theorem external_is (r : RelocationInfo) : (recordOf r).external = true ↔ external r := by simp [recordOf,external]

/-- **Bald's code follows a field as the plain relation says.** -/
theorem leads_iff {inputs : UnwindInfoInputs} {o : Std.Usize} {self : CuResolver} {m : MachoObject} {x : Parts} {sec : MachoSection} {n : Nat} (is : IsFor self inputs o sec) (few : inputs.objects.val.length < 2^32)
    (object : inputs.objects.val[o.val]? = some m) (means : Means m x) (at_ : m.sections.val[n]? = some sec)
    (once : sec.relocs.val.Pairwise fun a b => a.r_address.val ≠ b.r_address.val) {i : Nat} (small : i < 2^31) (t : Nat) :
    Leads self i t ↔ Goes x.held x.home (went inputs.out_secs inputs.placements self.object_index) n i t := by
  have index : UScalar.val self.object_index = o.val := by
    have run := IsFor.index (self := self) is
    unfold bald_macho_ids.ObjectId.from_usize_unchecked at run
    simp only [lift,step_eq,bind_ok] at run
    have run : UScalar.cast .U32 o = self.object_index := by
      first
        | exact ParFold.same run
        | (obtain ⟨_,_,run⟩ := bound run; exact ParFold.same run)
    have := (List.getElem?_eq_some_iff.mp object).1
    rw [← run,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)
  have own : self.objects.val[UScalar.val self.object_index]? = some m := by rw [(IsFor.objects (self := self) is),index]; exact object
  obtain ⟨m',hm',bytes_⟩ := (IsFor.bytes (self := self) is)
  have : m' = m := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,object,ok.injEq] at hm'; exact hm'.symm
  subst this
  have deref : sec.relocs.deref.val = sec.relocs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have records : x.held.records[n]? = some (sec.relocs.val.map recordOf) := by rw [means.records,at_]; rfl
  obtain ⟨p,hp⟩ : ∃ p, x.held.sections[n]? = some p := by
    have := (means.sections n).1; rw [at_] at this; exact Option.isSome_iff_exists.mp this
  have data := ((means.sections n).2 sec p at_ hp).2.2 _ bytes_
  -- A record and its plain form name the same section and address.
  have which : ∀ (r : RelocationInfo) (k : bald_macho_ids.InputSectionId) (a : Nat), i+8 ≤ self.bytes.val.length → (Holds m' r self.bytes i k a ↔ Which x.held x.home (recordOf r) (stored self.bytes i) (UScalar.val k) a) := by
    intro r k a fits
    unfold Holds Which
    simp only [fits,true_and]
    by_cases ext : external r
    · rw [ite_eq_left ext,ite_eq_left ((external_is r).mpr ext)]
      have num : (recordOf r).number = number r := rfl
      rw [num]
      constructor
      · rintro ⟨y,hy,kind,home,rfl⟩
        obtain ⟨row,hr⟩ : ∃ row, x.held.rows[number r]? = some row := by
          have := (means.rows (number r)).1; rw [hy] at this; exact Option.isSome_iff_exists.mp this
        obtain ⟨ty,value⟩ := (means.rows (number r)).2 y row hy hr
        exact ⟨row,hr,by unfold MachoLink.Read.Row.kind; rw [ty]; exact (kind_is _).mp kind,by rw [means.home,List.getElem?_map,home]; rfl,by rw [value]⟩
      · rintro ⟨row,hr,kind,home,rfl⟩
        obtain ⟨y,hy⟩ : ∃ y, m'.symbols.val[number r]? = some y := by
          have := (means.rows (number r)).1; rw [hr] at this; exact Option.isSome_iff_exists.mp this.symm
        obtain ⟨ty,value⟩ := (means.rows (number r)).2 y row hy hr
        rw [means.home,List.getElem?_map] at home
        obtain ⟨k',hk,e⟩ := Option.map_eq_some_iff.mp home
        exact ⟨y,hy,(kind_is _).mpr (by unfold MachoLink.Read.Row.kind at kind; rw [ty] at kind; exact kind),by rw [hk]; exact congrArg some (UScalar.eq_of_val_eq e),by rw [value]⟩
    · rw [ite_eq_right ext,ite_eq_right (fun h => ext ((external_is r).mp h))]
      exact Iff.rfl
  have reads : ∀ v, CoreLink.field p.data i 8 = .ok v ↔ i+8 ≤ self.bytes.val.length ∧ v = stored self.bytes i := by
    intro v
    rw [data]
    by_cases fits : i+8 ≤ self.bytes.val.length
    · rw [LinkFields.field_unsigned _ _ _ fits]
      simp only [fits,true_and,Except.ok.injEq]; exact eq_comm
    · unfold CoreLink.field
      rw [ite_eq_right (by simpa using fits)]
      simp [fits]
  unfold Leads Goes
  constructor
  · rintro ⟨m2,r,k,s,a,w,hm,⟨i',rfl,rel⟩,holds,hs,hw,ht,near⟩
    rw [own] at hm; cases hm
    obtain ⟨mr,ha⟩ := (relocation_iff (IsFor.relocations (self := self) is) (by rw [deref]; exact once) small r).mp rel
    rw [deref] at mr
    have fits := holds.1
    obtain ⟨q,hq⟩ : ∃ q, x.held.sections[UScalar.val k]? = some q := by
      have := (means.sections (UScalar.val k)).1; rw [hs] at this; exact Option.isSome_iff_exists.mp this
    obtain ⟨address,-,-⟩ := (means.sections _).2 s q hs hq
    refine ⟨p,_,recordOf r,stored self.bytes i'.val,UScalar.val k,a,q,w,hp,records,List.mem_map_of_mem mr,by simp [recordOf,ha],(reads _).mpr ⟨fits,rfl⟩,
      (which r k a fits).mp holds,hq,⟨k,rfl,by rw [← (IsFor.out_secs (self := self) is),← (IsFor.placements (self := self) is)]; exact hw⟩,by rw [address]; exact ht,fun ext => ?_⟩
    rw [address]; exact near fun h => ext ((external_is r).mpr h)
  · rintro ⟨p',rs,r,v,n',a,q,w,hp',hrs,mr,at_i,read,hwhich,hq,⟨k,rfl,hw⟩,ht,near⟩
    rw [hp] at hp'; cases hp'
    rw [records] at hrs; cases hrs
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mr
    obtain ⟨fits,rfl⟩ := (reads _).mp read
    have low := means.low sec (List.mem_of_getElem? at_) r inside
    have at_i : r.r_address.val = i := by simp only [recordOf] at at_i; omega
    obtain ⟨s,hs⟩ : ∃ s, m'.sections.val[UScalar.val k]? = some s := by
      have := (means.sections (UScalar.val k)).1; rw [hq] at this; exact Option.isSome_iff_exists.mp this.symm
    obtain ⟨address,-,-⟩ := (means.sections _).2 s q hs hq
    let i' : Std.Usize := Usize.ofNatCore i (by have := self.bytes.property; scalar_tac)
    have i's : i'.val = i := by simp [i']
    refine ⟨m',r,k,s,a,w,own,⟨i',i's,(relocation_iff (IsFor.relocations (self := self) is) (by rw [deref]; exact once) (by omega) r).mpr ⟨by rw [deref]; exact inside,by omega⟩⟩,(which r k a fits).mpr hwhich,hs,
      by rw [(IsFor.out_secs (self := self) is),(IsFor.placements (self := self) is)]; exact hw,by rw [← address]; exact ht,fun ext => ?_⟩
    rw [← address]; exact near fun h => ext ((external_is r).mp h)

#print axioms leads_iff
end UnwindHeld
