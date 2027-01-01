import Straight
import DynPlaceBits
import LayoutBuiltinStep

/-! One section's address and file position. `place_label` succeeds exactly
when the placement model accepts the section, and then yields the model's row
and next cursors. The model's own theorems give alignment, order and the
file mapping. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted
namespace SectionStep
set_option linter.unusedSimpArgs false

def unpaged : bald_args_elf.Magic → Bool
  | .NMagic => true
  | _ => false

def config (s : Step) : Config :=
  ⟨s.page.val,s.segment_address.val,s.segment_offset.val,unpaged s.magic⟩

def cursors (s : Step) : State :=
  ⟨s.address.val,s.offset.val,s.relro_start.map UScalar.val,s.relro_end.val,s.previous_relro,s.wrote_writable,
    s.tbss_cursor.map UScalar.val⟩

def input (s : Step) (removed : Bool) : Place.Input :=
  ⟨s.section.size.val,s.section.align.val,s.section.flags.val,s.section.sh_type = 8#u32,s.relro,removed⟩

/-! ## Checked words -/

theorem less (a : Std.U64) (h : valid a.val) :
    ∃ m, a - 1#u64 = ok m ∧ Std.U64.wrapping_sub a 1#u64 = m ∧ m.val = a.val - 1 :=
  Straight.minus64 a 1#u64 (valid_pos h)

theorem sum (x y : Std.U64) :
    (∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val ∧ x.val + y.val < bound) ∨
      (U64.checked_add x y = none ∧ bound ≤ x.val + y.val) := by
  have h := check x y
  cases e : U64.checked_add x y with
  | none =>
    rw [e] at h
    refine .inr ⟨rfl,?_⟩
    by_contra lt
    rw [ite_eq_left (by omega)] at h
    cases h
  | some z =>
    rw [e] at h
    by_cases lt : x.val + y.val < bound
    · rw [ite_eq_left lt] at h
      exact .inl ⟨z,rfl,Option.some.inj h,lt⟩
    · rw [ite_eq_right lt] at h
      cases h

theorem difference (x y : Std.U64) :
    (∃ z, U64.checked_sub x y = some z ∧ z.val = x.val - y.val ∧ y.val ≤ x.val) ∨
      (U64.checked_sub x y = none ∧ x.val < y.val) := by
  have h := U64.checked_sub_bv_spec x y
  cases e : U64.checked_sub x y with
  | none => rw [e] at h; exact .inr ⟨rfl,h⟩
  | some z => rw [e] at h; exact .inl ⟨z,rfl,by have := h.2.1; omega,h.1⟩

theorem powerOfTwo (a : Nat) (lt : a < bound) : a.isPowerOfTwo ↔ valid a := by
  rw [← Nat.isPowerOfTwo'_iff]
  simp only [Nat.isPowerOfTwo',valid,lt,decide_true,Bool.and_true,decide_eq_true_eq,beq_iff_eq]
  exact eq_comm

theorem validated (a : Std.U64) :
    bald_arithmetic.Pow2Alignment.new a = ok (if valid a.val then some a else none) := by
  have h := powerOfTwo a.val (limit a)
  by_cases v : (valid a.val : Prop)
  · simp [bald_arithmetic.Pow2Alignment.new,core.num.U64.is_power_of_two,UScalar.is_power_of_two,h,v]
  · simp [bald_arithmetic.Pow2Alignment.new,core.num.U64.is_power_of_two,UScalar.is_power_of_two,h,v]

theorem alignUp (a x : Std.U64) (h : valid a.val) :
    (∃ z, bald_arithmetic.Pow2Alignment.checked_align_up a x = ok (some z) ∧ z.val = Mir.up x.val a.val ∧
        Mir.up x.val a.val < bound) ∨
      (bald_arithmetic.Pow2Alignment.checked_align_up a x = ok none ∧ bound ≤ Mir.up x.val a.val) := by
  obtain ⟨m,sub,wrap,hm⟩ := less a h
  have fits := alignBound x.val a.val h
  simp only [bald_arithmetic.Pow2Alignment.checked_align_up,bald_arithmetic.Pow2Alignment.align_down,sub,wrap,bind_ok,lift]
  rcases sum x m with ⟨z,e,zv,lt⟩|⟨e,ge⟩
  · refine .inl ⟨z &&& ~~~m,by simp [e],?_,fits.mp (by omega)⟩
    rw [lower z m _ h hm,zv,hm,padded _ _ (valid_pos h)]
  · exact .inr ⟨by simp [e],by by_contra lt; exact absurd (fits.mpr (by omega)) (by omega)⟩

theorem within (a x : Std.U64) (h : valid a.val) :
    ∃ r, bald_arithmetic.Pow2Alignment.offset a x = ok r ∧ r.val = x.val % a.val := by
  obtain ⟨m,sub,wrap,hm⟩ := less a h
  refine ⟨x &&& m,by simp [bald_arithmetic.Pow2Alignment.offset,sub,wrap,lift],?_⟩
  change x.val &&& m.val = _
  rw [hm,bounded h]

theorem flag (flags mask : Std.U64) (k : Nat) (h : mask.val = 2^k) :
    (flags &&& mask != 0#u64) = flags.val.testBit k := by
  have e := Nat.and_two_pow flags.val k
  have v : (flags &&& mask).val = flags.val &&& 2 ^ k := h ▸ UScalar.val_and ..
  rw [e] at v
  have pos := Nat.two_pow_pos k
  cases b : flags.val.testBit k <;> simp only [b,Bool.toNat_false,Bool.toNat_true] at v
  · simp only [bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (by simpa using v)
  · simp only [bne_iff_ne]
    intro z
    simp [z] at v

theorem writeBit : bald_elf_types.SHF_WRITE = ok 1#u64 := by
  rw [bald_elf_types.SHF_WRITE]
  exact Straight.shl _ _ (by decide)

theorem tlsBit : bald_elf_types.SHF_TLS = ok 1024#u64 := by
  rw [bald_elf_types.SHF_TLS]
  exact Straight.shl _ _ (by decide)

/-! ## The file position -/

/-- Where the bytes of a section at `address` go. -/
def place (s : Step) (address : Std.U64) : Nat :=
  Mir.file s.offset.val (address.val - s.address.val) s.segment_offset.val (address.val - s.segment_address.val)

theorem filed (s : Step) (address size : Std.U64) (after : s.address.val ≤ address.val) :
    (∃ f e, file_range s address size = ok (some (f,e)) ∧ f.val = place s address ∧
        e.val = place s address + size.val ∧ s.segment_address.val ≤ address.val ∧
        place s address + size.val < bound) ∨
      (file_range s address size = ok none ∧
        ¬ (s.segment_address.val ≤ address.val ∧ place s address + size.val < bound)) := by
  obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 address s.address after
  simp only [file_range,sub,wrap,bind_ok,lift,place,Mir.file]
  rcases sum s.offset d with ⟨x,e,xv,_⟩|⟨e,ge⟩
  swap
  · exact .inr ⟨by simp [e,core.option.Try.branch,core.option.FromResidual.from_residual],by omega⟩
  rcases difference address s.segment_address with ⟨g,e₂,gv,le⟩|⟨e₂,lt⟩
  swap
  · exact .inr ⟨by simp [e,e₂,core.option.Try.branch,core.option.FromResidual.from_residual],by omega⟩
  rcases sum s.segment_offset g with ⟨y,e₃,yv,_⟩|⟨e₃,ge⟩
  swap
  · exact .inr ⟨by simp [e,e₂,e₃,core.option.Try.branch,core.option.FromResidual.from_residual],by omega⟩
  have top : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := core.cmp.impls.OrdU64.max_val ..
  rw [xv,yv,dv,gv] at top
  rcases sum (core.cmp.impls.OrdU64.max x y) size with ⟨z,e₄,zv,lt⟩|⟨e₄,ge⟩
  · exact .inl ⟨_,z,by simp [e,e₂,e₃,e₄,core.option.Try.branch],top,by omega,le,by omega⟩
  · exact .inr ⟨by simp [e,e₂,e₃,e₄,core.option.Try.branch,core.option.FromResidual.from_residual],by omega⟩

/-! ## The step -/

/-- The gap that `-n` leaves before the first writable data, and whether this
is that section. -/
theorem gapped (s : Step) (removed : Bool) (page : valid s.page.val) :
    ∃ (first : Bool) (gap : Std.U64),
      first = Mir.firstData false (config s).nmagic (cursors s).wrote ((input s removed).flags.testBit 0)
        (input s removed).live ∧
      gap.val = extra (config s) (cursors s) (input s removed) ∧
      ∀ {β} (k : Bool → Std.U64 → Result β), (do
        let b ← bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq s.magic bald_args_elf.Magic.NMagic
        let first_data : Bool ←
          if b then
            if s.wrote_writable then ok false
            else do
              let i ← bald_elf_types.SHF_WRITE
              let i1 ← lift (s.section.flags &&& i)
              if i1 != 0#u64 then ok (s.section.size != 0#u64) else ok false
          else ok false
        let gap ←
          if first_data then do
            let i ← bald_arithmetic.Pow2Alignment.offset s.page s.address
            if i != 0#u64 then bald_arithmetic.Pow2Alignment.get s.page else ok 0#u64
          else ok 0#u64
        k first_data gap) = k first gap := by
  obtain ⟨r,off,rv⟩ := within s.page s.address page
  have live : (s.section.size != 0#u64) = (s.section.size.val != 0) := by
    simp only [bne,beq_eq_decide,UScalar.eq_equiv]
    rfl
  have rest : (r != 0#u64) = !(s.address.val % s.page.val == 0) := by
    rw [← rv]
    simp only [bne,beq_eq_decide,UScalar.eq_equiv]
    rfl
  have write := flag s.section.flags 1#u64 0 rfl
  have paged : bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq s.magic bald_args_elf.Magic.NMagic =
      ok (unpaged s.magic) := by
    cases s.magic <;> simp [bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq,Discriminant.read_discriminant,
      bald_args_elf.Magic.read_discriminant,unpaged]
  refine ⟨_,if Mir.firstData false (config s).nmagic s.wrote_writable (s.section.flags.val.testBit 0)
      (input s removed).live && !(s.address.val % s.page.val == 0) then s.page else 0#u64,rfl,?_,?_⟩
  · simp only [extra,config,cursors,input,Place.Input.live,Mir.gap,Mir.firstData]
    rcases Bool.eq_false_or_eq_true (unpaged s.magic) with a|a <;>
      rcases Bool.eq_false_or_eq_true s.wrote_writable with b|b <;>
      rcases Bool.eq_false_or_eq_true (s.section.flags.val.testBit 0) with c|c <;>
      rcases Bool.eq_false_or_eq_true (s.section.size.val != 0) with d|d <;>
      rcases Bool.eq_false_or_eq_true (s.address.val % s.page.val == 0) with e|e <;>
      simp only [a,b,c,d,e,ite_true,ite_false,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.false_eq_true] <;> rfl
  · intro β k
    simp only [writeBit,bind_ok,lift,write,off,rest,live,bald_arithmetic.Pow2Alignment.get,config,cursors,input,
      Place.Input.live,Mir.firstData,paged]
    rcases Bool.eq_false_or_eq_true (unpaged s.magic) with a|a <;>
      rcases Bool.eq_false_or_eq_true s.wrote_writable with b|b <;>
      rcases Bool.eq_false_or_eq_true (s.section.flags.val.testBit 0) with c|c <;>
      rcases Bool.eq_false_or_eq_true (s.section.size.val != 0) with d|d <;>
      rcases Bool.eq_false_or_eq_true (s.address.val % s.page.val == 0) with e|e <;>
      simp only [a,b,c,d,e,ite_true,ite_false,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.false_eq_true] <;>
      simp only [bind_ok,ite_true,ite_false,Bool.false_eq_true]

theorem accepts {c : Config} {s : State} {x : Place.Input} : checked c s x = true ↔
    valid x.align ∧ valid c.page ∧ s.v + extra c s x < bound ∧ addr c s x + x.size < bound ∧
      (x.nobits = true ∨ c.base ≤ addr c s x ∧ pos c s x + x.size < bound) := by
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,and_assoc]

/-- What a call must return. -/
def Placed (s : Step) (removed : Bool) (r : Result (core.result.Result Unit bald_failure.Failure × Step)) : Prop :=
  ∃ o t, r = ok (o,t) ∧
    if checked (config s) (cursors s) (input s removed) then
      o = .Ok () ∧ cursors t = advanceState (config s) (cursors s) (input s removed) ∧
        ⟨t.section.addr.val,UScalar.val (ty := .U64) t.section.offset,UScalar.val (ty := .U64) t.section.lma⟩ =
          row (config s) (cursors s) (input s removed) ∧
        t.section = {s.section with addr := t.section.addr, lma := t.section.lma, offset := t.section.offset} ∧
        config t = config s ∧ t.magic = s.magic ∧ t.relro = s.relro
    else o = .Err .DoesNotFit ∧ t = s

theorem refused {s : Step} {removed : Bool} (no : ¬ checked (config s) (cursors s) (input s removed)) :
    Placed s removed (ok (.Err .DoesNotFit,s)) :=
  ⟨.Err .DoesNotFit,s,rfl,by rw [ite_eq_right no]; exact ⟨rfl,rfl⟩⟩

theorem live_iff (s : Step) (removed : Bool) : (input s removed).live = decide (s.section.size > 0#u64) := by
  simp only [input,Place.Input.live,bne,beq_eq_decide]
  by_cases z : s.section.size.val = 0
  · simp [z]
  · have : s.section.size > 0#u64 := by scalar_tac
    simp [z,this]

theorem goes {α : Type} (v : α) : core.option.Try.branch (some v) = ok (.Continue v) := rfl
theorem halts {α : Type} : core.option.Try.branch (none : Option α) = ok (.Break none) := rfl
theorem quits {α : Type} : core.option.FromResidual.from_residual α none = ok none := rfl
theorem okSome {α ε : Type} (v : α) (e : ε) : core.option.Option.ok_or (some v) e = ok (.Ok v) := rfl
theorem okNone {α ε : Type} (e : ε) : core.option.Option.ok_or (none : Option α) e = ok (.Err e) := rfl
theorem branchOk {α ε : Type} (v : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result α ε) = ok (.Continue v) := rfl
theorem branchErr {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem residual {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
theorem picks {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y : Result α) = ok (if p then x else y) := (apply_ite ok p x y).symm

theorem both (a b : Bool) : Mir.tbss a b = if b = true then a else false := by
  cases a <;> cases b <;> rfl

theorem tls_both (a b : Bool) : Mir.tbss a b = (a && b) := by
  cases a <;> cases b <;> rfl

theorem advance_tls {c : Config} {s : State} {x : Place.Input} (keep : x.removed = false) (tls : x.tb = true) :
    advanceState c s x = {s with tls := some (addr c s x + x.size)} := by
  simp only [advanceState,Mir.restore,keep,tls,Bool.false_eq_true,ite_false,ite_true]

/-- Where a RELRO run that ends moves its limit. -/
def stopped (c : Config) (s : State) (x : Place.Input) : Nat :=
  if Mir.exitRun s.prev (run s x) && s.stop == s.v + extra c s x then initial c s x else s.stop

def grows (c : Config) (s : State) (x : Place.Input) : Bool :=
  Mir.extend (run s x) s.first.isNone
    (Mir.contiguous (stopped c s x == initial c s x) s.prev (decide (c.base ≤ stopped c s x)))

theorem advance_run {c : Config} {s : State} {x : Place.Input} (keep : x.removed = false) (tls : ¬ x.tb = true) :
    advanceState c s x = ⟨addr c s x + x.size,if x.nobits then s.f else pos c s x + x.size,
      if grows c s x then some (s.first.getD (addr c s x)) else s.first,
      if grows c s x then addr c s x + x.size else stopped c s x,run s x,
      s.wrote || Mir.firstData false c.nmagic s.wrote (x.flags.testBit 0) x.live,s.tls⟩ := by
  have tls := Bool.eq_false_iff.mpr tls
  simp only [advanceState,Mir.restore,keep,tls,Bool.false_eq_true,ite_false]
  rfl

theorem leaving (a b : Bool) : (if a = true then decide ¬b = true else false) = Mir.exitRun a b := by
  cases a <;> cases b <;> rfl

theorem extending (a b c d e : Bool) : (if a = true then if b = true then true else if c = true then true
    else if d = true then e else false else false) = Mir.extend a b (Mir.contiguous c d e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem starts (s : Step) : (cursors s).v = s.address.val := rfl

theorem maybe (o : Option Std.U64) (x : Std.U64) :
    (core.option.Option.unwrap_or o x).val = (o.map UScalar.val).getD x.val := by
  cases o <;> rfl

set_option maxHeartbeats 1500000 in
/-- `place_label` succeeds exactly when the model accepts the section, and
then writes the model's row and next cursors and nothing else. -/
theorem placed_exactly (s : Step) (removed : Bool) (page : valid s.page.val) :
    Placed s removed (place_label s removed) := by
  rw [place_label]
  simp only [validated,bind_ok]
  by_cases align : (valid s.section.align.val : Prop)
  swap
  · rw [ite_eq_right align]
    simp only [okNone,branchErr,residual,bind_ok]
    exact refused fun h => align (accepts.mp h).1
  rw [ite_eq_left align]
  obtain ⟨first,gap,fv,gv,gaps⟩ := gapped s removed page
  simp only [okSome,branchOk,bald_layout_merge_types.OutputSection.is_nobits,bald_elf_types.SHT_NOBITS,bind_ok]
  rw [gaps]
  have dotted : s.address.val + gap.val = (cursors s).v + extra (config s) (cursors s) (input s removed) := by
    rw [gv,starts]
  rcases sum s.address gap with ⟨dot,e,dv,small⟩|⟨e,ge⟩
  swap
  · simp only [e,lift,okNone,branchErr,residual,bind_ok]
    exact refused fun h => by have := (accepts.mp h).2.2.1; omega
  rw [dotted] at dv small
  have tb : (input s removed).tb = if decide (s.section.sh_type = 8#u32) = true then
      s.section.flags.val.testBit 10 else false := both _ _
  simp only [e,lift,okSome,branchOk,bind_ok,tlsBit,flag s.section.flags 1024#u64 10 rfl,picks,← tb,
    bald_address_domains.Lma.new,bald_address_domains.Lma.at_vma,bald_address_domains.FileOffset.new]
  by_cases tls : (input s removed).tb = true
  · rw [ite_eq_left tls]
    have nobits : (input s removed).nobits = true :=
      ((Bool.and_eq_true _ _).mp ((tls_both _ _).symm.trans tls)).2
    have spot := maybe s.tbss_cursor dot
    rw [dv] at spot
    have where_ : addr (config s) (cursors s) (input s removed) =
        Mir.up (core.option.Option.unwrap_or s.tbss_cursor dot).val s.section.align.val := by
      rw [spot,addr,ite_eq_left tls]; rfl
    rcases alignUp s.section.align (core.option.Option.unwrap_or s.tbss_cursor dot) align with
      ⟨a,e₂,av,_⟩|⟨e₂,ge⟩
    swap
    · simp only [e₂,okNone,branchErr,residual,bind_ok]
      exact refused fun h => by have := (accepts.mp h).2.2.2.1; omega
    rw [← where_] at av
    rcases sum a s.section.size with ⟨z,e₃,zv,fits⟩|⟨e₃,ge⟩
    swap
    · simp only [e₂,e₃,okSome,okNone,branchOk,branchErr,residual,bind_ok]
      exact refused fun h => by have := (accepts.mp h).2.2.2.1; rw [av] at ge; simp only [input] at this ge; omega
    simp only [e₂,e₃,okSome,branchOk,bind_ok]
    have yes : checked (config s) (cursors s) (input s removed) = true :=
      accepts.mpr ⟨align,page,small,by rw [← av]; exact fits,.inl nobits⟩
    cases removed
    · refine ⟨.Ok (),_,rfl,?_⟩
      rw [ite_eq_left yes]
      refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl⟩
      · rw [advance_tls rfl tls,← av]
        exact congrArg (fun n => {cursors s with tls := some n}) zv
      · simp only [row,pos,nobits,ite_true,← av]
        rfl
    · refine ⟨.Ok (),_,rfl,?_⟩
      rw [ite_eq_left yes]
      refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl⟩
      · exact (Place.removed rfl).symm
      · simp only [row,pos,nobits,ite_true,← av]
        rfl
  rw [ite_eq_right tls]
  have run_ : (if s.relro = true then if s.section.size > 0#u64 then true else s.previous_relro else false) =
      run (cursors s) (input s removed) := by
    rw [run,Mir.nextRun,live_iff]
    simp only [decide_eq_true_eq]
    rfl
  have exit_ : (if s.previous_relro = true then decide ¬run (cursors s) (input s removed) = true else false) =
      Mir.exitRun (cursors s).prev (run (cursors s) (input s removed)) := by
    exact leaving _ _
  simp only [run_,exit_]
  obtain ⟨o,begun,start⟩ : ∃ o, (if Mir.exitRun (cursors s).prev (run (cursors s) (input s removed)) = true then
        bald_arithmetic.Pow2Alignment.checked_align_up s.page dot else ok (some dot)) = ok o ∧
      ((∃ a, o = some a ∧ a.val = initial (config s) (cursors s) (input s removed)) ∨
        (o = none ∧ bound ≤ initial (config s) (cursors s) (input s removed))) := by
    by_cases l : Mir.exitRun (cursors s).prev (run (cursors s) (input s removed)) = true
    · simp only [l,ite_true,initial]
      rw [← dv]
      rcases alignUp s.page dot page with ⟨a,e₂,av,_⟩|⟨e₂,ge⟩
      · exact ⟨_,e₂,.inl ⟨a,rfl,av⟩⟩
      · exact ⟨_,e₂,.inr ⟨rfl,ge⟩⟩
    · rw [ite_eq_right l]
      exact ⟨_,rfl,.inl ⟨dot,rfl,by rw [initial,ite_eq_right l,dv]⟩⟩
  have where_ : addr (config s) (cursors s) (input s removed) =
      Mir.up (initial (config s) (cursors s) (input s removed)) s.section.align.val := by
    rw [addr,ite_eq_right tls]; rfl
  have over := aligned (initial (config s) (cursors s) (input s removed)) s.section.align.val (valid_pos align)
  rw [← where_] at over
  rw [begun]
  rcases start with ⟨a,rfl,av⟩|⟨rfl,ge⟩
  swap
  · simp only [okNone,branchErr,residual,bind_ok]
    exact refused fun h => by have := (accepts.mp h).2.2.2.1; omega
  simp only [okSome,branchOk,bind_ok]
  rcases alignUp s.section.align a align with ⟨v,e₂,vv,_⟩|⟨e₂,ge⟩
  swap
  · simp only [e₂,okNone,branchErr,residual,bind_ok]
    exact refused fun h => by have := (accepts.mp h).2.2.2.1; rw [av] at ge; omega
  rw [av,← where_] at vv
  rcases sum v s.section.size with ⟨z,e₃,zv,fits⟩|⟨e₃,ge⟩
  swap
  · simp only [e₂,e₃,okSome,okNone,branchOk,branchErr,residual,bind_ok]
    exact refused fun h => by have := (accepts.mp h).2.2.2.1; rw [vv] at ge; simp only [input] at this ge; omega
  simp only [e₂,e₃,okSome,branchOk,bind_ok]
  have nb : decide (s.section.sh_type = 8#u32) = (input s removed).nobits := rfl
  rw [nb]
  have near : s.address.val ≤ v.val := by
    have up := aligned ((cursors s).v + extra (config s) (cursors s) (input s removed)) s.page.val (valid_pos page)
    have : (cursors s).v + extra (config s) (cursors s) (input s removed) ≤
        initial (config s) (cursors s) (input s removed) := by
      rw [initial]
      split
      · exact up.1
      · exact le_rfl
    rw [vv,← starts s]
    omega
  obtain ⟨o,got,files⟩ : ∃ o, (if (input s removed).nobits = true then ok (some (s.offset,s.offset)) else
        file_range s v s.section.size) = ok o ∧
      ((∃ f g, o = some (f,g) ∧ f.val = pos (config s) (cursors s) (input s removed) ∧
          g.val = (if (input s removed).nobits then (cursors s).f else
            pos (config s) (cursors s) (input s removed) + (input s removed).size) ∧
          ((input s removed).nobits = true ∨ (config s).base ≤ addr (config s) (cursors s) (input s removed) ∧
            pos (config s) (cursors s) (input s removed) + (input s removed).size < bound)) ∨
        (o = none ∧ ¬ ((input s removed).nobits = true ∨
          (config s).base ≤ addr (config s) (cursors s) (input s removed) ∧
            pos (config s) (cursors s) (input s removed) + (input s removed).size < bound))) := by
    by_cases b : (input s removed).nobits = true
    · simp only [b,ite_true]
      exact ⟨_,rfl,.inl ⟨s.offset,s.offset,rfl,by rw [pos,ite_eq_left b]; rfl,rfl,.inl trivial⟩⟩
    · rw [ite_eq_right b,ite_eq_right b]
      have at_ : place s v = pos (config s) (cursors s) (input s removed) := by
        rw [pos,ite_eq_right b,← vv]; rfl
      rcases filed s v s.section.size near with ⟨f,g,run,fv,gv,le,lt⟩|⟨run,no⟩
      · rw [at_] at fv gv lt
        exact ⟨_,run,.inl ⟨f,g,rfl,fv,gv,.inr ⟨by rw [← vv]; exact le,lt⟩⟩⟩
      · refine ⟨_,run,.inr ⟨rfl,?_⟩⟩
        rw [at_,vv] at no
        rintro (h|h)
        · exact b h
        · exact no h
  rw [got]
  rcases files with ⟨f,g,rfl,fp,gp,room⟩|⟨rfl,no⟩
  swap
  · simp only [okNone,branchErr,residual,bind_ok]
    exact refused fun h => no (accepts.mp h).2.2.2.2
  simp only [okSome,branchOk,bind_ok]
  have yes : checked (config s) (cursors s) (input s removed) = true :=
    accepts.mpr ⟨align,page,small,by rw [← vv]; exact fits,room⟩
  cases removed
  · obtain ⟨p,pe,pv⟩ : ∃ p, (if Mir.exitRun (cursors s).prev (run (cursors s) (input s false)) = true then
          if s.relro_end = dot then a else s.relro_end else s.relro_end) = p ∧
        p.val = stopped (config s) (cursors s) (input s false) := by
      refine ⟨_,rfl,?_⟩
      rw [stopped,← dv,← av]
      have same : (s.relro_end = dot) ↔ (((cursors s).stop == dot.val) = true) := by
        rw [beq_iff_eq]; exact UScalar.eq_equiv ..
      cases Mir.exitRun (cursors s).prev (run (cursors s) (input s false))
      · rfl
      · by_cases h : s.relro_end = dot
        · rw [ite_eq_left rfl,ite_eq_left h,same.mp h]; rfl
        · rw [ite_eq_left rfl,ite_eq_right h,Bool.eq_false_iff.mpr (mt same.mpr h)]; rfl
    rw [pe]
    have extends_ : (if run (cursors s) (input s false) = true then
          if core.option.Option.is_none s.relro_start = true then true
          else if p = a then true else if s.previous_relro = true then decide (s.segment_address ≤ p) else false
        else false) = grows (config s) (cursors s) (input s false) := by
      rw [grows,← pv,← av]
      have same : (p = a) ↔ ((p.val == a.val) = true) := by
        rw [beq_iff_eq]; exact UScalar.eq_equiv ..
      have none_ : core.option.Option.is_none s.relro_start = (cursors s).first.isNone := by
        simp only [cursors]; cases s.relro_start <;> rfl
      simp only [none_,same]
      exact extending _ _ _ _ _
    rw [extends_]
    refine ⟨.Ok (),_,rfl,?_⟩
    rw [ite_eq_left yes]
    refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl⟩
    · rw [advance_run rfl tls,← vv,← pv,← gp,← fv]
      cases grows (config s) (cursors s) (input s false)
      · exact congrArg (fun n => (⟨n,_,_,_,_,_,_⟩ : State)) zv
      · simp only [cursors,ite_true,Option.map_some,maybe,zv]
        rfl
    · rw [row,← fp,← vv]
  · refine ⟨.Ok (),_,rfl,?_⟩
    rw [ite_eq_left yes]
    refine ⟨rfl,(Place.removed rfl).symm,?_,rfl,rfl,rfl,rfl⟩
    rw [row,← fp,← vv]

/-! ## What the model gives a call -/

/-- From cursors at or below the segment's file mapping, a section is aligned,
starts at or after both cursors, and has its bytes on that mapping. The next
cursors keep the property, so it holds along a segment of any length. -/
theorem placed_safely (s t : Step) (removed : Bool) (page : valid s.page.val)
    (from_ : Coherent (config s) (cursors s)) (run : place_label s removed = ok (.Ok (),t)) :
    Safe (config s) (cursors s) (input s removed) (row (config s) (cursors s) (input s removed)) ∧
      t.section.addr.val = addr (config s) (cursors s) (input s removed) ∧
      cursors t = advanceState (config s) (cursors s) (input s removed) ∧
      Coherent (config t) (cursors t) ∧ Monotone (cursors s) (cursors t) := by
  obtain ⟨o,u,ran,spec⟩ := placed_exactly s removed page
  rw [run] at ran
  simp only [ok.injEq,Prod.mk.injEq] at ran
  obtain ⟨rfl,rfl⟩ := ran
  split at spec
  · rename_i yes
    obtain ⟨_,next,at_,_,same,_⟩ := spec
    have on := progress from_ yes
    exact ⟨placed from_ yes,congrArg Row.v at_,next,by rw [same,next]; exact on.1,by rw [next]; exact on.2.1⟩
  · simp at spec

/-! ## The lazy GOT -/

theorem multiple {x a : Nat} (h : valid a) (m : x % a = 0) : Mir.up x a = x := by
  have r := aligned x a (valid_pos h)
  exact Nat.le_antisymm (r.2.2 x le_rfl m) r.1

/-- The reserved words end on the first protection boundary that leaves room
for them, and both cursors skip the same padding. Neither moves on overflow. -/
theorem lazy_got_boundary (p : Pages) (address offset size : Std.U64) (relro : valid p.relro.val) :
    let stop := Mir.up (address.val + size.val) p.relro.val
    ∃ r a o, p.lazy_got address offset size = ok (r,a,o) ∧
      if bound ≤ stop then r = .Err (toStr "lazy GOT header address overflows") ∧ a = address ∧ o = offset
      else if bound ≤ offset.val + (stop - size.val - address.val) then
        r = .Err (toStr "lazy GOT header file offset overflows") ∧ a = address ∧ o = offset
      else r = .Ok () ∧ a.val + size.val = stop ∧ address.val ≤ a.val ∧ a.val < address.val + p.relro.val ∧
        o.val + address.val = offset.val + a.val := by
  intro stop
  have least := skew_min (address.val + size.val) 0 p.relro.val (valid_pos relro)
  change First _ _ _ stop at least
  have low := least.1
  have high := least.2.2.1
  rw [Pages.lazy_got]
  rcases sum address size with ⟨e,add,ev,_⟩|⟨add,ge⟩
  swap
  · refine ⟨.Err (toStr "lazy GOT header address overflows"),address,offset,by simp [add,lift,core.option.Option.and_then,
      core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],?_⟩
    rw [ite_eq_left (by omega)]
    exact ⟨rfl,rfl,rfl⟩
  rcases alignUp p.relro e relro with ⟨z,up,zv,_⟩|⟨up,ge⟩
  swap
  · refine ⟨.Err (toStr "lazy GOT header address overflows"),address,offset,by simp [add,up,lift,
      core.option.Option.and_then,      Pages.lazy_got.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
      core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],?_⟩
    rw [ev] at ge
    rw [ite_eq_left ge]
    exact ⟨rfl,rfl,rfl⟩
  rw [ev] at zv
  have zl := limit z
  obtain ⟨a,sub,wrap,av⟩ := Straight.minus64 z size (by omega)
  obtain ⟨d,sub₂,wrap₂,dv⟩ := Straight.minus64 a address (by omega)
  have inside : ¬ bound ≤ stop := by omega
  rcases sum offset d with ⟨o,add₂,ov,_⟩|⟨add₂,ge⟩
  · refine ⟨.Ok (),a,o,by simp [add,up,sub,wrap,sub₂,wrap₂,add₂,lift,core.option.Option.and_then,
      Pages.lazy_got.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
      core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch],?_⟩
    rw [ite_eq_right inside,ite_eq_right (by omega)]
    exact ⟨rfl,by omega,by omega,by omega,by omega⟩
  · refine ⟨.Err (toStr "lazy GOT header file offset overflows"),address,offset,by simp [add,up,sub,wrap,sub₂,wrap₂,
      add₂,lift,
      core.option.Option.and_then,      Pages.lazy_got.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
      core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],?_⟩
    rw [ite_eq_right inside,ite_eq_left (by omega)]
    exact ⟨rfl,rfl,rfl⟩

/-- A section whose alignment the cursors already meet starts at them: the
lazy GOT after `lazy_got`, whose words align to a divisor of the boundary. -/
theorem lands_at_cursors (s : Step) (page : valid s.page.val) (align : valid s.section.align.val)
    (met : s.address.val % s.section.align.val = 0) (paged : (config s).nmagic = false)
    (outside : s.previous_relro = false) (regular : (input s false).nobits = false)
    (after : s.segment_address.val ≤ s.address.val)
    (line : s.offset.val + s.segment_address.val = s.address.val + s.segment_offset.val)
    (fits : s.address.val + s.section.size.val < bound ∧ s.offset.val + s.section.size.val < bound) :
    ∃ t, place_label s false = ok (.Ok (),t) ∧ t.section.addr = s.address ∧
      UScalar.val (ty := .U64) t.section.offset = s.offset.val ∧
      t.address.val = s.address.val + s.section.size.val ∧ t.offset.val = s.offset.val + s.section.size.val := by
  have tls : (input s false).tb = false := by rw [Place.Input.tb,tls_both,regular,Bool.and_false]
  have none_ : extra (config s) (cursors s) (input s false) = 0 := by simp [extra,Mir.gap,paged]
  have at_ : addr (config s) (cursors s) (input s false) = s.address.val := by
    have first : initial (config s) (cursors s) (input s false) = s.address.val := by
      rw [initial,none_]
      simp [Mir.exitRun,cursors,outside]
    simp only [addr,tls,Bool.false_eq_true,ite_false,first]
    exact multiple align met
  have file_ : pos (config s) (cursors s) (input s false) = s.offset.val := by
    rw [pos,at_,regular]
    simp only [Bool.false_eq_true,ite_false,Mir.file,cursors,config]
    omega
  obtain ⟨o,t,run,spec⟩ := placed_exactly s false page
  have yes : checked (config s) (cursors s) (input s false) = true := by
    refine accepts.mpr ⟨align,page,?_,?_,.inr ⟨?_,?_⟩⟩
    · rw [none_]; exact limit s.address
    · rw [at_]; exact fits.1
    · rw [at_]; exact after
    · rw [file_]; exact fits.2
  rw [ite_eq_left yes] at spec
  obtain ⟨rfl,next,spot,-⟩ := spec
  rw [advance_run rfl (by simp [tls]),at_,file_,regular] at next
  refine ⟨t,run,UScalar.eq_of_val_eq ((congrArg Row.v spot).trans at_),(congrArg Row.f spot).trans file_,
    congrArg State.v next,congrArg State.f next⟩

#print axioms placed_exactly
#print axioms placed_safely
#print axioms lazy_got_boundary
#print axioms lands_at_cursors

end SectionStep
