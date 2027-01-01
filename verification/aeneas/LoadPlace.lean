import LoadStart

/-! One section of a LOAD in the default layout: its own bytes in memory and
in the file, on the line that maps the one to the other. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep LoadStart
namespace LoadPlace
set_option linter.unusedSimpArgs false

abbrev Section := bald_layout_merge_types.OutputSection

def zero (s : Section) : Bool := s.sh_type = 8#u32
/-- `.tbss` has no memory of its own in the image. -/
def overlay (s : Section) : Bool := s.flags.val.testBit 10 && zero s

/-- The file cursor is at or below the mapping of the memory cursor. -/
def Line (w : plain.Within) (c : plain.Cursor) : Prop :=
  w.address.val ≤ c.address.val ∧ c.offset.val + w.address.val ≤ c.address.val + w.offset.val

theorem header (s : Section) (n : Std.U64) (h : valid s.align.val) :
    ∃ r, plain.lazy_header s n = ok r ∧ (r = 0#u64 ∨ r = n ∧ n.val ≤ s.size.val ∧ n.val % s.align.val = 0) := by
  have one : max s.align.val 1 = s.align.val := by have := valid_pos h; omega
  unfold plain.lazy_header
  split
  · split
    · rename_i fits
      have wide : (core.cmp.impls.OrdU64.max s.align 1#u64).val = s.align.val := by
        have : (core.cmp.impls.OrdU64.max s.align 1#u64).val = max s.align.val 1 := by
          simp only [core.cmp.impls.OrdU64.max]; split <;> scalar_tac
        rw [this,one]
      simp only [lift,bind_ok,core.num.U64.is_multiple_of,UScalar.is_multiple_of,wide]
      split
      · rename_i even
        exact ⟨n,rfl,.inr ⟨rfl,by scalar_tac,by simpa using even⟩⟩
      · exact ⟨_,rfl,.inl rfl⟩
    · exact ⟨_,rfl,.inl rfl⟩
  · exact ⟨_,rfl,.inl rfl⟩

theorem words (s : Section) (address word : Std.U64) (h : valid s.align.val) (hw : valid word.val) :
    ∃ r, plain.whole_words s address word = ok r ∧ ∀ n, r = some n → s.size.val ≤ n.val ∧ n.val ≤ s.size.val + word.val := by
  unfold plain.whole_words
  rcases raised address s.align h with ⟨a,up₁,_⟩|up₁
  swap
  · exact ⟨none,by simp only [up₁,bind_ok,halts,quits],by simp⟩
  rcases sum a s.size with ⟨b,add,bv,_⟩|⟨add,_⟩
  swap
  · exact ⟨none,by simp only [up₁,bind_ok,goes,lift,add,halts,quits],by simp⟩
  rcases raised b word hw with ⟨c,up₂,cv⟩|up₂
  swap
  · exact ⟨none,by simp only [up₁,bind_ok,goes,lift,add,up₂,halts,quits],by simp⟩
  have high := (aligned b.val word.val (valid_pos hw)).1
  have near : c.val < b.val + word.val := by rw [cv]; exact (skew_min b.val 0 word.val (valid_pos hw)).2.2.1
  obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 c a (by omega)
  refine ⟨some d,by simp only [up₁,bind_ok,goes,lift,add,up₂,sub,wrap],?_⟩
  rintro _ ⟨⟩
  omega

/-- What moving the cursors for a lazy GOT's header does. -/
structure Reserved (n : Nat) (page : Nat) (w w' : plain.Within) (c c' : plain.Cursor) : Prop where
  same : w' = { w with relro := w'.relro } ∧ c' = { c with address := c'.address, offset := c'.offset }
  idle : n = 0 → w' = w ∧ c' = c
  moved : c.address.val ≤ c'.address.val ∧ c'.offset.val + c.address.val = c.offset.val + c'.address.val
  boundary : n ≠ 0 → w'.relro = false ∧ c'.address.val + n = Mir.up (c.address.val + n) page

theorem Reserved.runs {n page w w' c c'} (h : Reserved n page w w' c c') (run : w'.relro = true) : w.relro = true := by
  by_cases z : n = 0
  · rw [← (h.idle z).1]; exact run
  · rw [(h.boundary z).1] at run; cases run

theorem reserved (n : Std.U64) (w : plain.Within) (c : plain.Cursor) (rules : plain.Rules)
    (h : valid rules.pages.relro.val) :
    ∃ r w' c', plain.reserve n w c rules = ok (r,w',c') ∧
      ∀ e, r = some e → Reserved n.val rules.pages.relro.val w w' c c' ∧
        e = (n.val != 0 && (c.relro_start.isNone || w.relro && decide (c.relro_end = c.address))) := by
  unfold plain.reserve
  by_cases z : n = 0#u64
  · subst z
    simp only [ite_true]
    refine ⟨_,_,_,rfl,fun _ e => ⟨⟨⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,⟨le_rfl,rfl⟩,fun no => absurd rfl no⟩,by cases e; rfl⟩⟩
  have some_ : n.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
  obtain ⟨r,a,o,run,spec⟩ := lazy_got_boundary rules.pages c.address c.offset n h
  simp only [z,ite_false]
  obtain ⟨e,choice⟩ : ∃ e, (if core.option.Option.is_none c.relro_start = true then ok (w,true) else do
      let b1 : Bool ← if w.relro = true then ok (decide (c.relro_end = c.address)) else ok false
      ok (w,b1) : Result (plain.Within × Bool)) = ok (w,e) ∧
      e = (c.relro_start.isNone || w.relro && decide (c.relro_end = c.address)) := by
    cases c.relro_start <;> cases w.relro <;> simp [core.option.Option.is_none]
  obtain ⟨choice,is⟩ := choice
  simp only [choice,bind_ok,run,uncurry_apply_pair]
  cases r with
  | Err m =>
    exact ⟨none,w,{ c with address := a, offset := o },by simp [core.result.Result.ok,halts,quits],by simp⟩
  | Ok u =>
    refine ⟨some e,{ w with relro := false },{ c with address := a, offset := o },
      by simp [core.result.Result.ok,goes],fun _ same => ?_⟩
    split at spec
    · simp at spec
    split at spec
    · simp at spec
    obtain ⟨-,stop,low,-,line⟩ := spec
    exact ⟨⟨⟨rfl,rfl⟩,fun e => absurd e some_,⟨low,line⟩,fun _ => ⟨rfl,stop⟩⟩,by
      obtain rfl := Option.some.inj same; rw [← is]; simp [some_]⟩

theorem past (s : Section) (x : Std.U64) (h : valid s.align.val) :
    ∃ r, plain.past_tbss s x = ok r ∧ ∀ v, r = some v → x.val ≤ v.val ∧ (overlay s = false → v = x) ∧
      (overlay s = true → v.val = Mir.up x.val s.align.val) := by
  have tls : (s.flags &&& 1024#u64 != 0#u64) = s.flags.val.testBit 10 := flag _ _ 10 rfl
  unfold plain.past_tbss
  simp only [tlsBit,bind_ok,lift,tls,bald_layout_merge_types.OutputSection.is_nobits,bald_elf_types.SHT_NOBITS]
  unfold overlay zero
  cases s.flags.val.testBit 10
  · exact ⟨_,rfl,by rintro _ ⟨⟩; exact ⟨le_rfl,fun _ => rfl,by simp⟩⟩
  · by_cases z : s.sh_type = 8#u32
    · simp only [z,decide_true,ite_true]
      rcases raised x s.align h with ⟨v,up,is⟩|up
      · refine ⟨_,up,?_⟩
        rintro _ ⟨⟩
        exact ⟨by rw [is]; exact (aligned x.val s.align.val (valid_pos h)).1,by simp,fun _ => is⟩
      · exact ⟨_,up,by simp⟩
    · simp only [z,decide_false,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨_,rfl,by rintro _ ⟨⟩; exact ⟨le_rfl,fun _ => rfl,by simp⟩⟩

structure Fit (rules : plain.Rules) : Prop where
  load : valid rules.pages.load.val
  relro : valid rules.pages.relro.val
  word : valid rules.word.val

/-- A section takes memory in the image. -/
def lives (s : Section) : Prop := overlay s = false ∧ 0 < s.size.val

/-- RELRO protects the section, or the header at its start. -/
def Guarded (rules : plain.Rules) (traits : plain.Traits) : Prop := (rules.relro && traits.relro) = true ∨ traits.lazy = true

/-- The RELRO range starts at the first section that it protects, and stays there. -/
structure Began (P : Section → Prop) (w' : plain.Within) (c c' : plain.Cursor) : Prop where
  kept : ∀ a, c.relro_start = some a → c'.relro_start = some a
  fresh : c.relro_start = none → ∀ a, c'.relro_start = some a → ∃ s, P s ∧ lives s ∧ a = s.addr
  runs : w'.relro = true → c'.relro_start ≠ none

/-- What places sections one after the other. -/
theorem Began.join {P Q R : Section → Prop} {w w' : plain.Within} {c c' c'' : plain.Cursor} (x : Began P w c c')
    (y : Began Q w' c' c'') (left : ∀ s, P s → lives s → R s)
    (right : c.relro_start = none → c'.relro_start = none → ∀ s, Q s → R s) : Began R w' c c'' := by
  refine ⟨fun a h => y.kept a (x.kept a h),fun h a k => ?_,y.runs⟩
  cases m : c'.relro_start with
  | none =>
    obtain ⟨s,p,l⟩ := y.fresh m a k
    exact ⟨s,right h m s p,l⟩
  | some b =>
    obtain ⟨s,p,l,e⟩ := x.fresh h b m
    exact ⟨s,left s p l,l,by rw [← e]; exact Option.some.inj (k.symm.trans (y.kept b m))⟩

/-- What the step to a new page can cost: where RELRO ends, and for the header of a lazy GOT. -/
def toll (rules : plain.Rules) (traits : plain.Traits) (run : Bool) : Nat :=
  if traits.lazy = true ∨ (run = true ∧ (rules.relro && traits.relro) = false) then rules.pages.relro.val else 0

/-- Where the RELRO range ends, once it has a start: at the cursor while its run goes on, and on a page before the cursor then. -/
def Ending (rules : plain.Rules) (run : Bool) (c : plain.Cursor) : Prop :=
  c.relro_start ≠ none → if run = true then c.relro_end = c.address else Mir.up c.relro_end.val rules.pages.relro.val ≤ c.address.val

/-- How a section moves the end of the RELRO range. -/
structure Stopped (rules : plain.Rules) (traits : plain.Traits) (s s' : Section) (w w' : plain.Within) (c c' : plain.Cursor) : Prop where
  ending : Ending rules w'.relro c'
  grows : c.relro_start ≠ none → c.relro_end.val ≤ c'.relro_end.val ∧ (w.relro = false → c'.relro_end = c.relro_end)
  covers : lives s → (rules.relro && traits.relro) = true → c'.relro_end.val = s'.addr.val + s'.size.val
  wakes : w.relro = false → w'.relro = true → lives s ∧ (rules.relro && traits.relro) = true
  shuts : w.relro = true → w'.relro = false → overlay s = false ∧ (rules.relro && traits.relro) = false
  /-- What stays writable lies past the range, except for the header of a lazy GOT. -/
  leaves : overlay s = false → (rules.relro && traits.relro) = false → c'.relro_start ≠ none →
    ∃ n ≤ s'.size.val, (n = 0 ∨ traits.lazy = true ∧ n = rules.lazy.val) ∧ Mir.up c'.relro_end.val rules.pages.relro.val ≤ s'.addr.val + n
  opens : c.relro_start = none → ∀ a, c'.relro_start = some a → a.val ≤ c'.relro_end.val

/-- Where a section goes. -/
structure Put (rules : plain.Rules) (bss : Bool) (traits : plain.Traits) (s s' : Section) (w w' : plain.Within)
    (c c' : plain.Cursor) : Prop where
  same : s' = { s with size := s'.size, addr := s'.addr, lma := s'.lma, offset := s'.offset }
  size : s.size.val ≤ s'.size.val ∧ (bss = false → s'.size = s.size)
  «at» : s'.addr.val % s.align.val = 0 ∧ s'.addr.val + s'.size.val < bound
  line : w'.address = w.address ∧ w'.offset = w.offset ∧ Line w' c'
  later : c.address.val ≤ c'.address.val ∧ c.offset.val ≤ c'.offset.val
  memory : overlay s = false → c.address.val ≤ s'.addr.val ∧ s'.addr.val + s'.size.val ≤ c'.address.val
  stored : zero s = false → c.offset.val ≤ UScalar.val (ty := .U64) s'.offset ∧
    UScalar.val (ty := .U64) s'.offset + w.address.val = s'.addr.val + w.offset.val ∧
    UScalar.val (ty := .U64) s'.offset + s'.size.val ≤ c'.offset.val
  /-- The file image ends before zero-filled memory. -/
  filled : zero s = true → overlay s = false → c'.offset.val + w.address.val ≤ s'.addr.val + w.offset.val
  still : zero s = true → c'.offset = c.offset
  /-- A section after a RELRO run starts on a new page, apart from the header of a lazy GOT. -/
  leaves : overlay s = false → w.relro = true → (rules.relro && traits.relro) = false →
    ∃ n ≤ s'.size.val, (n = 0 ∨ traits.lazy = true ∧ n = rules.lazy.val) ∧
      Mir.up c.address.val rules.pages.relro.val ≤ s'.addr.val + n
  runs : overlay s = false → 0 < s.size.val → (rules.relro && traits.relro) = true → w'.relro = true
  keeps : w.relro = true → w'.relro = true ∨ Mir.up c.address.val rules.pages.relro.val ≤ c'.address.val
  starts : (w.relro = true → c.relro_start ≠ none) → Began (fun x => x = s' ∧ Guarded rules traits) w' c c'
  /-- The next section can start where this one ends, and RELRO goes on only if it protects this one. -/
  ends : overlay s = false → c'.address.val = s'.addr.val + s'.size.val ∧
    (0 < s'.size.val → w'.relro = (rules.relro && traits.relro))
  /-- Sections do not go further than they have to. -/
  reach : c'.address.val ≤ Mir.up (c.address.val + if overlay s = true then 0 else toll rules traits w.relro) s.align.val +
    (if overlay s = true then 0 else s'.size.val)
  wide : s'.size.val ≤ s.size.val + (if bss = true then rules.word.val else 0)
  goes_on : w'.relro = true → (rules.relro && traits.relro) = true ∧ lives s' ∨ w.relro = true ∧ (overlay s = true ∨ (rules.relro && traits.relro) = true)
  /-- `.tbss` sections follow each other from a cursor of their own. -/
  hangs : (overlay s = false → w'.tbss = w.tbss) ∧ (overlay s = true → w'.tbss.map UScalar.val = some (s'.addr.val + s'.size.val) ∧
    s'.addr.val = Mir.up ((w.tbss.map UScalar.val).getD c.address.val) s.align.val)
  /-- This needs one run of sections that RELRO protects, and no lazy GOT among them. -/
  stops : (w.relro = true → c.relro_start ≠ none) → Ending rules w.relro c →
    ((rules.relro && traits.relro) = true → bss = false ∧ (traits.lazy = true → rules.lazy.val = 0)) →
    (c.relro_start ≠ none → w.relro = false → lives s → (rules.relro && traits.relro) = false) → Stopped rules traits s s' w w' c c'

theorem began (over relro prev near : Bool) (from_ next : Option Std.U64) (size addr : Std.U64) (run : prev = true → from_ ≠ none)
    (is : next.map UScalar.val = if over = true then from_.map UScalar.val else
      if Mir.extend (Mir.nextRun relro (size.val != 0) prev) from_.isNone near = true then some ((from_.map UScalar.val).getD addr.val)
      else from_.map UScalar.val) :
    (∀ a, from_ = some a → next = some a) ∧
      (from_ = none → ∀ a, next = some a → over = false ∧ 0 < size.val ∧ a = addr ∧ relro = true) ∧
      ((if over = true then prev else Mir.nextRun relro (size.val != 0) prev) = true → next ≠ none) := by
  have one (a b : Std.U64) (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h
  cases from_ with
  | some b =>
    have to_ : next = some b := by
      cases next with
      | none => split at is <;> [skip; split at is] <;> simp at is
      | some a => split at is <;> [skip; split at is] <;> simp at is <;> rw [one _ _ is]
    subst to_
    exact ⟨fun _ h => h,by simp,by simp⟩
  | none =>
    have off : prev = false := by
      cases prev
      · rfl
      · exact absurd rfl (run rfl)
    subst off
    refine ⟨by simp,fun _ a h => ?_,?_⟩
    · subst h
      cases over <;> cases relro <;> by_cases z : size.val = 0 <;> simp [Mir.extend,Mir.nextRun,z] at is ⊢
      exact ⟨by omega,one _ _ is⟩
    · rintro h rfl
      cases over <;> cases relro <;> by_cases z : size.val = 0 <;> simp [Mir.extend,Mir.nextRun,z] at is h

theorem up_up {x p : Nat} (h : 0 < p) : Mir.up (Mir.up x p) p = Mir.up x p :=
  Nat.le_antisymm ((aligned _ p h).2.2 _ le_rfl (aligned x p h).2.1) (aligned _ p h).1

theorem up_mono {x y p : Nat} (h : 0 < p) (le : x ≤ y) : Mir.up x p ≤ Mir.up y p :=
  (aligned x p h).2.2 _ (le_trans le (aligned y p h).1) (aligned y p h).2.1

/-- What `place_label` does to the end of the range, for a section with memory in the image. -/
theorem ended {c : Config} {s : State} {x : Place.Input} (ok : checked c s x) (tls : ¬x.tb = true)
    (free : extra c s x = 0) (before : s.prev = true → s.first ≠ none)
    (from_ : s.first ≠ none → if s.prev = true then s.stop = s.v else Mir.up s.stop c.page ≤ s.v)
    (once : s.first ≠ none → s.prev = false → x.size ≠ 0 → x.relro = false) :
    (if grows c s x then some (s.first.getD (addr c s x)) else s.first) ≠ none →
      (if run s x = true then (if grows c s x then addr c s x + x.size else stopped c s x) = addr c s x + x.size
        else Mir.up (if grows c s x then addr c s x + x.size else stopped c s x) c.page ≤ addr c s x) ∧
      (s.first ≠ none → s.stop ≤ (if grows c s x then addr c s x + x.size else stopped c s x) ∧
        (s.prev = false → (if grows c s x then addr c s x + x.size else stopped c s x) = s.stop)) ∧
      (x.relro = true → x.size ≠ 0 → (if grows c s x then addr c s x + x.size else stopped c s x) = addr c s x + x.size) := by
  have after := startsAfter ok (Bool.eq_false_iff.mpr tls)
  have page : 0 < c.page := by simp only [checked,Bool.and_eq_true] at ok; exact valid_pos ok.1.1.1.2
  have low := (firstAligned ok).1
  rw [ite_eq_right tls] at low
  have lift_ := (aligned s.v c.page page).1
  have again := up_up (x := s.v) page
  clear ok
  generalize addr c s x = a at *
  have live : (x.live = true) = (x.size ≠ 0) := by simp [Place.Input.live]
  cases first : s.first <;> cases prev : s.prev <;> cases relro : x.relro <;> by_cases z : x.size = 0 <;>
    simp_all [grows,stopped,initial,run,Place.Input.live,Mir.extend,Mir.nextRun,Mir.exitRun,Mir.contiguous] <;>
    omega

/-- The header of a lazy GOT ends on a boundary. -/
theorem boundary {a n align page : Nat} (ha : valid align) (hp : valid page) (whole : n % align = 0) (stop : (a + n) % page = 0) :
    (Mir.up a align + n) % page = 0 := by
  have up_ := aligned a align (valid_pos ha)
  by_cases le : align ≤ page
  · have : (a + n) % align = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (nests ha hp le) (Nat.dvd_of_mod_eq_zero stop))
    have on : a % align = 0 := by
      have := (Nat.dvd_add_iff_left (Nat.dvd_of_mod_eq_zero whole)).mpr (Nat.dvd_of_mod_eq_zero this)
      exact Nat.mod_eq_zero_of_dvd this
    rw [show Mir.up a align = a from Nat.le_antisymm (up_.2.2 _ le_rfl on) up_.1]
    exact stop
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (nests hp ha (by omega))
      (Nat.dvd_add (Nat.dvd_of_mod_eq_zero up_.2.1) (Nat.dvd_of_mod_eq_zero whole)))

theorem put (s : Section) (bss : Bool) (traits : plain.Traits) (w : plain.Within) (c : plain.Cursor) (rules : plain.Rules)
    (fit : Fit rules) (align : valid s.align.val) (line : Line w c) (real : traits.lazy = true → zero s = false) :
    ∃ r s' w' c', plain.place s bss traits w c rules = ok (r,s',w',c') ∧
      (r = .Ok () → Put rules bss traits s s' w w' c c') := by
  obtain ⟨n,taken,nv⟩ : ∃ n, (if traits.lazy = true then plain.lazy_header s rules.lazy else ok 0#u64) = ok n ∧
      (n.val = 0 ∨ traits.lazy = true ∧ n = rules.lazy ∧ n.val ≤ s.size.val ∧ n.val % s.align.val = 0) := by
    cases traits.lazy
    · exact ⟨_,rfl,.inl rfl⟩
    · obtain ⟨r,run,is⟩ := header s rules.lazy align
      refine ⟨r,run,?_⟩
      rcases is with rfl|⟨rfl,b,d⟩
      · exact .inl rfl
      · exact .inr ⟨rfl,rfl,b,d⟩
  have own : (if rules.relro = true then ok (traits,traits.relro) else ok (traits,false) : Result (plain.Traits × Bool)) =
      ok (traits,rules.relro && traits.relro) := by cases rules.relro <;> rfl
  obtain ⟨r,w₁,c₁,reserve,spec⟩ := reserved n w c rules fit.relro
  simp only [plain.place,own,bind_ok,uncurry_apply_pair,taken,reserve]
  cases r with
  | none => exact ⟨.Err .DoesNotFit,s,w₁,c₁,by simp only [okNone,branchErr,residual,bind_ok],by simp⟩
  | some e =>
  obtain ⟨on,extends_⟩ := spec e rfl
  simp only [okSome,branchOk,bind_ok]
  obtain ⟨m,sized,mv⟩ : ∃ m, (if bss = true then do
        let size1 ← plain.whole_words s c₁.address rules.word
        ok (s,c₁,size1) else ok (s,c₁,some s.size) : Result (Section × plain.Cursor × Option Std.U64)) = ok (s,c₁,m) ∧
      ∀ k, m = some k → s.size.val ≤ k.val ∧ (bss = false → k = s.size) ∧ k.val ≤ s.size.val + (if bss = true then rules.word.val else 0) := by
    cases bss
    · exact ⟨_,rfl,by rintro _ ⟨⟩; exact ⟨le_rfl,fun _ => rfl,by simp⟩⟩
    · obtain ⟨m,run,is⟩ := words s c₁.address rules.word align fit.word
      exact ⟨m,by simp only [ite_true,run,bind_ok],fun k e => ⟨(is k e).1,by simp,by simpa using (is k e).2⟩⟩
  simp only [sized,bind_ok,uncurry_apply_pair]
  cases m with
  | none => exact ⟨.Err .DoesNotFit,s,w₁,c₁,by simp only [okNone,branchErr,residual,bind_ok],by simp⟩
  | some k =>
  obtain ⟨grown,exact_,most⟩ := mv k rfl
  simp only [okSome,branchOk,bind_ok]
  generalize step : (Step.mk { s with size := k } bald_args_elf.Magic.Normal rules.pages.relro (rules.relro && traits.relro)
    w₁.address w₁.offset c₁.address c₁.offset c₁.relro_start c₁.relro_end w₁.relro w₁.wrote w₁.tbss) = g
  obtain ⟨o,t,ran,out⟩ := placed_exactly g false (by rw [← step]; exact fit.relro)
  simp only [ran,bind_ok,uncurry_apply_pair]
  by_cases yes : checked (config g) (cursors g) (input g false) = true
  swap
  · rw [ite_eq_right yes] at out
    obtain ⟨rfl,rfl⟩ := out
    simp only [okNone,branchErr,residual,bind_ok]
    exact ⟨.Err .DoesNotFit,_,_,_,rfl,by simp⟩
  rw [ite_eq_left yes] at out
  obtain ⟨rfl,next,spot,sect,-,-,-⟩ := out
  have wa : w₁.address = w.address := by rw [on.same.1]
  have wo : w₁.offset = w.offset := by rw [on.same.1]
  have coherent : Coherent (config g) (cursors g) := by
    have := on.moved
    have := line
    subst step
    refine ⟨?_,?_,limit c₁.address,limit c₁.offset⟩ <;> simp only [config,cursors,wa,wo] <;> unfold Line at line <;> omega
  have bits : (input g false).tb = overlay s ∧ (input g false).nobits = zero s := by
    subst step
    exact ⟨tls_both _ _,rfl⟩
  have free : extra (config g) (cursors g) (input g false) = 0 := by
    subst step; simp [extra,Mir.gap,config,unpaged]
  obtain ⟨safeAlign,-,safeEnd,safeStart,-,safeFile⟩ := placed coherent yes
  obtain ⟨afterLine,⟨mv',mf'⟩,endV,endF⟩ := progress coherent yes
  have leave := protection (c := config g) (s := cursors g) (x := input g false) yes
  have va : t.section.addr.val = _ := congrArg Row.v spot
  have fa : UScalar.val (ty := .U64) t.section.offset = _ := congrArg Row.f spot
  have kept : zero s = true → t.offset.val = c₁.offset.val := fun z => by
    have f := congrArg State.f next
    simp only [advanceState,bits.1,bits.2,z,ite_true] at f
    subst step
    cases h : overlay s <;> simpa [h,Mir.restore,input,cursors] using f
  have holds_ : t.previous_relro = if overlay s = true then w₁.relro else
      Mir.nextRun (rules.relro && traits.relro) (k.val != 0) w₁.relro := by
    have f := congrArg State.prev next
    simp only [advanceState,bits.1] at f
    subst step
    cases h : overlay s <;> simpa [h,Mir.restore,input,cursors,run,Place.Input.live] using f
  have still_ : overlay s = true → t.address.val = c₁.address.val := fun h => by
    have f := congrArg State.v next
    rw [advance_tls rfl (bits.1.trans h)] at f
    subst step
    exact f
  -- The address is no higher than it has to be.
  have near : overlay s = false → t.section.addr.val ≤ Mir.up (c.address.val + toll rules traits w.relro) s.align.val := by
    intro own
    rw [va]
    show addr (config g) (cursors g) (input g false) ≤ _
    have page := valid_pos fit.relro
    have tls : (input g false).tb = false := by rw [bits.1,own]
    unfold addr
    rw [tls]
    have al : (input g false).align = s.align.val := by subst step; rfl
    rw [al]
    refine up_mono (valid_pos align) ?_
    simp only [Bool.false_eq_true,ite_false]
    unfold initial toll
    rw [free]
    have cv : (cursors g).v = c₁.address.val := by subst step; rfl
    have cp : (cursors g).prev = w₁.relro := by subst step; rfl
    have pg : (config g).page = rules.pages.relro.val := by subst step; rfl
    have ru : run (cursors g) (input g false) = Mir.nextRun (rules.relro && traits.relro) (k.val != 0) w₁.relro := by
      subst step; simp [cursors,run,input,Place.Input.live]
    rw [cv,cp,pg,ru,Nat.add_zero]
    by_cases z : n.val = 0
    · obtain ⟨rfl,rfl⟩ := on.idle z
      have top := (skew_min c₁.address.val 0 rules.pages.relro.val page).2.2.1
      cases rules.relro && traits.relro <;> cases w₁.relro <;> cases (k.val != 0) <;> cases traits.lazy <;>
        simp [Mir.exitRun,Mir.nextRun] <;> unfold Mir.up <;> omega
    · obtain ⟨off,stop⟩ := on.boundary z
      have eager : traits.lazy = true := by
        rcases nv with a|⟨a,-⟩
        · exact absurd a z
        · exact a
      have top := (skew_min (c.address.val + n.val) 0 rules.pages.relro.val page).2.2.1
      have pays : (if traits.lazy = true ∨ w.relro = true ∧ (rules.relro && traits.relro) = false then rules.pages.relro.val else 0) =
          rules.pages.relro.val := ite_eq_left (.inl eager)
      rw [off,pays]
      simp only [Mir.exitRun,Bool.false_eq_true,ite_false]
      unfold Mir.up at stop; omega
  have first_ : (t.relro_start.map UScalar.val) = if overlay s = true then c₁.relro_start.map UScalar.val else
      if grows (config g) (cursors g) (input g false) = true then some ((c₁.relro_start.map UScalar.val).getD t.section.addr.val)
      else c₁.relro_start.map UScalar.val := by
    have f : t.relro_start.map UScalar.val = _ := congrArg State.first next
    have from_ : (cursors g).first = c₁.relro_start.map UScalar.val := by subst step; rfl
    rw [f]
    cases h : overlay s with
    | true => rw [advance_tls rfl (bits.1.trans h),← from_]; rfl
    | false => rw [advance_run rfl (by rw [bits.1,h]; simp),va,← from_]; rfl
  have grown_ : grows (config g) (cursors g) (input g false) =
      Mir.extend (Mir.nextRun (rules.relro && traits.relro) (k.val != 0) w₁.relro) c₁.relro_start.isNone
        (Mir.contiguous (stopped (config g) (cursors g) (input g false) == initial (config g) (cursors g) (input g false)) w₁.relro
          (decide ((config g).base ≤ stopped (config g) (cursors g) (input g false)))) := by
    unfold grows
    subst step
    simp [cursors,run,input,Place.Input.live]
  have start_ : (w.relro = true → c.relro_start ≠ none) → (∀ a, c.relro_start = some a → t.relro_start = some a) ∧
      (c.relro_start = none → ∀ a, t.relro_start = some a → overlay s = false ∧ 0 < k.val ∧ a = t.section.addr ∧
        (rules.relro && traits.relro) = true) ∧
      (t.previous_relro = true → t.relro_start ≠ none) := by
    intro before
    have same₁ : c₁.relro_start = c.relro_start := by rw [on.same.2]
    have run₁ : w₁.relro = true → c.relro_start ≠ none := fun h => before (on.runs h)
    rw [same₁] at first_ grown_
    rw [holds_]
    rw [grown_] at first_
    exact began _ _ _ _ _ _ k _ run₁ first_
  have edge : overlay s = false → (w₁.relro = true → c₁.relro_start ≠ none) → Ending rules w₁.relro c₁ →
      (c₁.relro_start ≠ none → w₁.relro = false → k.val ≠ 0 → (rules.relro && traits.relro) = false) →
      (t.relro_start ≠ none →
        (if t.previous_relro = true then t.relro_end.val = t.address.val
          else Mir.up t.relro_end.val rules.pages.relro.val ≤ t.section.addr.val) ∧
        (c₁.relro_start ≠ none → c₁.relro_end.val ≤ t.relro_end.val ∧ (w₁.relro = false → t.relro_end.val = c₁.relro_end.val)) ∧
        ((rules.relro && traits.relro) = true → k.val ≠ 0 → t.relro_end.val = t.address.val)) := by
    intro own before from_ once
    have tls : ¬(input g false).tb = true := by rw [bits.1,own]; simp
    have some_ (o : Option Std.U64) : o.map UScalar.val ≠ none ↔ o ≠ none := by cases o <;> simp
    have m := ended yes tls free (by subst step; intro h; exact (some_ _).mpr (before h))
      (by subst step; intro h; have := from_ ((some_ _).mp h); revert this; simp only [cursors,config]
          cases w₁.relro
          · simp
          · simpa using fun e => congrArg UScalar.val e) (by subst step; exact fun h => once ((some_ _).mp h))
    rw [advance_run rfl tls] at next
    have f₁ := congrArg State.first next
    have f₂ := congrArg State.stop next
    have f₃ := congrArg State.prev next
    have f₄ := congrArg State.v next
    simp only at f₁ f₂ f₃ f₄
    have va : t.section.addr.val = addr (config g) (cursors g) (input g false) := va
    rw [← f₁,← f₂,← f₃,← f₄,← va] at m
    intro h
    have := m ((some_ _).mpr h)
    subst step
    exact ⟨this.1,fun h => this.2.1 ((some_ _).mpr h),this.2.2⟩
  have place_ : overlay s = false → w₁.relro = false → t.section.addr.val = Mir.up c₁.address.val s.align.val := by
    intro own off
    have tls : ¬(input g false).tb = true := by rw [bits.1,own]; simp
    have va : t.section.addr.val = addr (config g) (cursors g) (input g false) := va
    rw [va,addr,ite_eq_right tls,initial,free]
    subst step
    simp [cursors,input,Mir.exitRun,off]
  have flat_ : overlay s = true → t.relro_start = c₁.relro_start ∧ t.relro_end = c₁.relro_end ∧ t.address = c₁.address := by
    intro over
    rw [advance_tls rfl (bits.1.trans over)] at next
    have f₁ := congrArg State.first next
    have f₂ := congrArg State.stop next
    have f₃ := congrArg State.v next
    subst step
    exact ⟨Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) f₁,UScalar.eq_of_val_eq f₂,UScalar.eq_of_val_eq f₃⟩
  clear first_ grown_
  have hung : t.tbss_cursor.map UScalar.val = if overlay s = true then some (t.section.addr.val + k.val) else w₁.tbss.map UScalar.val := by
    have f : t.tbss_cursor.map UScalar.val = _ := congrArg State.tls next
    have from_ : (cursors g).tls = w₁.tbss.map UScalar.val := by subst step; rfl
    have sz : (input g false).size = k.val := by subst step; rfl
    rw [f,← from_,va]
    simp only [advanceState,bits.1]
    cases h : overlay s <;> simp [Mir.restore,sz,show (input g false).removed = false from by subst step; rfl,row]
  have hold_ : overlay s = true → t.section.addr.val = Mir.up ((w₁.tbss.map UScalar.val).getD c₁.address.val) s.align.val := by
    intro own
    rw [va]
    show addr (config g) (cursors g) (input g false) = _
    unfold addr
    rw [bits.1,own,free]
    subst step
    simp [cursors,input]
  rw [← next] at afterLine mv' mf' endV endF
  rw [free] at leave
  have same : t.section = { s with size := k, addr := t.section.addr, lma := t.section.lma, offset := t.section.offset } := by
    subst step; exact sect
  rw [bits.1] at safeStart endV leave
  rw [bits.2] at safeFile endF
  subst step
  simp only [row,config,cursors,input,wa,wo,Nat.add_zero] at *
  rw [← va] at safeAlign safeEnd safeStart safeFile endV leave
  rw [← fa] at safeFile endF
  clear va fa next spot sect yes ran
  have flat : overlay t.section = overlay s := by rw [same]; rfl
  obtain ⟨p,go,far⟩ := past t.section t.address (by rw [same]; exact align)
  rw [flat] at far
  simp only [okSome,branchOk,bind_ok,go]
  cases p with
  | none =>
    simp only [okNone,branchErr,residual,bind_ok]
    exact ⟨.Err .DoesNotFit,_,_,_,rfl,by simp⟩
  | some v =>
  obtain ⟨beyond,still,over⟩ := far v rfl
  simp only [okSome,branchOk,bind_ok]
  obtain ⟨q,guarded,qv⟩ : ∃ q, (if t.previous_relro = true then if t.relro_end = t.address then ok v else ok t.relro_end
      else ok t.relro_end : Result Std.U64) = ok q ∧ q = if t.previous_relro = true ∧ t.relro_end = t.address then v else t.relro_end := by
    by_cases a : t.previous_relro = true <;> by_cases b : t.relro_end = t.address <;> simp [a,b]
  have small : n.val ≤ k.val := by rcases nv with z|⟨-,-,le,-⟩ <;> omega
  obtain ⟨h,add,wrap,hv⟩ := Straight.plus64 t.section.addr n (by have := safeEnd; unfold bound at this; rw [Std.U64.max_eq]; omega)
  simp only [guarded,bind_ok,add,wrap,lift]
  have result (start : Option Std.U64) (stop : Std.U64) (ranges : (w.relro = true → c.relro_start ≠ none) →
      (∀ a, c.relro_start = some a → start = some a) ∧
        (c.relro_start = none → ∀ a, start = some a → overlay s = false ∧ 0 < k.val ∧ a = t.section.addr ∧
          Guarded rules traits) ∧
        (t.previous_relro = true → start ≠ none))
      (stops : (w.relro = true → c.relro_start ≠ none) → Ending rules w.relro c →
        ((rules.relro && traits.relro) = true → bss = false ∧ (traits.lazy = true → rules.lazy.val = 0)) →
        (c.relro_start ≠ none → w.relro = false → lives s → (rules.relro && traits.relro) = false) →
        Stopped rules traits s t.section w
          { address := w.address, offset := w.offset, relro := t.previous_relro, wrote := t.wrote_writable, tbss := t.tbss_cursor }
          c { address := v, offset := t.offset, relro_start := start, relro_end := stop }) :
      Put rules bss traits s t.section w
        { address := w.address, offset := w.offset, relro := t.previous_relro, wrote := t.wrote_writable, tbss := t.tbss_cursor }
        c { address := v, offset := t.offset, relro_start := start, relro_end := stop } := by
    have size : t.section.size = k := by rw [same]
    have moved := on.moved
    have page := valid_pos fit.relro
    obtain ⟨low,line',-,-⟩ := afterLine
    obtain ⟨low₁,line₁,-,-⟩ := coherent
    simp only at low line' low₁ line₁
    have lower : (n.val = 0 ∨ traits.lazy = true ∧ n = rules.lazy) := by
      rcases nv with z|⟨a,b,-⟩
      · exact .inl z
      · exact .inr ⟨a,b⟩
    refine ⟨?_,?_,?_,⟨rfl,rfl,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,stops⟩ <;> try simp only [size]
    · exact same
    · exact ⟨grown,exact_⟩
    · exact ⟨safeAlign,safeEnd⟩
    · exact ⟨le_trans low beyond,by dsimp only; omega⟩
    · exact ⟨by omega,by omega⟩
    · exact fun own => ⟨le_trans moved.1 (safeStart own),by rw [← endV trivial own]; exact beyond⟩
    · intro z
      have a := safeFile z
      have b := endF trivial z
      exact ⟨by omega,a.2.2,by omega⟩
    · intro z own
      have a := safeStart own
      have b := kept z
      omega
    · intro z
      have : n.val = 0 := by
        rcases nv with a|⟨a,-⟩
        · exact a
        · rw [real a] at z; cases z
      obtain ⟨-,rfl⟩ := on.idle this
      exact UScalar.eq_of_val_eq (kept z)
    · intro own run no
      refine ⟨n.val,small,lower.imp id (fun x => ⟨x.1,by rw [x.2]⟩),?_⟩
      by_cases z : n.val = 0
      · obtain ⟨rfl,rfl⟩ := on.idle z
        rw [z]
        exact leave own run no
      · have b := (on.boundary z).2
        have a := safeStart own
        have := up_mono page (show c.address.val ≤ c.address.val + n.val by omega)
        omega
    · intro own live is
      simp only [holds_,own,is,Mir.nextRun,Bool.false_eq_true,ite_false,ite_true]
      have : (k.val != 0) = true := by simp only [bne_iff_ne]; omega
      rw [this]; rfl
    · intro run
      by_cases z : n.val = 0
      · obtain ⟨rfl,rfl⟩ := on.idle z
        cases own : overlay s with
        | true => exact .inl (by simp only [holds_,own,ite_true,run])
        | false =>
          cases is : (rules.relro && traits.relro) with
          | true => exact .inl (by simp only [holds_,own,is,run,Mir.nextRun,Bool.false_eq_true,ite_false,ite_true]; split <;> rfl)
          | false =>
            have a := leave own run is
            have b := endV trivial own
            exact .inr (by omega)
      · have own : overlay s = false := by
          rcases nv with a|⟨a,-⟩
          · exact absurd a z
          · simp [overlay,real a]
        have b := (on.boundary z).2
        have a := safeStart own
        have d := endV trivial own
        have := up_mono page (show c.address.val ≤ c.address.val + n.val by omega)
        exact .inr (by omega)
    · intro before
      obtain ⟨a,b,d⟩ := ranges before
      exact ⟨a,fun x y z => ⟨_,⟨rfl,(b x y z).2.2.2⟩,by
        obtain ⟨u,v,-⟩ := b x y z
        exact ⟨by rw [flat]; exact u,by rw [size]; exact v⟩,(b x y z).2.2.1⟩,d⟩
    · intro own
      refine ⟨by rw [still own]; exact endV trivial own,fun live => ?_⟩
      have : (k.val != 0) = true := by simp only [bne_iff_ne]; omega
      simp only [holds_,own,this,Mir.nextRun,Bool.false_eq_true,ite_false,ite_true]
      cases rules.relro && traits.relro <;> rfl
    · cases own : overlay s with
      | false =>
        have a := near own
        have b := endV trivial own
        rw [still own]
        simp only [Bool.false_eq_true,ite_false]
        omega
      | true =>
        have z : n.val = 0 := by
          rcases nv with a|⟨a,-⟩
          · exact a
          · have := real a; simp [overlay,this] at own
        obtain ⟨rfl,rfl⟩ := on.idle z
        rw [over own,still_ own,same]
        simp only [ite_true,Nat.add_zero]
        exact le_rfl
    · exact most
    · intro h
      simp only [holds_] at h
      cases own : overlay s with
      | true =>
        simp only [own,ite_true] at h
        exact .inr ⟨on.runs h,.inl rfl⟩
      | false =>
        simp only [own,Bool.false_eq_true,ite_false,Mir.nextRun] at h
        cases is : (rules.relro && traits.relro) with
        | false => simp [is] at h
        | true =>
          by_cases z : k.val = 0
          · simp only [is,z,ite_true] at h
            exact .inr ⟨on.runs (by simpa using h),.inr rfl⟩
          · exact .inl ⟨rfl,by rw [lives,flat,size]; exact ⟨own,by omega⟩⟩
    · have keep : w₁.tbss = w.tbss := by rw [on.same.1]
      constructor
      · intro own
        rw [own,keep] at hung
        exact Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) (by simpa using hung)
      · intro own
        have z : n.val = 0 := by
          rcases nv with a|⟨a,-⟩
          · exact a
          · have := real a; simp [overlay,this] at own
        obtain ⟨rfl,rfl⟩ := on.idle z
        exact ⟨by simpa [own] using hung,hold_ own⟩
  have over_ (own : overlay s = true) : n.val = 0 ∧ t.previous_relro = w₁.relro := by
    refine ⟨?_,by rw [holds_,own]; rfl⟩
    rcases nv with z|⟨a,-⟩
    · exact z
    · simp [overlay,real a] at own
  have idle (z : n.val = 0) := on.idle z
  have page := valid_pos fit.relro
  have size : t.section.size = k := by rw [same]
  cases e
  · refine ⟨_,_,_,_,rfl,fun _ => result _ _ (fun before =>
      ⟨(start_ before).1,fun x y z => by obtain ⟨a,b,d,e⟩ := (start_ before).2.1 x y z; exact ⟨a,b,d,.inl e⟩,(start_ before).2.2⟩)
      fun before from_ alone once => ?_⟩
    cases own : overlay s with
    | true =>
      obtain ⟨z,pr⟩ := over_ own
      obtain ⟨rfl,rfl⟩ := idle z
      obtain ⟨f₁,f₂,f₃⟩ := flat_ own
      rw [f₂,f₃,pr] at qv
      rw [f₃] at beyond
      refine ⟨?_,?_,fun live => absurd live.1 (by simp [own]),fun a b => (by simp only at b; rw [pr,a] at b; cases b),fun a b => ?_,fun a => (by rw [own] at a; cases a),
        fun n a e => by have := ((start_ before).2.1 n a e).1; rw [own] at this; cases this⟩
      · intro h
        have := from_ (by rw [← f₁]; exact h)
        simp only [pr]
        cases run : w₁.relro with
        | true => rw [run] at this; simp only [ite_true] at this ⊢; rw [qv,ite_eq_left ⟨run,this⟩]
        | false =>
          rw [run] at this; simp only [Bool.false_eq_true,ite_false] at this ⊢
          rw [qv,ite_eq_right (by simp [run])]; exact le_trans this beyond
      · intro h
        have := from_ h
        refine ⟨?_,fun off => by simp only; rw [qv,ite_eq_right (by simp [off])]⟩
        simp only [qv]
        split
        · rename_i a; rw [a.2]; exact beyond
        · exact le_rfl
      · simp only at b; rw [pr,a] at b; cases b
    | false =>
      have is : v = t.address := still own
      have qe : q = t.relro_end := by
        rw [qv]; split
        · rename_i a; exact is.trans a.2.symm
        · rfl
      rw [qe,is]
      have ends_ := endV trivial own
      -- Without a header that extends the range, the cursor is where it was, or the range ended before.
      have back : Ending rules w₁.relro c₁ ∧ (c.relro_start ≠ none → w₁.relro = false → w.relro = false) := by
        by_cases z : n.val = 0
        · obtain ⟨rfl,rfl⟩ := idle z; exact ⟨from_,fun _ h => h⟩
        · have off := (on.boundary z).1
          have start₁ : c₁.relro_start = c.relro_start := by rw [on.same.2]
          have stop₁ : c₁.relro_end = c.relro_end := by rw [on.same.2]
          have far (h : c.relro_start ≠ none) : w.relro = false ∧ Mir.up c.relro_end.val rules.pages.relro.val ≤ c.address.val := by
            have := from_ h
            cases run : w.relro with
            | false => rw [run] at this; exact ⟨rfl,by simpa using this⟩
            | true =>
              rw [run] at this; simp only [ite_true] at this
              simp [z,run,this] at extends_
          refine ⟨fun h => ?_,fun h _ => (far h).1⟩
          rw [start₁] at h
          rw [off,stop₁]
          simp only [Bool.false_eq_true,ite_false]
          exact le_trans (far h).2 on.moved.1
      have start₁ : c₁.relro_start = c.relro_start := by rw [on.same.2]
      have stop₁ : c₁.relro_end = c.relro_end := by rw [on.same.2]
      have once₁ : c₁.relro_start ≠ none → w₁.relro = false → k.val ≠ 0 → (rules.relro && traits.relro) = false := by
        intro h off live
        cases is : rules.relro && traits.relro with
        | false => rfl
        | true =>
          rw [start₁] at h
          have := exact_ (alone is).1
          rw [← is]
          exact once h (back.2 h off) ⟨own,by rw [← this]; omega⟩
      have far := edge own (fun h => by rw [start₁]; exact before (on.runs h)) back.1 once₁
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · intro h
        have := (far h).1
        simp only at h ⊢
        split
        · rename_i run; rw [ite_eq_left run] at this; exact UScalar.eq_of_val_eq this
        · rename_i run; rw [ite_eq_right run] at this; omega
      · intro h
        have h₁ : c₁.relro_start ≠ none := by rw [start₁]; exact h
        have some_ : t.relro_start ≠ none := by
          cases a : c.relro_start with
          | none => exact absurd a h
          | some a' => rw [(start_ before).1 a' a]; simp
        have := (far some_).2.1 h₁
        rw [stop₁] at this
        refine ⟨this.1,fun off => UScalar.eq_of_val_eq (this.2 ?_)⟩
        cases run : w₁.relro with
        | false => rfl
        | true => rw [on.runs run] at off; cases off
      · intro live is
        have live' : 0 < k.val := by have := live.2; omega
        have run : t.previous_relro = true := by
          rw [holds_,own,is]; simp [Mir.nextRun]; omega
        have := (far ((start_ before).2.2 run)).2.2 is (by omega)
        simp only [size]; rw [this]; exact ends_
      · intro a b
        have off : w₁.relro = false := by
          cases run : w₁.relro with
          | false => rfl
          | true => rw [on.runs run] at a; cases a
        simp only at b
        rw [holds_,own,off] at b
        have both : (rules.relro && traits.relro) = true ∧ k.val ≠ 0 := by
          cases is : rules.relro && traits.relro <;> by_cases z : k.val = 0 <;> simp [Mir.nextRun,is,z] at b ⊢
        have := exact_ (alone both.1).1
        exact ⟨⟨own,by rw [← this]; omega⟩,both.1⟩
      · intro a b
        refine ⟨own,?_⟩
        cases is : rules.relro && traits.relro with
        | false => rfl
        | true =>
          have z : n.val = 0 := by
            rcases nv with z|⟨a,rfl,-⟩
            · exact z
            · exact (alone is).2 a
          obtain ⟨rfl,rfl⟩ := idle z
          simp only at b
          rw [holds_,own,is,a] at b
          simp [Mir.nextRun] at b
      · intro _ is h
        have := (far h).1
        rw [holds_,own,is] at this
        exact ⟨0,Nat.zero_le _,.inl rfl,by simpa [Mir.nextRun] using this⟩
      · intro none_ a e
        obtain ⟨-,live,rfl,is⟩ := (start_ before).2.1 none_ a e
        have run : t.previous_relro = true := by
          rw [holds_,own,is]; simp [Mir.nextRun]; omega
        have := (far ((start_ before).2.2 run)).2.2 is (by omega)
        simp only [this]; omega
  · have facts : n.val ≠ 0 ∧ (c.relro_start.isNone || w.relro && decide (c.relro_end = c.address)) = true := by
      have := extends_.symm
      rw [Bool.and_eq_true] at this
      exact ⟨by simpa using this.1,this.2⟩
    obtain ⟨some_,joins⟩ := facts
    have eager : traits.lazy = true := by
      rcases nv with z|⟨z,-⟩
      · exact absurd z some_
      · exact z
    have own : overlay s = false := by simp [overlay,real eager]
    refine ⟨_,_,_,_,rfl,fun _ => result _ _ (fun before => ?_) fun before from_ alone once => ?_⟩
    · obtain ⟨a,b,-⟩ := start_ before
      refine ⟨fun x h => by rw [a x h]; rfl,fun h x y => ⟨own,by omega,?_,.inr eager⟩,by simp⟩
      cases f : t.relro_start with
      | none => rw [f] at y; simpa [core.option.Option.unwrap_or] using y.symm
      | some z =>
        rw [f] at y
        have := (b h z f).2.2.1
        subst this
        simpa [core.option.Option.unwrap_or] using y.symm
    · have is : v = t.address := still own
      have ends_ := endV trivial own
      have start₁ : c₁.relro_start = c.relro_start := by rw [on.same.2]
      have stop₁ : c₁.relro_end = c.relro_end := by rw [on.same.2]
      have off := (on.boundary some_).1
      have not_ : (rules.relro && traits.relro) = false := by
        cases is : rules.relro && traits.relro with
        | false => rfl
        | true =>
          rcases nv with z|⟨-,rfl,-⟩
          · exact absurd z some_
          · exact absurd ((alone is).2 eager) some_
      have closed_ : t.previous_relro = false := by rw [holds_,own,not_]; rfl
      -- The range would be at the cursor, or it starts here.
      have spot_ : t.section.addr.val = Mir.up c₁.address.val s.align.val := by
        exact place_ own off
      have even : n.val % s.align.val = 0 := by
        rcases nv with z|⟨-,-,-,a⟩
        · exact absurd z some_
        · exact a
      have onto : Mir.up h.val rules.pages.relro.val = h.val := by
        have := boundary align fit.relro even (by rw [(on.boundary some_).2]; exact (aligned _ _ page).2.1 : (c₁.address.val + n.val) % rules.pages.relro.val = 0)
        rw [← spot_,← hv] at this
        exact Nat.le_antisymm ((aligned _ _ page).2.2 _ le_rfl this) (aligned _ _ page).1
      have a := safeStart own
      refine ⟨fun _ => ?_,fun h' => ?_,fun _ b => (by rw [not_] at b; cases b),fun _ b => (by simp only at b; rw [closed_] at b; cases b),fun _ _ => ⟨own,not_⟩,fun _ _ _ => ?_,fun h' x y => ?_⟩
      · simp only [closed_,Bool.false_eq_true,ite_false,onto,is]; omega
      · have := from_ h'
        have none_ : c.relro_start.isNone = false := by cases x : c.relro_start; exact absurd x h'; rfl
        rw [none_,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at joins
        refine ⟨?_,fun z => by rw [joins.1] at z; cases z⟩
        simp only [joins.2]
        have := on.moved.1; omega
      · exact ⟨n.val,by rw [size]; exact small,.inr ⟨eager,by
          rcases nv with z|⟨-,rfl,-⟩
          · exact absurd z some_
          · rfl⟩,by simp only [onto]; omega⟩
      · have : x = t.section.addr := by
          cases f : t.relro_start with
          | none => rw [f] at y; simpa [core.option.Option.unwrap_or] using y.symm
          | some z =>
            rw [f] at y
            have := ((start_ before).2.1 h' z f).2.2.1
            subst this
            simpa [core.option.Option.unwrap_or] using y.symm
        rw [this]; simp only; omega

#print axioms put

end LoadPlace
