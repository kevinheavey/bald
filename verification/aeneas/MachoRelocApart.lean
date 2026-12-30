import MachoRelocLookups
import MachoRelocStrings
import MachoRelocTable

/-! Where an offset from a symbol leads if that is another string. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocApart
open MachoTargets (Entry Object Sect type shared at_vec at_slice)
open MachoKnown MachoRelocLookups MachoRelocStrings
open MachoRelocSites (ok_inj)
set_option linter.unusedSimpArgs false

/-- How the reader leaves an object: its sections are cut in order, and the bytes of strings are in the file. -/
structure Cut (x : Object) : Prop where
  sorted : Sorted x
  many : x.sections.val.length ≤ U32.max
  small : ∀ s ∈ x.sections.val, s.size.val < 2^62
  held : ∀ s ∈ x.sections.val, s.flags.val % 256 = 2 → ∃ bytes, bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ bytes.val.length = s.size.val

/-- A piece of the object has a place in the output or none. -/
def Settled (C : RelocContext) (o : bald_macho_ids.ObjectId) (x : Object) : Prop := ∀ q : bald_macho_ids.InputSectionId, q.val < x.sections.val.length →
  bald_macho_core.MachoPlacements.get C.placements ⟨o,q⟩ = ok none ∨ ∃ b, MachoTargets.Went (targets C) o q b

/-- The symbol's offset can lead to other strings: it is defined here, and no other definition can take its place. On x86-64 it must be local. -/
def Counts (x : Object) (y : Entry) : Prop := type y = 7 ∧ ¬(shared y ∧ (MachoTargets.weak y ∨ x.cputype.val = 16777223))

/-- An address `t` of the object is in another string than the symbol with address `a` in piece `k`, and that string went to `b`. -/
def Leads (C : RelocContext) (o : bald_macho_ids.ObjectId) (x : Object) (k : bald_macho_ids.InputSectionId) (a t b : Nat) : Prop :=
  ∃ s bytes q p start, x.sections.val[k.val]? = some s ∧ s.flags.val % 256 = 2 ∧ bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧
    ¬Stays s bytes.val a t ∧ q ≠ k ∧ Holds x s t q.val ∧ x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q start ∧
    b = start+(t-p.addr.val)

private theorem goes_out {C : RelocContext} {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {b : Nat}
    (went : MachoTargets.Went (targets C) o q b) : ∃ u, bald_macho_reloc_target.section_out_addr C.out_secs C.placements o q = ok (some u) ∧ u.val = b := by
  obtain ⟨p,out,placed,inside,rfl,low⟩ := went
  replace placed : bald_macho_core.MachoPlacements.get C.placements ⟨o,q⟩ = ok (some p) := placed
  replace inside : C.out_secs.val[p.out_sec.val]? = some out := inside
  obtain ⟨u,run,wraps,vu⟩ := Straight.plus64 out.addr p.offset (by scalar_tac)
  rw [← MachoTargets.wide] at inside
  exact ⟨u,by simp [bald_macho_reloc_target.section_out_addr,bald_macho_ids.AtomId.new,placed,core.option.Try.branch,
    bald_macho_ids.OutputSectionId.index,at_slice inside,run,wraps,lift],vu⟩

private theorem went_one {T : bald_macho_reloc_target.RelocTargetContext} {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {a b : Nat}
    (one : MachoTargets.Went T o q a) (two : MachoTargets.Went T o q b) : a = b := by
  obtain ⟨p,out,placed,inside,rfl,_⟩ := one
  obtain ⟨p',out',placed',inside',rfl,_⟩ := two
  rw [placed] at placed'
  cases Option.some.inj (ok_inj placed')
  rw [inside] at inside'
  cases Option.some.inj inside'
  rfl

/-- **The symbols whose offsets can lead to other strings**, with their pieces. -/
theorem string_is {T : bald_macho_reloc_target.RelocTargetContext} {o : bald_macho_ids.ObjectId} {x : Object} {i : Std.U32} {y : Entry} (row : Row T o x i y) :
    ∃ r, bald_macho_reloc_target.liveness.string_symbol x i = ok r ∧ ∀ (k : bald_macho_ids.InputSectionId) (v : Std.U64), r = some (k,v) ↔
      Counts x y ∧ x.sym_sect.val[i.val]? = some k ∧ (∃ s, x.sections.val[k.val]? = some s ∧ s.flags.val % 256 = 2) ∧ v = y.n_value := by
  obtain ⟨object,entry,_,here⟩ := row
  obtain ⟨def_,defined,hdef⟩ := MachoTargets.defined_is y
  obtain ⟨e,ext,he⟩ := MachoTargets.shared_is y
  obtain ⟨w,weak,hw⟩ := MachoTargets.weak_is y
  have x86 : x.cputype = bald_macho_types.CPU_TYPE_X86_64 ↔ x.cputype.val = 16777223 := by
    rw [IScalar.eq_equiv,bald_macho_types.CPU_TYPE_X86_64]; rfl
  have continue_ {A : Type} (y : A) : core.option.Try.branch (some y) = ok (.Continue y) := rfl
  have got {A : Type} (l : alloc.vec.Vec A) (n : Std.U32) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice A) (alloc.vec.Vec.deref l)
      (UScalar.cast .Usize n) = ok l.val[n.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,MachoTargets.wide,
      show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref]]
  by_cases counts : Counts x y
  swap
  · refine ⟨none,?_,by simp [counts]⟩
    simp only [bald_macho_reloc_target.liveness.string_symbol,bald_macho_ids.SymbolId.index,bind_ok,got,entry,continue_,defined,ext,weak]
    unfold Counts at counts
    rw [← hdef,← he,← hw,← x86] at counts
    cases def_ <;> cases e <;> cases w <;> simp_all
  obtain ⟨k,s,own,⟨x',object'',sect⟩,_⟩ := here counts.1
  cases Option.some.inj (object.symm.trans object'')
  obtain ⟨u,typed,vu⟩ := MachoTargets.type_is s
  have gates : def_ = true ∧ (e = false ∨ w = false ∧ ¬x.cputype = bald_macho_types.CPU_TYPE_X86_64) := by
    unfold Counts at counts
    rw [← hdef,← he,← hw,← x86] at counts
    cases e <;> cases w <;> simp_all
  have test : (u != bald_macho_types.S_CSTRING_LITERALS) = !decide (s.flags.val % 256 = 2) := by
    rw [← vu,bald_macho_types.S_CSTRING_LITERALS]
    by_cases h : u = 2#u32
    · subst h; decide
    · have : ¬u.val = 2 := fun e => h (UScalar.eq_of_val_eq e)
      simp [h,this]
  refine ⟨if s.flags.val % 256 = 2 then some (k,y.n_value) else none,?_,fun k' v => ?_⟩
  · simp only [bald_macho_reloc_target.liveness.string_symbol,bald_macho_ids.SymbolId.index,bind_ok,got,entry,continue_,defined,ext,weak,
      bald_macho_ids.InputSectionId.index,own,sect,typed,test,gates.1,ite_true]
    rcases gates.2 with rfl | ⟨rfl,arch⟩
    · by_cases strings : s.flags.val % 256 = 2 <;> simp [strings]
    · by_cases strings : s.flags.val % 256 = 2 <;> cases e <;> simp [strings,arch]
  · constructor
    · intro is
      split at is <;> rename_i strings
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj is)
        exact ⟨counts,own,⟨s,sect,strings⟩,rfl⟩
      · cases is
    · rintro ⟨_,own',⟨s',sect',strings⟩,rfl⟩
      cases Option.some.inj (own.symm.trans own')
      cases Option.some.inj (sect.symm.trans sect')
      rw [ite_eq_left strings]

/-- Where a place of a string went. -/
theorem piece_is {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : Object} (object : C.objects.val[o.val]? = some x) (settled : Settled C o x)
    {q : bald_macho_ids.InputSectionId} {p : Sect} (at_ : x.sections.val[q.val]? = some p) {t : Std.U64} (low : p.addr.val ≤ t.val)
    (high : t.val ≤ p.addr.val+p.size.val) (small : p.size.val < 2^62) :
    ∃ r, RelocContext.piece_addr C o q t = ok r ∧ ∀ v, r = some v ↔ ∃ b, MachoTargets.Went (targets C) o q b ∧ v.val = b+(t.val-p.addr.val) := by
  have object' := object
  have at' := at_
  rw [← MachoTargets.wide] at object' at'
  rcases settled q (List.getElem?_eq_some_iff.mp at_).1 with none_ | ⟨b,went⟩
  · refine ⟨none,?_,fun v => ⟨nofun,?_⟩⟩
    · simp [RelocContext.piece_addr,bald_macho_reloc_target.section_out_addr,bald_macho_ids.AtomId.new,none_,core.option.Try.branch,
        core.option.FromResidual.from_residual]
    · rintro ⟨b,⟨_,_,placed,_⟩,_⟩
      exact absurd (ok_inj (none_.symm.trans placed)) nofun
  · obtain ⟨u,out,vu⟩ := goes_out went
    have below : b < 2^62 := by obtain ⟨_,_,_,_,_,h⟩ := went; exact h
    obtain ⟨d,sub,sub',vd⟩ := Straight.minus64 t p.addr low
    obtain ⟨v,add,add',vv⟩ := Straight.plus64 u d (by scalar_tac)
    refine ⟨some v,?_,fun v' => ⟨?_,?_⟩⟩
    · simp only [RelocContext.piece_addr,out,bind_ok,core.option.Try.branch,bald_macho_ids.ObjectId.index,at_slice object',
        bald_macho_ids.InputSectionId.index,at_vec at',sub,sub',add,add',lift]
    · rintro ⟨⟩; exact ⟨b,went,by omega⟩
    · rintro ⟨b',went',is⟩
      cases went_one went went'
      exact congrArg some (UScalar.eq_of_val_eq (by omega))

/-- **An offset from a symbol.** Bald takes it to another string exactly if it leads there. -/
theorem plus_is {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : Object} {i : Std.U32} {y : Entry} (row : Row (targets C) o x i y)
    (cut : Cut x) (settled : Settled C o x) (a : Std.I64) :
    ∃ u, RelocContext.symbol_plus C o (some i) a = ok u ∧ ∀ v, u = some v ↔ a ≠ 0#i64 ∧ Counts x y ∧
      ∃ k, x.sym_sect.val[i.val]? = some k ∧ Leads C o x k y.n_value.val (Std.U64.wrapping_add_signed y.n_value a).val v.val := by
  have object : C.objects.val[o.val]? = some x := row.object
  have object' := object
  rw [← MachoTargets.wide] at object'
  by_cases zero : a = 0#i64
  · exact ⟨none,by simp [RelocContext.symbol_plus,zero],by simp [zero]⟩
  obtain ⟨r,asked,which⟩ := string_is row
  have continue_ {A : Type} (y : A) : core.option.Try.branch (some y) = ok (.Continue y) := rfl
  have break_ {A : Type} : core.option.Try.branch (none : Option A) = ok (.Break none) := rfl
  generalize t_is : Std.U64.wrapping_add_signed y.n_value a = t
  cases r with
  | none =>
    refine ⟨none,by simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',continue_,break_,asked,
      core.option.FromResidual.from_residual],fun v => ⟨nofun,?_⟩⟩
    rintro ⟨_,counts,k,own,s,_,_,_,_,sect,strings,_⟩
    exact absurd ((which k y.n_value).mpr ⟨counts,own,⟨s,sect,strings⟩,rfl⟩) nofun
  | some r =>
  obtain ⟨k,v⟩ := r
  obtain ⟨counts,own,⟨s,sect,strings⟩,rfl⟩ := (which k v).mp rfl
  obtain ⟨k',s',own',⟨x',object'',sect'⟩,start,_⟩ := row.inside counts.1
  cases Option.some.inj (own.symm.trans own')
  cases Option.some.inj (object.symm.trans object'')
  cases Option.some.inj (sect.symm.trans sect')
  obtain ⟨bytes,held,whole⟩ := cut.held s (List.mem_of_getElem? sect) strings
  obtain ⟨r,other,which⟩ := other_is (t := t) cut.sorted cut.many sect (fun _ => ⟨held,whole⟩) start
  have leads (v : Nat) : (∃ k, x.sym_sect.val[i.val]? = some k ∧ Leads C o x k y.n_value.val t.val v) ↔
      ∃ q p b, r = some q ∧ x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q b ∧ v = b+(t.val-p.addr.val) := by
    constructor
    · rintro ⟨k',own'',s',bytes',q,p,b,sect',strings,content,leaves,ne,holds,at_,went,rfl⟩
      cases Option.some.inj (own.symm.trans own'')
      cases Option.some.inj (sect.symm.trans sect')
      cases ok_inj (held.symm.trans content)
      exact ⟨q,p,b,(which q).mpr ⟨strings,leaves,ne,holds⟩,at_,went,rfl⟩
    · rintro ⟨q,p,b,is,at_,went,rfl⟩
      obtain ⟨strings,leaves,ne,holds⟩ := (which q).mp is
      exact ⟨k,own,s,bytes,q,p,b,sect,strings,held,leaves,ne,holds,at_,went,rfl⟩
  simp only [leads,ne_eq,zero,not_false_eq_true,counts,true_and]
  cases r with
  | none =>
    exact ⟨none,by simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',continue_,break_,asked,lift,t_is,
      other,uncurry,core.option.FromResidual.from_residual],by simp⟩
  | some q =>
  obtain ⟨_,_,_,p,at_,_,low,high,_⟩ := (which q).mp rfl
  obtain ⟨r,run,is⟩ := piece_is object settled at_ low high (cut.small p (List.mem_of_getElem? at_))
  refine ⟨r,by simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',continue_,asked,lift,t_is,other,uncurry,
    run],fun v => (is v).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,went,is⟩; exact ⟨q,p,b,rfl,at_,went,is⟩
  · rintro ⟨q',p',b,⟨⟩,at',went,is⟩
    cases Option.some.inj (at_.symm.trans at')
    exact ⟨b,went,is⟩

/-! ### Differences -/

/-- The place of the field in the object, `n` bytes into section `s`. -/
def spot (s : Sect) (r : MachoTargets.Info) : Nat := (s.addr.val+r.r_address.val.toNat) % 2^64

/-- The symbol `y` that is taken away, in the same piece before the field. -/
structure Taken (x : Object) (s : Sect) (r : MachoTargets.Info) (y : Entry) : Prop where
  named : MachoTargets.external r
  entry : x.symbols.val[MachoTargets.number r]? = some y
  inside : type y = 7
  own : ∃ (k : bald_macho_ids.InputSectionId) (p : Sect), x.sym_sect.val[MachoTargets.number r]? = some k ∧ x.sections.val[k.val]? = some p ∧
    p.input_section = s.input_section
  low : s.addr.val ≤ y.n_value.val
  high : y.n_value.val ≤ spot s r

/-- How far the field of a difference lies past that symbol, and else zero. -/
def Distance (x : Object) (s : Sect) (r : MachoTargets.Info) (d : Nat) : Prop :=
  (∃ y, Taken x s r y ∧ d = spot s r-y.n_value.val) ∨ d = 0 ∧ ∀ y, ¬Taken x s r y

theorem place_is (s : Sect) {r : MachoTargets.Info} (low : 0 ≤ r.r_address.val) :
    (core.num.U64.wrapping_add s.addr (IScalar.hcast .U64 r.r_address)).val = spot s r := by
  have := UScalar.wrapping_add_val_eq s.addr (IScalar.hcast .U64 r.r_address)
  rw [UScalar.size_def,(MachoRelocTable.offset_is r low).2] at this
  exact this

theorem distance_is {x : Object} {s : Sect} {r : MachoTargets.Info} (low : 0 ≤ r.r_address.val) :
    ∃ d, bald_macho_reloc_target.liveness.behind x s r = ok d ∧ Distance x s r d.val := by
  obtain ⟨b,extern,hb⟩ := MachoTargets.extern_is r
  obtain ⟨n,num,vn⟩ := MachoTargets.number_is r
  have got {A : Type} (l : alloc.vec.Vec A) (n : Std.U32) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice A) (alloc.vec.Vec.deref l)
      (UScalar.cast .Usize n) = ok l.val[n.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,MachoTargets.wide,
      show (alloc.vec.Vec.deref l).val = l.val by simp [alloc.vec.Vec.deref]]
  have at_ := place_is s low
  generalize at_place : core.num.U64.wrapping_add s.addr (IScalar.hcast .U64 r.r_address) = place at at_
  -- Without such a symbol, the answer is zero.
  have none_ (no : ∀ y, ¬Taken x s r y) : Distance x s r (0#u64 : Std.U64).val := .inr ⟨rfl,no⟩
  unfold bald_macho_reloc_target.liveness.behind
  simp only [extern,bind_ok,num,lift,got]
  cases b with
  | false => exact ⟨0#u64,by simp,none_ fun y t => absurd (hb.mpr t.named) (by simp)⟩
  | true =>
  simp only [ite_true]
  cases sym : x.symbols.val[n.val]? with
  | none => exact ⟨0#u64,rfl,none_ fun y t => by have := t.entry; rw [← vn,sym] at this; cases this⟩
  | some y =>
  cases own : x.sym_sect.val[n.val]? with
  | none => exact ⟨0#u64,rfl,none_ fun y t => by obtain ⟨_,_,h,_⟩ := t.own; rw [← vn,own] at h; cases h⟩
  | some k =>
  simp only [bald_macho_ids.InputSectionId.index,bind_ok,got]
  cases sect : x.sections.val[k.val]? with
  | none => exact ⟨0#u64,rfl,none_ fun y t => by
      obtain ⟨_,_,h,g,_⟩ := t.own; rw [← vn,own] at h; cases h; rw [sect] at g; cases g⟩
  | some p =>
  obtain ⟨def_,defined,hdef⟩ := MachoTargets.defined_is y
  simp only [at_place,defined,bind_ok]
  have taken : Taken x s r y ↔ def_ = true ∧ p.input_section = s.input_section ∧ s.addr.val ≤ y.n_value.val ∧ y.n_value.val ≤ place.val := by
    rw [hdef,at_]
    constructor
    · intro t
      obtain ⟨_,_,h,g,e⟩ := t.own
      rw [← vn,own] at h; cases h; rw [sect] at g; cases g
      exact ⟨t.inside,e,t.low,t.high⟩
    · rintro ⟨seven,e,one,two⟩
      exact ⟨hb.mp rfl,by rw [← vn]; exact sym,seven,⟨k,p,by rw [← vn]; exact own,sect,e⟩,one,two⟩
  have sole {z : Entry} (t : Taken x s r z) : z = y := by
    have := t.entry; rw [← vn,sym] at this; exact (Option.some.inj this).symm
  by_cases here : Taken x s r y
  · obtain ⟨d1,e,one,two⟩ := taken.mp here
    obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 place y.n_value two
    refine ⟨d,?_,.inl ⟨y,here,by rw [vd,at_]⟩⟩
    simp [d1,e,one,two,run,wraps,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
  · refine ⟨0#u64,?_,none_ fun z t => here (sole t ▸ t)⟩
    rw [taken] at here
    cases def_ with
    | false => simp
    | true =>
      by_cases e : p.input_section = s.input_section
      · by_cases one : s.addr.val ≤ y.n_value.val
        · have two : ¬y.n_value.val ≤ place.val := fun h => here ⟨rfl,e,one,h⟩
          simp [e,one,two,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
        · simp [e,one,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
      · simp [e,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]

/-- What `same_atom` answers for two addresses of an object. -/
def Joins (C : RelocContext) (o : bald_macho_ids.ObjectId) (same : Nat → Nat → Prop) : Prop :=
  ∀ start place : Std.U64, ∃ b, bald_macho_reloc_target.SectionIndex.same_atom C.sections o start place = ok b ∧ (b = true ↔ same start.val place.val)

/-- **An offset in a difference.** It counts from the symbol, or from the field if the symbol taken away starts the field's atom. -/
theorem minus_is {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : Object} {i : Std.U32} {y : Entry} (row : Row (targets C) o x i y)
    (cut : Cut x) (settled : Settled C o x) {same : Nat → Nat → Prop} (atoms : Joins C o same) {k : bald_macho_ids.InputSectionId} {source : Sect}
    (sect_ : x.sections.val[k.val]? = some source) {one two : MachoTargets.Info} (low_ : 0 ≤ one.r_address.val) (is : MachoTargets.number two = i.val)
    (a : Std.I64) :
    ∃ u, RelocContext.symbol_minus C o k one two a = ok u ∧ ∃ d, Distance x source one d ∧
      ∀ v, u = some v ↔ Counts x y ∧ ∃ own s bytes, x.sym_sect.val[i.val]? = some own ∧ x.sections.val[own.val]? = some s ∧ s.flags.val % 256 = 2 ∧
        bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ ∃ d' : Nat,
        (d ≠ 0 ∧ same (spot source one-d) (spot source one) ∧ d' = d ∨ ¬(d ≠ 0 ∧ same (spot source one-d) (spot source one)) ∧ d' = 0) ∧
        ∃ (q : bald_macho_ids.InputSectionId) (p : Sect) (t less b : Nat),
          let plain := (Std.U64.wrapping_add_signed y.n_value a).val
          let here := (plain+d') % 2^64
          ¬Within s bytes.val y.n_value.val plain ∧ ¬Within s bytes.val y.n_value.val here ∧ q ≠ own ∧ Holds x s t q.val ∧
          (d' ≠ 0 ∧ t = here ∧ less = d' ∨ (d' = 0 ∨ ∀ q' : bald_macho_ids.InputSectionId, ¬Holds x s here q'.val) ∧ t = plain ∧ less = 0) ∧
          x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q b ∧ v.val = (b+(t-p.addr.val) : Nat)-(less : Int) := by
  have object : C.objects.val[o.val]? = some x := row.object
  have object' := object
  have sect' := sect_
  rw [← MachoTargets.wide] at object' sect'
  obtain ⟨n,num,vn⟩ := MachoTargets.number_is two
  have : n = i := UScalar.eq_of_val_eq (vn.trans is)
  subst this
  obtain ⟨d,run,far⟩ := distance_is (x := x) (s := source) low_
  obtain ⟨r,asked,which⟩ := string_is row
  have continue_ {A : Type} (y : A) : core.option.Try.branch (some y) = ok (.Continue y) := rfl
  have break_ {A : Type} : core.option.Try.branch (none : Option A) = ok (.Break none) := rfl
  unfold RelocContext.symbol_minus
  simp only [bald_macho_ids.ObjectId.index,bind_ok,at_slice object',num,bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,asked]
  cases r with
  | none =>
    refine ⟨none,by simp only [break_,bind_ok,core.option.FromResidual.from_residual],d.val,far,fun v => ⟨nofun,?_⟩⟩
    rintro ⟨counts,own,s,_,at_,sect,strings,_⟩
    exact absurd ((which own y.n_value).mpr ⟨counts,at_,⟨s,sect,strings⟩,rfl⟩) nofun
  | some r =>
  obtain ⟨own,v⟩ := r
  obtain ⟨counts,at_,⟨s,sect,strings⟩,rfl⟩ := (which own v).mp rfl
  obtain ⟨own',s',at',⟨x',object'',sect''⟩,start,_⟩ := row.inside counts.1
  cases Option.some.inj (at_.symm.trans at')
  cases Option.some.inj (object.symm.trans object'')
  cases Option.some.inj (sect.symm.trans sect'')
  obtain ⟨bytes,held,whole⟩ := cut.held s (List.mem_of_getElem? sect) strings
  generalize plain_is : Std.U64.wrapping_add_signed y.n_value a = plain
  obtain ⟨b,within,hb⟩ := within_is (t := plain) held whole start
  have sect3 := sect
  rw [← MachoTargets.wide] at sect3
  have spot_ := place_is source low_
  generalize at_place : core.num.U64.wrapping_add source.addr (IScalar.hcast .U64 one.r_address) = place at spot_
  simp only [continue_,bind_ok,uncurry,bald_macho_ids.InputSectionId.index,at_vec sect3,at_vec sect',lift,plain_is,within,run,at_place]
  have le : d.val ≤ place.val := by
    rw [spot_]
    rcases far with ⟨y,_,is⟩ | ⟨is,_⟩ <;> omega
  obtain ⟨z,sub,sub',vz⟩ := Straight.minus64 place d le
  simp only [sub,sub',bind_ok]
  -- The distance that counts.
  obtain ⟨d',chosen,vd'⟩ : ∃ d' : Std.U64, (if d != 0#u64 then do
        let b1 ← bald_macho_reloc_target.SectionIndex.same_atom C.sections o z place
        if b1 then ok d else ok 0#u64
      else ok d) = ok d' ∧
      (d.val ≠ 0 ∧ same (spot source one-d.val) (spot source one) ∧ d'.val = d.val ∨
        ¬(d.val ≠ 0 ∧ same (spot source one-d.val) (spot source one)) ∧ d'.val = 0) := by
    by_cases zero : d = 0#u64
    · subst zero
      exact ⟨0#u64,by simp,.inr ⟨by simp,rfl⟩⟩
    · have nonzero : d.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      have test : (d != 0#u64) = true := bne_iff_ne.mpr zero
      obtain ⟨b,joined,hb⟩ := atoms z place
      rw [vz,spot_] at hb
      cases b with
      | true => exact ⟨d,by simp only [test,ite_true,bind_ok,joined],.inl ⟨nonzero,hb.mp rfl,rfl⟩⟩
      | false => exact ⟨0#u64,by simp [test,joined],.inr ⟨fun h => by simpa using hb.mpr h.2,rfl⟩⟩
  generalize here_is : core.num.U64.wrapping_add plain d' = here
  have vh : here.val = (plain.val+d'.val) % 2^64 := by
    rw [← here_is]
    have := UScalar.wrapping_add_val_eq plain d'
    rwa [UScalar.size_def] at this
  obtain ⟨r,found,which'⟩ := difference_is (addend := a) cut.sorted cut.many sect held whole start plain_is here_is
  -- What `difference_string` says, in the words above.
  have leads (v : Std.I128) : (Counts x y ∧ ∃ own s bytes, x.sym_sect.val[n.val]? = some own ∧ x.sections.val[own.val]? = some s ∧ s.flags.val % 256 = 2 ∧
        bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ ∃ d' : Nat,
        (d.val ≠ 0 ∧ same (spot source one-d.val) (spot source one) ∧ d' = d.val ∨ ¬(d.val ≠ 0 ∧ same (spot source one-d.val) (spot source one)) ∧ d' = 0) ∧
        ∃ (q : bald_macho_ids.InputSectionId) (p : Sect) (t less b : Nat),
          let plain := plain.val
          let here := (plain+d') % 2^64
          ¬Within s bytes.val y.n_value.val plain ∧ ¬Within s bytes.val y.n_value.val here ∧ q ≠ own ∧ Holds x s t q.val ∧
          (d' ≠ 0 ∧ t = here ∧ less = d' ∨ (d' = 0 ∨ ∀ q' : bald_macho_ids.InputSectionId, ¬Holds x s here q'.val) ∧ t = plain ∧ less = 0) ∧
          x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q b ∧ v.val = (b+(t-p.addr.val) : Nat)-(less : Int)) ↔
      ∃ q t less p b, r = some (q,t,less) ∧ q ≠ own ∧ x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q b ∧
        v.val = (b+(t.val-p.addr.val) : Nat)-(less.val : Int) := by
    have zero_ : d' = 0#u64 ↔ d'.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    constructor
    · rintro ⟨_,own',s',bytes',at',sect',_,content,e,e_is,q,p,t,less,b,out,out',ne,holds,cases_,at'',went,is⟩
      cases Option.some.inj (at_.symm.trans at')
      cases Option.some.inj (sect.symm.trans sect')
      cases ok_inj (held.symm.trans content)
      have : e = d'.val := by rcases vd' with ⟨h,k,g⟩ | ⟨h,g⟩ <;> rcases e_is with ⟨h',k',g'⟩ | ⟨h',g'⟩ <;> first | omega | exact (h' ⟨h,k⟩).elim | exact (h ⟨h',k'⟩).elim
      subst this
      rw [← vh] at out' cases_
      rcases cases_ with ⟨nz,rfl,rfl⟩ | ⟨none_,rfl,rfl⟩
      · exact ⟨q,here,d',p,b,(which' _ _ _).mpr ⟨out,out',.inl ⟨mt zero_.mp nz,holds,rfl,rfl⟩⟩,ne,at'',went,is⟩
      · exact ⟨q,plain,0#u64,p,b,(which' _ _ _).mpr ⟨out,out',.inr ⟨none_.imp zero_.mpr id,holds,rfl,rfl⟩⟩,ne,at'',went,is⟩
    · rintro ⟨q,t,less,p,b,is,ne,at'',went,v_is⟩
      obtain ⟨out,out',cases_⟩ := (which' _ _ _).mp is
      refine ⟨counts,own,s,bytes,at_,sect,strings,held,d'.val,vd',q,p,t.val,less.val,b,out,?_,ne,?_,?_,at'',went,v_is⟩
      · rw [← vh]; exact out'
      · rcases cases_ with ⟨_,h,rfl,_⟩ | ⟨_,h,rfl,_⟩ <;> exact h
      · rw [← vh]
        rcases cases_ with ⟨nz,_,rfl,rfl⟩ | ⟨none_,_,rfl,rfl⟩
        · exact .inl ⟨mt zero_.mpr nz,rfl,rfl⟩
        · exact .inr ⟨none_.imp zero_.mp id,rfl,rfl⟩
  refine (?_ : ∃ u, _ = ok u ∧ ∀ v, u = some v ↔ ∃ q t less p b, r = some (q,t,less) ∧ q ≠ own ∧ x.sections.val[q.val]? = some p ∧
      MachoTargets.Went (targets C) o q b ∧ v.val = (b+(t.val-p.addr.val) : Nat)-(less.val : Int)).imp fun u h =>
    ⟨h.1,d.val,far,fun v => (h.2 v).trans (leads v).symm⟩
  cases b with
  | true =>
    refine ⟨none,by simp only [ite_true],fun v => ⟨nofun,?_⟩⟩
    rintro ⟨q,t,less,p,b,is,_⟩
    exact absurd (hb.mp rfl) ((which' _ _ _).mp is).1
  | false =>
  simp only [Bool.false_eq_true,ite_false,chosen,bind_ok,found]
  cases r with
  | none => exact ⟨none,by simp only [break_,bind_ok,core.option.FromResidual.from_residual],by simp⟩
  | some r =>
  obtain ⟨q,t,less⟩ := r
  by_cases mine : q = own
  · refine ⟨none,by simp [continue_,uncurry,mine,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq],fun v => ⟨nofun,?_⟩⟩
    rintro ⟨_,_,_,_,_,⟨⟩,ne,_⟩
    exact absurd mine ne
  obtain ⟨_,_,cases_⟩ := (which' _ _ _).mp rfl
  have holds : Holds x s t.val q.val := by rcases cases_ with ⟨_,h,rfl,_⟩ | ⟨_,h,rfl,_⟩ <;> exact h
  obtain ⟨p,at'',_,low,high,_⟩ := holds
  obtain ⟨u,ran,is⟩ := piece_is object settled at'' low high (cut.small p (List.mem_of_getElem? at''))
  have eq_ : bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq q own = ok false := by
    simp [bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,mine]
  cases u with
  | none =>
    refine ⟨none,by simp only [continue_,break_,uncurry,bind_ok,eq_,Bool.false_eq_true,ite_false,ran,core.option.FromResidual.from_residual],fun v => ⟨nofun,?_⟩⟩
    rintro ⟨_,_,_,p',b,⟨⟩,_,at3,went,_⟩
    cases Option.some.inj (at''.symm.trans at3)
    obtain ⟨b',went',_⟩ : ∃ b', MachoTargets.Went (targets C) o q b' ∧ b' = b := ⟨b,went,rfl⟩
    have below : b' < 2^62 := by obtain ⟨_,_,_,_,_,h⟩ := went'; exact h
    have small := cut.small p (List.mem_of_getElem? at'')
    let w : Std.U64 := UScalar.ofNatCore (b'+(t.val-p.addr.val)) (by simp; omega)
    exact absurd ((is w).mpr ⟨b',went',by simp [w]⟩) nofun
  | some u =>
    obtain ⟨b,went,vu⟩ := (is u).mp rfl
    obtain ⟨wu,_,_⟩ := WideInts.nat64 u
    obtain ⟨wl,_,_⟩ := WideInts.nat64 less
    obtain ⟨z,sub_,sub_',vz⟩ := WideInts.minus _ _ wu wl (by omega)
    refine ⟨some z,by simp only [continue_,uncurry,bind_ok,eq_,Bool.false_eq_true,ite_false,ran,lift,sub_,sub_'],fun v => ⟨?_,?_⟩⟩
    · rintro ⟨⟩; exact ⟨q,t,less,p,b,rfl,mine,at'',went,by rw [vz,vu]⟩
    · rintro ⟨_,_,_,p',b',⟨⟩,_,at3,went',v_is⟩
      cases Option.some.inj (at''.symm.trans at3)
      cases went_one went went'
      exact congrArg some (IScalar.eq_of_val_eq (by rw [vz,vu,v_is]))

#print axioms string_is
#print axioms plus_is
#print axioms distance_is
#print axioms minus_is

end MachoRelocApart
