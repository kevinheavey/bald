import MachoRelocMinus
import MachoRelocSpots
import MachoRelocShape

/-! **Each relocation of a section**, from Bald's tables to what the claim wants of its field. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site Resolved Rule Numbering rule implicit)
namespace MachoRelocReady
open MachoRelocNames MachoRelocBytes MachoRelocShape MachoRelocApply MachoRelocKinds MachoRelocWorld MachoRelocRuns MachoRelocLookups MachoRelocSpots
open MachoRelocPairs (row Says)
open MachoTargets (Object Sect Entry type shared external number)
open MachoRelocApart (Cut Settled)
open MachoRelocAsks (Sends)
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f : Nat} {x : Object} {n : Numbering}

/-- **What reading, selection and layout owe about an object.** -/
structure Known (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f : Nat) (x : Object) : Prop where
  tables : Tables C w
  cells : Cells C w
  strings : Strings C w o f x
  spots : Spots C w o f x
  cut : Cut x
  settled : Settled C o x
  object : C.objects.val[o.val]? = some x
  low : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → Low p.addr

/-- Row `i` of Bald's symbols is symbol `j` of the claim's file. -/
structure Named (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f : Nat) (x : Object) (i : Std.U32) (j : Nat) (y : Entry)
    (id : bald_macho_names.NameId) (file : MachoLink.ObjectFile) (s : MachoLink.Symbol) : Prop where
  row : MachoKnown.Row (targets C) o x i y
  called : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id
  same : Same C w o f j y id file s
  placed : Placed x i.val y file s

/-- What the claim takes from the tables for a field that names this symbol. -/
def own (w : World) (f : Nat) (o : bald_macho_ids.ObjectId) (i : Std.U32) (s : MachoLink.Symbol) (behind : Nat) : Context :=
  here w f (w.given.choice (MachoLink.Bald.key s o.val i.val)) behind

/-- What the field of a fixup adds to the address, before anything is written. -/
def adds (c : Context) (r : Rule) (data : Slice Std.U8) (fx : MachoLink.Fixup) : Int :=
  implicit c.arch fx.kind.code r.form (word data.val fx.offset fx.kind.width)+fx.addend

/-- **What is asked of a field that names a symbol.** The Lean linker refuses other objects, and Bald before it relocates. -/
structure Sound (c : Context) (s : Site) (data : Slice Std.U8) (fx : MachoLink.Fixup) (j : Nat) (r : Rule) (d : Resolved) : Prop where
  rule : rule c.arch fx.kind = some r
  known : c.symbol j = some d
  needs : Needs d r.reach (adds c r data fx)
  near : ∀ r a, MachoLink.Reloc.aim c s fx (word data.val fx.offset fx.kind.width) = .ok (r,a) → Near a
  /-- A number of 64 bits holds the sum. -/
  sums : (∃ n, r.form = .number n) → -2^63 ≤ adds c r data fx ∧ adds c r data fx < 2^63
  /-- Four bytes hold only addresses that don't move. -/
  narrow : r.form = .number 4 → MachoRelocData.Fixed c d
  signature : fx.kind.code = 11 → ∀ v, d.home ≠ .constant v
  /-- The instruction is one that this kind of relocation belongs to. -/
  arm : c.arch ≠ .x64 → MachoRelocArm64.Suits r.form (BitVec.ofNat 32 (word data.val fx.offset 4))
  positive : c.arch = .x64 → ∀ v, d.home = .constant v → 0 ≤ v
  thread : c.arch = .x64 → fx.kind.code = 9 → MachoRelocX64.Loads data fx.offset
  load : c.arch = .x64 → r.load = true → MachoRelocX64.Loads data fx.offset → ∃ p, MachoLink.Reloc.loadToLea (bytes data.val) fx.offset = .ok p

variable {z : PairedRelocation} {fx : MachoLink.Fixup} {place : section.Place} {data : Slice Std.U8} {q : bald_macho_ids.InputSectionId} {routes : Bool} {st : Site}
  {i : Std.U32} {j : Nat} {y : Entry} {id : bald_macho_names.NameId} {file : MachoLink.ObjectFile} {s : MachoLink.Symbol} {d : Resolved} {r : Rule} {via : Int → Int}

/-- The kinds of arm64: instructions and pointers. -/
theorem arm_kinds {arch : MachoLink.Arch} (arm : arch ≠ .x64) {g : Fixup} {b : Bool} {t : MachoLink.Target} (h : rule arch (fixup g b t).kind = some r)
    (legal : MachoLink.Reloc.legal arch (fixup g b t) = true) : MachoRelocArm64.Entry g.kind.val r ∧ g.width.val = 4 ∧ (∃ i, t = .symbol i) ∨
      (g.kind.val = 0 ∨ g.kind.val = 11) ∧ r = ⟨.address,.number g.width.val,false⟩ := by
  by_cases pointer : g.kind.val = 0 ∨ g.kind.val = 11
  · exact .inr ⟨pointer,Option.some.inj (h.symm.trans (MachoRelocSigned.legal_width arm pointer legal).2.2)⟩
  · refine .inl ?_
    simp only [MachoLink.Reloc.legal,fixup] at legal h
    generalize g.kind.val = k at *
    generalize g.width.val = w at *
    cases arch
    case x64 => exact absurd rfl arm
    all_goals
      unfold rule at h
      split at h <;> cases t <;> simp_all [MachoRelocArm64.Entry,MachoLink.Reloc.shape]

theorem x64_kinds {g : Fixup} {b : Bool} {t : MachoLink.Target} (h : rule .x64 (fixup g b t).kind = some r)
    (legal : MachoLink.Reloc.legal .x64 (fixup g b t) = true) : (∃ past, MachoRelocX64.Entry g.kind.val r past) ∧ g.width.val = 4 ∨
      g.kind.val = 0 ∧ r = ⟨.address,.number g.width.val,false⟩ := by
  unfold MachoLink.Reloc.legal at legal
  change (match MachoLink.Reloc.shape .x64 g.kind.val with
    | none => false
    | some s => b == s.pcrel && s.widths.contains g.width.val && _) = true at legal
  change rule .x64 ⟨g.kind.val,g.width.val,b,none⟩ = some r at h
  generalize g.kind.val = k at *
  generalize g.width.val = w at *
  unfold rule at h
  split at h <;> simp_all [MachoRelocX64.Entry,MachoLink.Reloc.shape]

variable {relocs : alloc.vec.Vec MachoTargets.Info}

/-- **A field on arm64 that names a symbol.** -/
theorem arm_symbol_ready (known : Known C w o f x) (named : Named C w o f x i j y id file s) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n))
    (told : Says n (alloc.vec.Vec.deref relocs) z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val) (fits : place.output.val+fx.offset < 2^64)
    (arm : (own w f o i s 0).arch ≠ .x64) (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (is : number z.reloc = i.val)
    (sound : Sound (own w f o i s 0) st data fx j r d) (address : st.address = place.output.val+fx.offset) (whole : st.template = none)
    (sends : fx.kind.code = 2 → ∀ p : Std.U64, p.val = place.output.val+fx.offset → Sends C o q routes z.index p via) :
    Ready true C o q routes place data z (Wanted via (own w f o i s 0) st fx) := by
  obtain ⟨a,g,added,-,placed_,shape,at_,kind,width,addend,out,-,names⟩ := single_is (arch := (own w f o i s 0).arch) told alone low fits checked.alone
  rw [target] at names shape
  obtain ⟨ext,-⟩ := names_is names
  generalize fx.kind.pcrel = b at shape
  subst shape
  obtain ⟨legal,room,-,-⟩ := checked
  have answers := symbol_answers known.tables known.cells named.same named.placed known.strings known.cut known.settled named.row named.called plain ext is sound.known sound.needs
  refine arm_symbol known.tables.tidy named.row named.called ext is answers arm alone (added arm) placed_ legal room (fun names sym => ?_) (fun k => sends k g.place out)
  have near := sound.near
  rcases arm_kinds arm sound.rule legal with ⟨entry,four,-⟩ | ⟨pointer,rfl⟩
  · have none_ : adds (own w f o i s 0) r data (fixup g b (.symbol j)) = g.addend.val := by
      unfold adds
      rcases entry with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [implicit,arm,fixup]
    rw [none_] at sym
    refine .code entry sym four (by rw [address,out]; push_cast; rfl) (sound.arm arm) ?_
    rw [← four]; exact near
  · obtain ⟨_,auth,_⟩ := MachoRelocSigned.legal_width arm pointer legal
    have sum : adds (own w f o i s 0) ⟨.address,.number g.width.val,false⟩ data (fixup g b (.symbol j)) = MachoRelocSigned.held g data+g.addend.val := by
      unfold adds implicit MachoRelocSigned.held
      change (if (own w f o i s 0).arch = .arm64e ∧ g.kind.val = 11 then _ else _)+g.addend.val = _
      by_cases k : g.kind.val = 11
      · rw [ite_eq_left ⟨(auth k).1,k⟩,ite_eq_left k,← (auth k).2]; rfl
      · rw [ite_eq_right fun h => k h.2,ite_eq_right k]; rfl
    have sums := sound.sums ⟨_,rfl⟩
    rw [sum] at sums
    exact .pointer pointer { sym with relaxed := by simp } whole sums (fun four => ⟨sound.narrow (by rw [four]),near⟩) sound.signature

/-- **The same on x86-64.** -/
theorem x64_symbol_ready (known : Known C w o f x) (named : Named C w o f x i j y id file s) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n))
    (told : Says n (alloc.vec.Vec.deref relocs) z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val) (fits : place.output.val+fx.offset < 2^64)
    (x64 : (own w f o i s 0).arch = .x64) (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (is : number z.reloc = i.val)
    (sound : Sound (own w f o i s 0) st data fx j r d) (address : st.address = place.output.val+fx.offset) (whole : st.template = none) :
    Ready false C o q routes place data z (Wanted (fun t => t) (own w f o i s 0) st fx) := by
  obtain ⟨a,g,-,zero,placed_,shape,at_,kind,width,addend,out,-,names⟩ := single_is (arch := (own w f o i s 0).arch) told alone low fits checked.alone
  cases zero x64
  rw [target] at names shape
  obtain ⟨ext,-⟩ := names_is names
  generalize fx.kind.pcrel = b at shape
  subst shape
  obtain ⟨legal,room,none_,-⟩ := checked
  have none_ : g.addend.val = 0 := none_ x64
  have answers := symbol_answers known.tables known.cells named.same named.placed known.strings known.cut known.settled named.row named.called plain ext is sound.known sound.needs
  refine x64_symbol known.tables.tidy named.row named.called ext is answers x64 alone placed_ legal room (fun names sym => ?_)
  have rule_ := sound.rule
  rw [x64] at rule_
  rcases x64_kinds rule_ (x64 ▸ legal) with ⟨⟨past,entry⟩,four⟩ | ⟨pointer,rfl⟩
  · obtain ⟨-,form,-,-⟩ := MachoRelocX64.entry_rule (width := 0) (pcrel := b) (minus := none) entry
    have sum : adds (own w f o i s 0) r data (fixup g b (.symbol j)) = MachoRelocX64.held g data past := by
      unfold adds implicit MachoRelocX64.held
      rw [form,x64]
      change (BitVec.ofNat 32 (word data.val g.at.val g.width.val)).toInt+((past : Int)-4)+g.addend.val = _
      rw [four,none_]; omega
    rw [sum] at sym
    exact .relative entry sym (sound.positive x64) (by rw [address,out]; push_cast; rfl) four ⟨sound.thread x64,sound.load x64⟩
  · have sum : adds (own w f o i s 0) ⟨.address,.number g.width.val,false⟩ data (fixup g b (.symbol j)) = MachoRelocX64.stored g data+g.addend.val := by
      unfold adds implicit MachoRelocX64.stored
      change (if (own w f o i s 0).arch = .arm64e ∧ g.kind.val = 11 then _ else _)+g.addend.val = _
      rw [ite_eq_right (by omega)]; rfl
    have sums := sound.sums ⟨_,rfl⟩
    rw [sum] at sums
    exact .pointer pointer { sym with relaxed := by simp } whole sums (fun four => ⟨sound.narrow (by rw [four]),sound.near⟩)

/-! ### Fields that name a section -/

/-- What is asked of a field that tells an address in a section. -/
structure Inside (c : Context) (s : Site) (data : Slice Std.U8) (fx : MachoLink.Fixup) (r : Rule) : Prop where
  rule : rule c.arch fx.kind = some r
  sums : (∃ n, r.form = .number n) → -2^63 ≤ adds c r data fx ∧ adds c r data fx < 2^63
  narrow : r.form = .number 4 → c.slides = false ∧
    ∀ r a, MachoLink.Reloc.aim c s fx (word data.val fx.offset fx.kind.width) = .ok (r,a) → Near a

/-- The claim names the section that the piece was cut from. -/
def toward (fx : MachoLink.Fixup) (j : Nat) : MachoLink.Fixup := { fx with target := .section_ j }

variable {k : bald_macho_ids.InputSectionId} {p : Sect} {c : Context} {start : Nat}

theorem arm_section_ready (known : Known C w o f x) (told : Says n (alloc.vec.Vec.deref relocs) z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val)
    (fits : place.output.val+fx.offset < 2^64) (arm : c.arch ≠ .x64) (checked : Checked c.arch data.val.length fx) (target : fx.target = .section_ k.val)
    (sect : x.sections.val[k.val]? = some p) (went : MachoTargets.Went (targets C) o k start) (j : Nat)
    (sound : Inside (view c j p start) st data (toward fx j) r) (whole : st.template = none) :
    Ready true C o q routes place data z (Wanted via (view c j p start) st (toward fx j)) := by
  obtain ⟨a,g,added,-,placed_,shape,at_,kind,width,addend,out,-,names⟩ := single_is (arch := c.arch) told alone low fits checked.alone
  rw [target] at names shape
  obtain ⟨ext,is⟩ := names_is names
  generalize fx.kind.pcrel = b at shape
  subst shape
  obtain ⟨legal,room,-,-⟩ := checked
  have legal : MachoLink.Reloc.legal (view c j p start).arch (fixup g b (.section_ j)) = true := legal
  rw [show toward (fixup g b (.section_ k.val)) j = fixup g b (.section_ j) from rfl] at sound ⊢
  rcases arm_kinds arm sound.rule legal with ⟨_,_,_,no⟩ | ⟨pointer,rfl⟩
  · cases no
  refine arm_section known.tables.tidy (view_placed known.object sect (known.low _ _ sect) went) ext is arm alone (added arm) placed_ legal room (fun names sec => ?_)
    fun two => by change g.kind.val = 2 at two; omega
  obtain ⟨_,auth,_⟩ := MachoRelocSigned.legal_width arm pointer legal
  have sum : adds (view c j p start) ⟨.address,.number g.width.val,false⟩ data (fixup g b (.section_ j)) = MachoRelocSigned.held g data+g.addend.val := by
    unfold adds implicit MachoRelocSigned.held
    change (if (view c j p start).arch = .arm64e ∧ g.kind.val = 11 then _ else _)+g.addend.val = _
    by_cases k : g.kind.val = 11
    · rw [ite_eq_left ⟨(auth k).1,k⟩,ite_eq_left k,← (auth k).2]; rfl
    · rw [ite_eq_right fun h => k h.2,ite_eq_right k]; rfl
  have sums := sound.sums ⟨_,rfl⟩
  rw [sum] at sums
  exact .inside pointer sec whole sums fun four => sound.narrow (by rw [four])

theorem x64_section_ready (known : Known C w o f x) (told : Says n (alloc.vec.Vec.deref relocs) z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val)
    (fits : place.output.val+fx.offset < 2^64) (x64 : c.arch = .x64) (checked : Checked c.arch data.val.length fx) (target : fx.target = .section_ k.val)
    (sect : x.sections.val[k.val]? = some p) (went : MachoTargets.Went (targets C) o k start) (j : Nat)
    (sound : Inside (view c j p start) st data (toward fx j) r) (address : st.address = place.output.val+fx.offset)
    (source : st.source = place.input.val+fx.offset) (small : place.input.val+fx.offset < 2^64) (whole : st.template = none) :
    Ready false C o q routes place data z (Wanted (fun t => t) (view c j p start) st (toward fx j)) := by
  obtain ⟨a,g,-,zero,placed_,shape,at_,kind,width,addend,out,input,names⟩ := single_is (arch := c.arch) told alone low fits checked.alone
  cases zero x64
  rw [target] at names shape
  obtain ⟨ext,is⟩ := names_is names
  generalize fx.kind.pcrel = b at shape
  subst shape
  obtain ⟨legal,room,-,-⟩ := checked
  have legal : MachoLink.Reloc.legal (view c j p start).arch (fixup g b (.section_ j)) = true := legal
  rw [show toward (fixup g b (.section_ k.val)) j = fixup g b (.section_ j) from rfl] at sound ⊢
  refine x64_section known.tables.tidy (view_placed known.object sect (known.low _ _ sect) went) ext is x64 alone placed_ legal room (fun names sec => ?_)
  have rule_ := sound.rule
  rw [show (view c j p start).arch = .x64 from x64] at rule_
  rcases x64_kinds rule_ (x64 ▸ legal) with ⟨⟨past,entry⟩,four⟩ | ⟨pointer,rfl⟩
  · exact .within entry sec (by rw [address,out]; push_cast; rfl) (by rw [source,input,Nat.mod_eq_of_lt small]; push_cast; rfl) four
  · have sum : adds (view c j p start) ⟨.address,.number g.width.val,false⟩ data (fixup g b (.section_ j)) = MachoRelocX64.stored g data+g.addend.val := by
      unfold adds implicit MachoRelocX64.stored
      change (if (view c j p start).arch = .arm64e ∧ g.kind.val = 11 then _ else _)+g.addend.val = _
      rw [ite_eq_right (by omega)]; rfl
    have sums := sound.sums ⟨_,rfl⟩
    rw [sum] at sums
    exact .inside pointer sec whole sums fun four => sound.narrow (by rw [four])

#print axioms arm_symbol_ready
#print axioms x64_symbol_ready
#print axioms arm_section_ready
#print axioms x64_section_ready

end MachoRelocReady
