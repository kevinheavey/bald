import MachoRelocStage

/-! **Bald's tables serve each kind of relocation**: `Serves` for symbols, calls through thunks and of selector stubs, sections and differences. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site Resolved Rule Numbering rule Asks implicit)
open MachoLink.InPlace (Touches through)
namespace MachoRelocServes
open MachoRelocNames MachoRelocBytes MachoRelocKinds MachoRelocWorld MachoRelocRuns MachoRelocLookups MachoRelocReady MachoRelocSpots MachoRelocApply MachoRelocFilled MachoRelocStage
open MachoRelocShape (Checked names_is)
open MachoRelocPairs (Says row)
open MachoRelocAsks (Quiet Sends)
open MachoTargets (Object Sect Entry Info type shared external number)
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {f : Nat} {x : Object} {source : Sect} {arm routes : Bool}
  {place : section.Place} {data : Slice Std.U8} {n : Numbering} {st : Site} {fx : MachoLink.Fixup}
  {i : Std.U32} {j : Nat} {y : Entry} {id : bald_macho_names.NameId} {file : MachoLink.ObjectFile} {s : MachoLink.Symbol} {d : Resolved} {r : Rule} {via : Int → Int}

/-- A table of relocations that the reader accepted. DTrace probes are left out. -/
structure Table (arm : Bool) (x : Object) (source : Sect) : Prop where
  low : ∀ r ∈ source.relocs.val, 0 ≤ r.r_address.val
  quiet : ∀ r ∈ source.relocs.val, Quiet arm x r

/-- The only row for symbol `j` of the claim's is `i`. -/
structure Row (n : Numbering) (i : Std.U32) (j : Nat) : Prop where
  alone : ∀ k, n.symbol k = some j → k = i.val

theorem single_said (table : Table arm x source) {z : PairedRelocation} (told : Says n (alloc.vec.Vec.deref source.relocs) z fx) :
    Quiet arm x z.reloc ∧ 0 ≤ z.reloc.r_address.val ∧ (fx.kind.minus = none → z.pairing = .Single) ∧
      (∀ {i j}, Row n i j → fx.target = .symbol j → fx.kind.minus = none → number z.reloc = i.val) ∧
      (fx.kind.minus ≠ none → ∃ m, z.pairing = .Subtrahend (some m) ∧ ∀ {i j}, Row n i j → fx.target = .symbol j → number m = i.val) := by
  obtain ⟨at_,t,named,is⟩ := told
  have mem : z.reloc ∈ source.relocs.val := by
    have := List.mem_of_getElem? at_
    simpa [alloc.vec.Vec.deref] using this
  refine ⟨table.quiet _ mem,table.low _ mem,?_⟩
  cases p : z.pairing with
  | Single =>
    rw [p] at is
    dsimp only at is
    subst is
    refine ⟨fun _ => rfl,fun row target _ => ?_,fun no => absurd rfl no⟩
    have target : t = .symbol _ := target
    subst target
    exact row.alone _ (names_is named).2
  | Subtrahend m =>
    rw [p] at is
    cases m with
    | none => exact is.elim
    | some m =>
      obtain ⟨u,named',rfl⟩ := is
      refine ⟨nofun,fun _ _ no => (by cases no),fun _ => ⟨m,rfl,fun row target => ?_⟩⟩
      have target : u = .symbol _ := target
      subst target
      exact row.alone _ (names_is named').2
  | Minuend => rw [p] at is; exact is.elim

/-- The claim's context for a field whose symbol has the cells and the stub that Bald's records have. -/
theorem symbol_serves (known : Known C w o f x) (table : Table arm x source) (named : Named C w o f x i j y id file s) (unique : Row n i j)
    (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n)) (fits : place.output.val+fx.offset < 2^64) (arch : arm = true ↔ (own w f o i s 0).arch ≠ .x64)
    (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (single : fx.kind.minus = none)
    (sound : Sound (own w f o i s 0) st data fx j r d) (address : st.address = place.output.val+fx.offset) (whole : st.template = none)
    /- No thunk is needed. -/
    (sends : r.reach = .call → arm = true → ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → ∀ p : Std.U64, p.val = place.output.val+fx.offset →
      Sends C o q routes z.index p fun t => t) :
    Serves arm C o q x source routes place data n (own w f o i s 0) st fx fx := by
  refine ⟨Wanted (fun t => t) (own w f o i s 0) st fx,⟨rfl,fun out ok => by rw [← through_same]; exact ok⟩,fun z told => ?_⟩
  obtain ⟨quiet,low,alone,is,-⟩ := single_said table told
  refine ⟨quiet,?_⟩
  cases arm with
  | true =>
    have a := arch.mp rfl
    refine arm_symbol_ready known named plain told (alone single) low fits a checked target (is unique target single) sound address whole fun two => ?_
    refine sends ?_ rfl z told
    have rule_ := sound.rule
    unfold rule at rule_
    rw [two] at rule_
    split at rule_ <;> simp_all; subst rule_; rfl
  | false => exact x64_symbol_ready known named plain told (alone single) low fits (by simpa using arch) checked target (is unique target single) sound address whole

/-- **A call through a thunk** at `v`. -/
theorem thunk_serves (known : Known C w o f x) (table : Table true x source) (named : Named C w o f x i j y id file s) (unique : Row n i j)
    (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n)) (fits : place.output.val+fx.offset < 2^64) (arch : (own w f o i s 0).arch ≠ .x64)
    (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (single : fx.kind.minus = none)
    (sound : Sound (own w f o i s 0) st data fx j r d) (address : st.address = place.output.val+fx.offset) (whole : st.template = none) (call : r.reach = .call)
    (start : fx.addend = 0) {v : Nat} (goes : ∀ t, (own w f o i s 0).place fx.target 0 = .ok t ∨ d.stub = some t → via t = v)
    (sends : ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → ∀ p : Std.U64, p.val = place.output.val+fx.offset → Sends C o q routes z.index p via) :
    Serves true C o q x source routes place data n (here w f (stubbed (w.given.choice (MachoLink.Bald.key s o.val i.val)) v) 0) st fx fx := by
  refine ⟨Wanted via (own w f o i s 0) st fx,⟨rfl,fun out ok => ?_⟩,fun z told => ?_⟩
  · refine call_filled target single sound.rule call sound.known (fun stored _ => ?_) goes ok
    have rule_ := sound.rule
    have form : r.form = .branch := by
      unfold rule at rule_
      split at rule_ <;> simp_all <;> (subst rule_; first | rfl | cases call)
    rw [form,start]; rfl
  · obtain ⟨quiet,low,alone,is,-⟩ := single_said table told
    exact ⟨quiet,arm_symbol_ready known named plain told (alone single) low fits arch checked target (is unique target single) sound address whole fun _ => sends z told⟩

/-- **A call of a selector's stub.** -/
theorem selector_serves (known : Known C w o f x) (table : Table arm x source) (named : Named C w o f x i j y id file s) (unique : Row n i j)
    (passes : MachoRelocStub.Passes C w) (out : shared y) {t : String} (selector : w.sel.names s.name = some (.selector t)) (undefined : type y ≠ 7) (call : fx.kind.code = 2)
    (fits : place.output.val+fx.offset < 2^64) (arch : arm = true ↔ (own w f o i s 0).arch ≠ .x64)
    (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (single : fx.kind.minus = none)
    (sound : Sound (own w f o i s 0) st data fx j r d) (address : st.address = place.output.val+fx.offset)
    (sends : arm = true → ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → ∀ p : Std.U64, p.val = place.output.val+fx.offset → Sends C o q routes z.index p fun t => t) :
    Serves arm C o q x source routes place data n (own w f o i s 0) st fx fx := by
  refine ⟨Wanted (fun t => t) (own w f o i s 0) st fx,⟨rfl,fun out ok => by rw [← through_same]; exact ok⟩,fun z told => ?_⟩
  obtain ⟨quiet,low,alone,is,-⟩ := single_said table told
  refine ⟨quiet,?_⟩
  cases arm with
  | true =>
    exact MachoRelocStub.arm_selector_ready known named passes out selector undefined call told (alone single) low fits (arch.mp rfl) checked target (is unique target single) sound address (sends rfl z told)
  | false =>
    exact MachoRelocStub.x64_selector_ready known named passes out selector undefined call told (alone single) low fits (by simpa using arch) checked target (is unique target single) sound address

variable {k : bald_macho_ids.InputSectionId} {p : Sect} {start : Nat} {ch : MachoLink.Meaning.Choice} {behind : Nat}

/-- Each address that the field asks for is in Bald's piece `p` of the claim's section, which is not empty, and in the image. -/
def Reaches (w : World) (f : Nat) (x : Object) (c : Context) (st : Site) (y : MachoLink.Fixup) (data : ByteArray) (k : bald_macho_ids.InputSectionId) (p : Sect) : Prop :=
  0 < p.size.val ∧ ∀ stored, CoreLink.field data y.offset y.kind.width = .ok stored → ∀ a, Asks c st y stored p.input_section.val a →
    0 ≤ a ∧ MachoRelocStrings.Holds x p a.toNat k.val ∧ (there w f p.input_section.val a.toNat).isSome = true

/-- **A field that tells an address in a section.** -/
theorem section_serves (known : Known C w o f x) (table : Table arm x source) (fits : place.output.val+fx.offset < 2^64) (arch : arm = true ↔ (here w f ch 0).arch ≠ .x64)
    (checked : Checked (here w f ch 0).arch data.val.length fx) (target : fx.target = .section_ k.val) (single : fx.kind.minus = none)
    (sect : x.sections.val[k.val]? = some p) (went : MachoTargets.Went (targets C) o k start)
    (sound : Inside (view (here w f ch 0) p.input_section.val p start) st data (toward fx p.input_section.val) r) (address : st.address = place.output.val+fx.offset)
    (source_ : st.source = place.input.val+fx.offset) (small : place.input.val+fx.offset < 2^64) (whole : st.template = none)
    (reaches : Reaches w f x (here w f ch 0) st (toward fx p.input_section.val) (bytes data.val) k p) :
    Serves arm C o q x source routes place data n (here w f ch 0) st fx (toward fx p.input_section.val) := by
  refine ⟨Wanted (fun t => t) (view (here w f ch 0) p.input_section.val p start) st (toward fx p.input_section.val),
    ⟨rfl,fun out ok => section_filled (fun stored held a asks => ?_) (by rw [← through_same]; exact ok)⟩,fun z told => ?_⟩
  · obtain ⟨positive,holds,kept⟩ := reaches.2 stored held a asks
    exact view_same known.spots sect went reaches.1 positive holds kept
  · obtain ⟨quiet,low,alone,-,-⟩ := single_said table told
    refine ⟨quiet,?_⟩
    cases arm with
    | true => exact arm_section_ready known told (alone single) low fits (arch.mp rfl) checked target sect went _ sound whole
    | false => exact x64_section_ready known told (alone single) low fits (by simpa using arch) checked target sect went _ sound address source_ small whole

/-! ### Differences -/

open MachoRelocPairReady (Away symbol_pair_ready section_pair_ready away_symbol away_section)
open MachoRelocApart (Distance spot)
open MachoRelocMinus (Together)

/-- The claim's name for what a difference takes away. -/
def less (fx : MachoLink.Fixup) (t : MachoLink.Target) : MachoLink.Fixup := { fx with kind := { fx.kind with minus := some t } }

/-- What the first record of a pair names. -/
theorem taken_away {z : PairedRelocation} (told : Says n (alloc.vec.Vec.deref source.relocs) z fx) {t : MachoLink.Target} (minus : fx.kind.minus = some t) :
    n.target (row z.reloc) = .ok t := by
  obtain ⟨at_,u,named,is⟩ := told
  cases p : z.pairing with
  | Single => rw [p] at is; dsimp only at is; subst is; cases minus
  | Subtrahend m =>
    rw [p] at is
    cases m with
    | none => exact is.elim
    | some m => obtain ⟨_,_,rfl⟩ := is; cases minus; exact named
  | Minuend => rw [p] at is; exact is.elim

/-- **A difference to a symbol.** -/
theorem symbol_pair_serves (known : Known C w o f x) (table : Table arm x source) (named : Named C w o f x i j y id file s) (unique : Row n i j)
    (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n)) (arch : arm = true ↔ (own w f o i s behind).arch ≠ .x64)
    (checked : Checked (own w f o i s behind).arch data.val.length fx) (target : fx.target = .symbol j) (minus : fx.kind.minus ≠ none)
    (res : (own w f o i s behind).symbol j = some d) (inside : d.home ≠ .outside) (ordinary : d.descriptor = false)
    (sect : x.sections.val[q.val]? = some source) (frames : source.sectname ≠ toStr "__eh_frame") (objects : C.sections.objects = C.objects)
    (starts_ : C.sections.starts.val.length = C.sections.objects.val.length) (small : behind < 2^62) {t : MachoLink.Target}
    (each : ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → Away C o z.reloc (own w f o i s behind) t ∧
      (∀ d, Distance x source z.reloc d → d ≠ 0 ∧ Together x (spot source z.reloc-d) (spot source z.reloc) ∧ behind = d ∨
        ¬(d ≠ 0 ∧ Together x (spot source z.reloc-d) (spot source z.reloc)) ∧ behind = 0) ∧
      ∀ input, bald_macho_reloc_target.section_in_addr C.objects o z.reloc = ok input →
        -2^63 ≤ MachoRelocDifference.held data fx.offset fx.kind.width+fx.addend+input.val ∧ MachoRelocDifference.held data fx.offset fx.kind.width+fx.addend+input.val < 2^63) :
    Serves arm C o q x source routes place data n (own w f o i s behind) st fx (less fx t) := by
  refine ⟨Wanted (fun t => t) (own w f o i s behind) st (less fx t),⟨rfl,fun out ok => by rw [← through_same]; exact ok⟩,fun z told => ?_⟩
  obtain ⟨quiet,low,-,-,pairs⟩ := single_said table told
  obtain ⟨m,paired,is⟩ := pairs minus
  obtain ⟨away,far,near⟩ := each z told
  exact ⟨quiet,symbol_pair_ready known named plain told paired low arch checked target (is unique target) res inside ordinary sect frames
    (MachoRelocMinus.joins_is known.object objects starts_) small far away near⟩

/-- **A difference to a place in a section.** -/
theorem section_pair_serves (known : Known C w o f x) (table : Table arm x source) (arch : arm = true ↔ (here w f ch behind).arch ≠ .x64)
    (checked : Checked (here w f ch behind).arch data.val.length fx) (target : fx.target = .section_ k.val) (minus : fx.kind.minus ≠ none)
    (at_p : x.sections.val[k.val]? = some p) (went : MachoTargets.Went (targets C) o k start)
    (sect : x.sections.val[q.val]? = some source) (frames : source.sectname ≠ toStr "__eh_frame") {t : MachoLink.Target}
    (away : ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → Away C o z.reloc (view (here w f ch behind) p.input_section.val p start) t)
    (some_ : 0 < p.size.val) (same : ∀ stored, CoreLink.field (bytes data.val) fx.offset fx.kind.width = .ok stored → ∀ a, Asks (here w f ch behind) st (less (toward fx p.input_section.val) t) stored p.input_section.val a →
      0 ≤ a ∧ MachoRelocStrings.Holds x p a.toNat k.val ∧ (there w f p.input_section.val a.toNat).isSome = true) :
    Serves arm C o q x source routes place data n (here w f ch behind) st fx (less (toward fx p.input_section.val) t) := by
  refine ⟨Wanted (fun t => t) (view (here w f ch behind) p.input_section.val p start) st (less (toward fx p.input_section.val) t),
    ⟨rfl,fun out ok => section_filled (fun stored held a asks => ?_) (by rw [← through_same]; exact ok)⟩,fun z told => ?_⟩
  · obtain ⟨positive,holds,kept⟩ := same stored held a asks
    exact view_same known.spots at_p went some_ positive holds kept
  · obtain ⟨quiet,low,-,-,pairs⟩ := single_said table told
    obtain ⟨m,paired,-⟩ := pairs minus
    exact ⟨quiet,section_pair_ready known told paired low arch checked target at_p went _ sect frames (away z told)⟩

#print axioms symbol_pair_serves
#print axioms section_pair_serves
#print axioms selector_serves
#print axioms section_serves
#print axioms symbol_serves
#print axioms thunk_serves

end MachoRelocServes
