import MachoRelocReady

/-! **Each difference of a section**, from Bald's tables to what the claim wants of its field. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site Resolved Rule Numbering rule implicit)
namespace MachoRelocPairReady
open MachoRelocNames MachoRelocBytes MachoRelocShape MachoRelocApply MachoRelocKinds MachoRelocWorld MachoRelocRuns MachoRelocLookups MachoRelocSpots MachoRelocReady MachoRelocMinus
open MachoRelocPairs (row Says)
open MachoTargets (Object Sect Entry Info type shared external number)
open MachoRelocApart (Cut Settled Distance Joins spot)
open MachoRelocEnds (Agree)
open MachoRelocDifference (Subtrahend pair held)
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f : Nat} {x : Object} {n : Numbering}
  {i : Std.U32} {j : Nat} {y : Entry} {id : bald_macho_names.NameId} {file : MachoLink.ObjectFile} {s : MachoLink.Symbol} {d : Resolved}
  {k : bald_macho_ids.InputSectionId} {p : Sect} {c : Context} {start : Nat} {r : Info}

theorem input_symbol (ext : external r) : bald_macho_reloc_target.section_in_addr C.objects o r = ok 0#u64 := by
  obtain ⟨b,extern,hb⟩ := MachoTargets.extern_is r
  have : b = true := hb.mpr ext
  subst this
  simp [bald_macho_reloc_target.section_in_addr,extern]

/-- **An end of a difference that a symbol gives.** -/
theorem end_symbol (known : Known C w o f x) (named : Named C w o f x i j y id file s) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n))
    (ext : external r) (is : number r = i.val) {ch : MachoLink.Meaning.Choice} {via} (res : w.l.resolve w.im w.seen.view.base ch (w.l.job.resolved.referent f j) via = some d)
    (inside : d.home ≠ .outside) : ∃ u : Std.U64, bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u) ∧ (d.home = .image u.val ∨ d.home = .constant u.val) := by
  obtain ⟨t,takes,lands,-,-⟩ := home_is known.tables named.same named.row.object named.row.entry (fun seven => by
    obtain ⟨k,_,has,_⟩ := named.row.inside seven; exact ⟨k,has⟩) plain res
  have target := MachoTargets.symbol_is takes known.tables.tidy.globals named.row.object named.row.entry named.called ext is
  cases home : d.home with
  | outside => exact absurd home inside
  | image a =>
    rw [home] at lands
    obtain ⟨v,m,rfl,put,rfl,_⟩ := lands
    obtain ⟨u,run,rfl⟩ := target m put
    exact ⟨u,run,.inl rfl⟩
  | constant a =>
    rw [home] at lands
    obtain ⟨v,m,rfl,put,rfl,_⟩ := lands
    obtain ⟨u,run,rfl⟩ := target m put
    exact ⟨u,run,.inr rfl⟩

/-- What Bald's tables have for the end that is taken away, which the claim names `t`. -/
def Away (C : RelocContext) (o : bald_macho_ids.ObjectId) (r : Info) (c : Context) (t : MachoLink.Target) : Prop :=
  ∃ u input : Std.U64, bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u) ∧ Agree C o r ∧
    bald_macho_reloc_target.section_in_addr C.objects o r = ok input ∧ Subtrahend c t u input

theorem away_symbol (known : Known C w o f x) (named : Named C w o f x i j y id file s) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n))
    (ext : external r) (is : number r = i.val) {ch : MachoLink.Meaning.Choice} {behind : Nat} (res : (here w f ch behind).symbol j = some d)
    (inside : d.home ≠ .outside) (ordinary : d.descriptor = false) (symbols : c.symbol j = (here w f ch behind).symbol j) (apart : c.apart j 0 = none) : Away C o r c (.symbol j) := by
  obtain ⟨u,run,home⟩ := end_symbol known named plain ext is res inside
  refine ⟨u,0#u64,run,MachoRelocEnds.agree_symbol known.tables.tidy named.row ext is,input_symbol ext,rfl,?_⟩
  unfold Context.place
  simp only [symbols,res,ordinary]
  rcases home with home | home <;> rw [home]
  · change (.ok (c.offset j u.val 0) : CoreLink.Result Int) = _
    rw [Context.offset,apart]; simp
  · change (.ok ((u.val : Int)+0) : CoreLink.Result Int) = _
    simp

/-- The section of a subtrahend is never cut, so its piece starts where it does. -/
theorem away_section (known : Known C w o f x) (sect : x.sections.val[k.val]? = some p) (went : MachoTargets.Went (targets C) o k start) (ext : ¬external r)
    (is : number r = k.val+1) (at_ : c.start j = p.addr.val) (inside : c.inside j p.addr.val = some (start : Int)) : Away C o r c (.section_ j) := by
  obtain ⟨u,run,rfl⟩ := (MachoTargets.section_is (T := targets C) known.object ext is).1 start went
  refine ⟨u,p.addr,run,MachoRelocEnds.agree_section known.tables.tidy known.object sect (known.low _ _ sect) ext is,
    MachoTargets.start_is (T := targets C) ext is ⟨x,known.object,sect⟩,at_,?_⟩
  unfold Context.place
  rw [at_]
  simp only [inside]

variable {z : PairedRelocation} {fx : MachoLink.Fixup} {place : section.Place} {data : Slice Std.U8} {q : bald_macho_ids.InputSectionId} {routes : Bool} {st : Site}
  {relocs : alloc.vec.Vec Info} {arm : Bool} {source : Sect} {m : Info} {t : MachoLink.Target}

/-- **A difference to a symbol.** `t` is the claim's name for what is taken away. -/
theorem symbol_pair_ready (known : Known C w o f x) (named : Named C w o f x i j y id file s) (plain : shared y → ∀ n, w.sel.names s.name ≠ some (.selector n))
    (told : Says n (alloc.vec.Vec.deref relocs) z fx) (paired : z.pairing = .Subtrahend (some m)) (low : 0 ≤ z.reloc.r_address.val) {behind : Nat}
    (arch : arm = true ↔ (own w f o i s behind).arch ≠ .x64) (checked : Checked (own w f o i s behind).arch data.val.length fx) (target : fx.target = .symbol j)
    (is : number m = i.val) (res : (own w f o i s behind).symbol j = some d) (inside : d.home ≠ .outside) (ordinary : d.descriptor = false)
    (sect : x.sections.val[q.val]? = some source) (frames : source.sectname ≠ toStr "__eh_frame") {together : Nat → Nat → Prop} (atoms_ : Joins C o together)
    (small : behind < 2^62) (far : ∀ d, Distance x source z.reloc d →
      d ≠ 0 ∧ together (spot source z.reloc-d) (spot source z.reloc) ∧ behind = d ∨ ¬(d ≠ 0 ∧ together (spot source z.reloc-d) (spot source z.reloc)) ∧ behind = 0)
    (away : Away C o z.reloc (own w f o i s behind) t)
    (near : ∀ input, bald_macho_reloc_target.section_in_addr C.objects o z.reloc = ok input →
      -2^63 ≤ held data fx.offset fx.kind.width+fx.addend+input.val ∧ held data fx.offset fx.kind.width+fx.addend+input.val < 2^63) :
    Ready arm C o q routes place data z (Wanted (fun t => t) (own w f o i s behind) st { fx with kind := { fx.kind with minus := some t } }) := by
  obtain ⟨a,pl,wd,t0,added,zero,at_,wide,shape,names0,names⟩ := pair_is (arch := (own w f o i s behind).arch) told paired low checked.alone
  rw [target] at names shape
  obtain ⟨ext,-⟩ := names_is names
  subst shape
  obtain ⟨ut,run,home⟩ := end_symbol known named plain ext is res inside
  obtain ⟨uf,input,runf,agree,starts,from_⟩ := away
  have ends := MachoRelocEnds.ends_law (arm := arm) known.object sect runf agree starts (to_ := m) (by rw [ite_eq_right frames]; exact run)
    (by rw [ite_eq_right frames]; exact MachoRelocEnds.agree_symbol known.tables.tidy named.row ext is)
  have needs : Needs d .address 0 := ⟨fun _ => ordinary,nofun,nofun,nofun,by simp⟩
  have answers := symbol_answers known.tables known.cells named.same named.placed known.strings known.cut known.settled named.row named.called plain ext is
    (show (here w f (w.given.choice (MachoLink.Bald.key s o.val i.val)) 0).symbol j = some d from res) needs
  obtain ⟨found,name_,finds,-⟩ := symbol_law known.tables.tidy named.row named.called ext is answers
  obtain ⟨legal,room,-,-⟩ := checked
  have adds : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z else ok 0#i64) = ok a := by
    cases arm with
    | true => exact added (arch.mp rfl)
    | false => rw [zero (by simpa using arch)]; rfl
  have legal : MachoLink.Reloc.legal (own w f o i s behind).arch (pair pl.val wd.val t (.symbol j) a.val) = true := legal
  change Ready arm C o q routes place data z (Wanted (fun t => t) (own w f o i s behind) st (pair pl.val wd.val t (.symbol j) a.val))
  refine .apart paired adds at_ wide name_ finds ends legal room from_
    (minuend_is named.same named.placed known.strings known.cut known.settled named.row atoms_ sect low ext is small far res ordinary home) fun h vh => ?_
  have near := near input starts
  unfold MachoRelocDifference.sum
  rw [vh]
  exact near

/-- **A difference to a place in a section.** -/
theorem section_pair_ready (known : Known C w o f x) (told : Says n (alloc.vec.Vec.deref relocs) z fx) (paired : z.pairing = .Subtrahend (some m))
    (low : 0 ≤ z.reloc.r_address.val) (arch : arm = true ↔ c.arch ≠ .x64) (checked : Checked c.arch data.val.length fx) (target : fx.target = .section_ k.val)
    (at_p : x.sections.val[k.val]? = some p) (went : MachoTargets.Went (targets C) o k start) (j : Nat)
    (sect : x.sections.val[q.val]? = some source) (frames : source.sectname ≠ toStr "__eh_frame") (away : Away C o z.reloc (view c j p start) t) :
    Ready arm C o q routes place data z (Wanted (fun t => t) (view c j p start) st { fx with target := .section_ j, kind := { fx.kind with minus := some t } }) := by
  obtain ⟨a,pl,wd,t0,added,zero,at_,wide,shape,names0,names⟩ := pair_is (arch := c.arch) told paired low checked.alone
  rw [target] at names shape
  obtain ⟨ext,is⟩ := names_is names
  subst shape
  obtain ⟨uf,input,runf,agree,starts,from_⟩ := away
  obtain ⟨found,name_,finds,sec⟩ := section_law known.tables.tidy (view_placed (c := c) (j := j) known.object at_p (known.low _ _ at_p) went) ext is
  obtain ⟨ut,run,val⟩ := (MachoTargets.section_is (T := targets C) known.object ext is).1 start went
  have ends := MachoRelocEnds.ends_law (arm := arm) known.object sect runf agree starts (to_ := m) (by rw [ite_eq_right frames]; exact run)
    (by rw [ite_eq_right frames]; exact MachoRelocEnds.agree_section known.tables.tidy known.object at_p (known.low _ _ at_p) ext is)
  have goes : bald_macho_reloc_field.Names.address Names ⟨C,o,m,⟨none,found⟩⟩ = ok (.Ok ut) := by
    rcases sec.place with ⟨u,goes,-,reach⟩ | ⟨_,none_⟩
    · obtain ⟨v,-,is⟩ := reach (core.convert.num.FromI128U64.from p.addr)
      have at_ : (core.convert.num.FromI128U64.from p.addr).val = p.addr.val := by simp
      rw [at_] at is
      have here_ : (view c j p start).inside j p.addr.val = some (start : Int) := by simp [view]
      rw [here_] at is
      have : u = ut := UScalar.eq_of_val_eq (by have := is.2; omega)
      rw [goes,this]
    · have := none_ p.addr.val
      simp [view] at this
  obtain ⟨legal,room,-,-⟩ := checked
  have adds : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend z else ok 0#i64) = ok a := by
    cases arm with
    | true => exact added (arch.mp rfl)
    | false => rw [zero (by simpa using arch)]; rfl
  have legal : MachoLink.Reloc.legal (view c j p start).arch (pair pl.val wd.val t (.section_ j) a.val) = true := legal
  change Ready arm C o q routes place data z (Wanted (fun t => t) (view c j p start) st (pair pl.val wd.val t (.section_ j) a.val))
  exact .within paired adds at_ wide name_ finds ends legal room from_ sec goes

#print axioms away_symbol
#print axioms away_section
#print axioms symbol_pair_ready
#print axioms section_pair_ready

end MachoRelocPairReady
