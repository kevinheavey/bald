import MachoRelocReady

/-! **Calls of the stubs that pass on a selector** (`_objc_msgSend$...`). The claim takes such a name for a symbol of a file that the Lean linker makes, with one stub
after the other. Bald has the stubs in a table. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site Resolved Rule Numbering rule implicit)
namespace MachoRelocStub
open MachoRelocNames MachoRelocBytes MachoRelocShape MachoRelocApply MachoRelocKinds MachoRelocWorld MachoRelocRuns MachoRelocLookups MachoRelocSpots MachoRelocReady
open MachoRelocPairs (row Says)
open MachoTargets (Object Sect Entry type shared external number entry entry_is)
open MachoRelocAsks (Sends)
open MachoRelocSites (symbol seek symbol_is)
open MachoRelocSelector (at_)
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f : Nat} {x : Object} {n : Numbering}
  {i : Std.U32} {j : Nat} {y : Entry} {id : bald_macho_names.NameId} {file : MachoLink.ObjectFile} {s : MachoLink.Symbol} {d : Resolved} {r : MachoTargets.Info}

/-- **The table of stubs**: each is where the image has the one that the Lean linker made, and no other table has the name. -/
def Passes (C : RelocContext) (w : World) : Prop := ∀ id t, w.sel.names (w.text id) = some (.selector t) →
  ∃ u, entry C.imports.objc_stub id = some u ∧ Low u ∧ entry C.imports.weak_stub id = none ∧
    ∀ h i offset b, MachoLink.Bald.Sense.Is w.sel w.l (.selector t) h → w.l.pieces.of w.l.job.resolved h = some (i,offset) → w.im.at i = some b → u.val = b+offset

/-- What Bald answers about a call of such a stub, if it takes the stub for the symbol's address. -/
theorem selector_law (known : Known C w o f x) (named : Named C w o f x i j y id file s) (passes : Passes C w) (out : shared y) {t : String}
    (selector : w.sel.names s.name = some (.selector t)) (ext : external r) (is : number r = i.val)
    (res : (own w f o i s 0).symbol j = some d) (ordinary : d.descriptor = false) (undefined : type y ≠ 7) {addend : Int} :
    ∃ u found, symbol r = ok (some i) ∧ seek C o r (some i) = ok found ∧
      let names : bald_macho_reloc.Site := ⟨C,o,r,⟨some i,found⟩⟩
      bald_macho_reloc_field.Names.imported Names names = ok false ∧ bald_macho_reloc_field.Names.weak_stub Names names = ok none ∧
      bald_macho_reloc_field.Names.selector_stub Names names = ok (some u) ∧ Symbol (at_ Names u) names (own w f o i s 0) j d .call addend := by
  obtain ⟨u,has,low,weak_,at_place⟩ := passes id t (by rw [named.same.text]; exact selector)
  obtain ⟨-,stub_,-,-,home⟩ := MachoLink.Bald.resolve_is res
  have key : MachoLink.Bald.key s o.val i.val = .name (w.text id) := by
    unfold MachoLink.Bald.key; rw [ite_eq_left (named.same.external.mpr out),named.same.text]
  -- The claim's address of the stub.
  have found_ : w.l.job.resolved.home (w.l.job.resolved.referent f j) ≠ .missing := fun h => by rw [h] at home; exact home
  obtain ⟨h,sense,means⟩ := (known.tables.fits.names f o.val file j s named.same.object named.same.file named.same.symbol (named.same.external.mpr out) found_).resolve_left named.same.used
  rw [selector] at sense
  cases sense
  have image : d.home = .image u.val := by
    obtain ⟨g,k,a,made,at_,rest⟩ := means
    rw [at_] at home
    obtain ⟨q,offset,b,of_,there,is,_⟩ := home
    rw [is,at_place _ q offset b ⟨g,k,a,made,rfl,rest⟩ of_ there]
  have no_import : ¬∃ origin, w.sel.names (w.text id) = some (.import_ origin) := by
    rw [named.same.text,selector]; rintro ⟨_,h⟩; cases h
  have stubless : d.stub = none := by
    rw [stub_]
    unfold MachoLink.Bald.Assigned.choice
    rw [key]
    simp only [known.cells.stub id,no_import,ite_false,weak_]
    rfl
  obtain ⟨b,contains,imports⟩ := known.tables.imports id
  have b_ : b = false := by simpa using fun h => no_import (imports.mp h)
  subst b_
  obtain ⟨m,named',yes,_⟩ := symbol_is r
  obtain ⟨m,rfl,vm⟩ := yes ext
  cases (UScalar.eq_of_val_eq (vm.trans is) : m = i)
  have imports_ : RelocContext.import_name C o i = ok none := by
    obtain ⟨obj,sym,_,_⟩ := named.row
    obtain ⟨abs,absolute,_⟩ := MachoTargets.absolute_is y
    obtain ⟨def_,defined,_⟩ := MachoTargets.defined_is y
    replace obj : C.objects.val[o.val]? = some x := obj
    rw [← MachoTargets.wide] at obj sym
    simp only [RelocContext.import_name,bald_macho_ids.ObjectId.index,bind_ok,MachoTargets.at_slice obj,bald_macho_ids.SymbolId.index,MachoTargets.at_vec sym,defined,absolute,
      RelocContext.symbol_name,bald_macho_ids.InputSymbolId.new,named.called,contains]
    cases def_ <;> cases abs <;> simp
  have found : ∃ g : Found, seek C o r (some i) = ok g ∧ (g = .Nothing ∨ ∃ v, g = .Address v) := by
    have first : core.option.Option.and_then bald_macho_reloc.Site.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleSymbolIdOptionNameId (some i) (C,o) = ok none := by
      simp only [core.option.Option.and_then]
      exact imports_
    unfold seek
    rw [first,bind_ok]
    obtain ⟨a,run,-⟩ := MachoRelocEnds.agree_symbol known.tables.tidy named.row ext is
    simp only [run,bind_ok]
    cases a with
    | none => exact ⟨.Nothing,by simp [core.option.Option.map_or],.inl rfl⟩
    | some v => exact ⟨.Address v,by simp [core.option.Option.map_or,P.Insts.CoreOpsFunctionFnOnceTupleU64Found]; rfl,.inr ⟨v,rfl⟩⟩
  obtain ⟨g,sought,kind⟩ := found
  refine ⟨u,g,named',sought,?_,?_,?_,?_⟩
  · rcases kind with rfl | ⟨v,rfl⟩ <;> simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.imported]
  · exact (stub_is known.tables.tidy.weak_stub named.row named.called).trans (by rw [stub,ite_eq_left out,weak_])
  · exact (stub_is known.tables.tidy.objc_stub named.row named.called).trans (by rw [stub,ite_eq_left out,has])
  have none_ (a : Int) := plain_is (behind := 0) named.same named.placed known.strings (fun seven => absurd seven undefined) (fun h => undefined h.1.1) a
  have apart_ (a : Int) : (own w f o i s 0).apart j a = none := by
    simp only [own,here,MachoLink.Meaning.Link.context]
    rw [none_ a]; rfl
  constructor
  case known => exact res
  case plain => rfl
  case imported => simp [at_,image]
  case address => rw [image]; exact ⟨u,rfl,rfl,low⟩
  case apart =>
    intro a _
    refine ⟨none,rfl,by simp,?_⟩
    rw [image]
    change ((u.val : Int)+a.val) = (own w f o i s 0).offset j u.val a.val
    rw [Context.offset,apart_]; rfl
  case start => exact apart_ 0
  case ordinary => exact fun _ => ordinary
  case stub =>
    intro _
    refine ⟨rfl,?_⟩
    rw [ite_eq_right (by rw [image]; simp)]
    exact ⟨none,rfl,by rw [stubless]; rfl,by simp⟩
  case slot => exact nofun
  case thread => exact nofun
  case relaxed => rintro (⟨h,_⟩ | ⟨h,_⟩) <;> cases h

variable {z : PairedRelocation} {fx : MachoLink.Fixup} {place : section.Place} {data : Slice Std.U8} {q : bald_macho_ids.InputSectionId} {routes : Bool} {st : Site}
  {ru : Rule} {via : Int → Int} {relocs : alloc.vec.Vec MachoTargets.Info}

theorem arm_selector_ready (known : Known C w o f x) (named : Named C w o f x i j y id file s) (passes : Passes C w) (out : shared y) {t : String}
    (selector : w.sel.names s.name = some (.selector t)) (undefined : type y ≠ 7) (call : fx.kind.code = 2)
    (told : Says n (alloc.vec.Vec.deref relocs) z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val) (fits : place.output.val+fx.offset < 2^64)
    (arm : (own w f o i s 0).arch ≠ .x64) (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (is : number z.reloc = i.val)
    (sound : Sound (own w f o i s 0) st data fx j ru d) (address : st.address = place.output.val+fx.offset)
    (sends : ∀ p : Std.U64, p.val = place.output.val+fx.offset → Sends C o q routes z.index p via) :
    Ready true C o q routes place data z (Wanted via (own w f o i s 0) st fx) := by
  obtain ⟨a,g,added,-,placed_,shape,at_,kind,width,addend,out_,-,names⟩ := single_is (arch := (own w f o i s 0).arch) told alone low fits checked.alone
  rw [target] at names shape
  obtain ⟨ext,-⟩ := names_is names
  generalize fx.kind.pcrel = b at shape
  subst shape
  obtain ⟨legal,room,-,-⟩ := checked
  rcases arm_kinds arm sound.rule legal with ⟨entry,four,-⟩ | ⟨pointer,rfl⟩
  · have two : g.kind.val = 2 := call
    have rule_ : ru = ⟨.call,.branch,false⟩ := by
      rcases entry with ⟨k,rfl⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ <;> first | rfl | omega
    subst rule_
    obtain ⟨u,found,name_,finds,imported,weak_,stub_,sym⟩ := selector_law known named passes out selector ext is sound.known (sound.needs.ordinary nofun) undefined (addend := g.addend.val)
    refine .arm rfl arm alone (added arm) name_ finds placed_ legal room (fun now v => ?_) (.code entry sym four (by rw [address,out_]; push_cast; rfl) (sound.arm arm) ?_)
      fun _ => sends g.place out_
    · exact MachoRelocSelector.arm64_selector Names (MachoRelocArm64.kind_is (by decide) two) imported (fun _ => ⟨rfl,weak_⟩) stub_
    · rw [← four]; exact sound.near
  · have two : g.kind.val = 2 := call
    omega

theorem x64_selector_ready (known : Known C w o f x) (named : Named C w o f x i j y id file s) (passes : Passes C w) (out : shared y) {t : String}
    (selector : w.sel.names s.name = some (.selector t)) (undefined : type y ≠ 7) (call : fx.kind.code = 2)
    (told : Says n (alloc.vec.Vec.deref relocs) z fx) (alone : z.pairing = .Single) (low : 0 ≤ z.reloc.r_address.val) (fits : place.output.val+fx.offset < 2^64)
    (x64 : (own w f o i s 0).arch = .x64) (checked : Checked (own w f o i s 0).arch data.val.length fx) (target : fx.target = .symbol j) (is : number z.reloc = i.val)
    (sound : Sound (own w f o i s 0) st data fx j ru d) (address : st.address = place.output.val+fx.offset) :
    Ready false C o q routes place data z (Wanted (fun t => t) (own w f o i s 0) st fx) := by
  obtain ⟨a,g,-,zero,placed_,shape,at_,kind,width,addend,out_,-,names⟩ := single_is (arch := (own w f o i s 0).arch) told alone low fits checked.alone
  cases zero x64
  rw [target] at names shape
  obtain ⟨ext,-⟩ := names_is names
  generalize fx.kind.pcrel = b at shape
  subst shape
  obtain ⟨legal,room,none_,-⟩ := checked
  have two : g.kind.val = 2 := call
  have rule_ := sound.rule
  rw [x64] at rule_
  rcases x64_kinds rule_ (x64 ▸ legal) with ⟨⟨past,entry⟩,four⟩ | ⟨pointer,rfl⟩
  · have both : ru = ⟨.call,.relative 4,false⟩ ∧ past = 4 := by
      rcases entry with ⟨k,_⟩ | ⟨k,rfl,rfl⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ | ⟨k,_⟩ <;> first | exact ⟨rfl,rfl⟩ | omega
    obtain ⟨rfl,rfl⟩ := both
    obtain ⟨u,found,name_,finds,imported,weak_,stub_,sym⟩ := selector_law known named passes out selector ext is sound.known (sound.needs.ordinary nofun) undefined
      (addend := MachoRelocX64.held g data 4)
    refine .x64 rfl x64 alone name_ finds placed_ legal room (fun now fresh => ?_)
      (.relative entry sym (sound.positive x64) (by rw [address,out_]; push_cast; rfl) four ⟨sound.thread x64,sound.load x64⟩)
    have room' : g.at.val+4 ≤ now.val.length := by rw [fresh.1,← four]; exact room
    exact MachoRelocSelector.x64_selector Names (MachoRelocArm64.kind_is (by decide) two) (MachoRelocX64.starts_is now g.at room') imported (fun _ => ⟨rfl,weak_⟩) stub_
  · omega

#print axioms selector_law
#print axioms arm_selector_ready
#print axioms x64_selector_ready

end MachoRelocStub
