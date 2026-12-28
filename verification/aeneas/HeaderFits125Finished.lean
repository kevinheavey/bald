import HeaderFits125Sections
import LayoutFinished

open Aeneas Aeneas.Std Result
namespace HeaderFits125
open SystemLink.Stages (LayoutInput LayoutResult LayoutImage)
open LoadStage HeaderHandover LayoutFinished
open LayoutHeaders (leader)
variable {σ : Type} [bald_output_header_layout.Foreign σ]

variable {x : Layout (σ := σ)} {u : LayoutInput} {v : LayoutResult}
  {before final_ : Slice Step.Section}

/-- The three special-section fields of LayoutFinished.Fits. -/
structure Special (before final_ : Slice Step.Section) (l : Headers) (lead : List (Nat × Nat)) : Prop where
  named : ∀ kind ∈ LayoutImage.leading, (lead.filter (·.1 == kind)).map (·.2) = (leader l kind).toList.map (·.val)
  live : ∀ kind ∈ LayoutImage.leading, ∀ id, leader l kind = some id → ∃ s, final_.val[id.val]? = some s ∧ loaded s
  property : ∀ id, l.gnu_property_sec = some id → ∃ s, before.val[id.val]? = some s ∧ s.sh_type.val = 7 ∧ 0 < s.size.val ∧ s.align.val = 8

theorem special (k : Kept x before final_) (h : valid x u v) :
    Special before final_ (writer x (source x .properties)) (v.lead u) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  have sel (r : Role) := h.2 r (by cases r <;> simp)
  have plan (r : Role) : check (rows x) (order x) (u.extras.zip v.seats) r ((source x r).map number).isSome := by
    have eq : ((source x r).map number).isSome = (requests x).enabled r := by
      cases r <;> simp [source,requests,Requests.enabled]
    rw [eq]; exact Requests.checked h.1 r
  have key (r : Role) : leader (writer x (source x .properties)) r.kind = source x r := by
    cases r with
    | dynamic => exact HeaderSections.dynamic_is x _
    | interpreter => exact HeaderSections.interpreter_is x _
    | properties => rfl
    | frameIndex => rfl
  refine ⟨?_,?_,?_⟩
  · intro kind known
    obtain ⟨r,rfl⟩ := covers known
    rw [key]
    have a := agree (plan r) (sel r)
    rw [Option.toList_map] at a
    exact a
  · intro kind known id picked
    obtain ⟨r,rfl⟩ := covers known
    rw [key] at picked
    have f := sel r
    rw [picked,Option.map_some] at f
    obtain ⟨s,at_,tagged⟩ := selected f
    rw [← k.last,List.getElem?_map] at at_
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp at_
    simp only [titled,Bool.and_eq_true] at tagged
    exact ⟨t,ht,(allocated_bit t).mpr tagged.1⟩
  · intro id picked
    change source x .properties = some id at picked
    have f := sel .properties
    have c := plan .properties
    rw [picked,Option.map_some] at f c
    obtain ⟨s,at_,tagged⟩ := selected f
    obtain ⟨p,t,_,_,pt,_,pos,shape,unique⟩ := active c
    rw [← unique _ s at_ tagged] at pt
    obtain rfl := Option.some.inj (pt.symm.trans at_)
    have early := k.notes _ _ pt tagged
    rw [List.getElem?_map] at early
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp early
    exact ⟨z,hz,(shape rfl).1,pos,(shape rfl).2⟩

/-- Only the bounds and count from Fits remain. -/
structure Limits (l : Headers) : Prop where
  align : ∃ k < 47, l.load_align.val = 2 ^ k
  loads : ∀ s ∈ l.segments.val, s.paddr = s.vaddr ∧ s.vaddr.val + s.memsz.val < 2 ^ 47 ∧ s.filesz.val ≤ s.memsz.val ∧
    s.offset.val < 2 ^ 47 ∧ ∃ k < 47, s.align.val = 0 ∨ s.align.val = 2 ^ k
  relro : ∀ r, l.relro = some r → r.offset.val < 2 ^ 47 ∧ r.addr.val + r.size.val < 2 ^ 47
  tls : ∀ t, l.tls = some t → t.paddr = t.vaddr
  frames : ∀ id : Std.U32, l.sframe_sec = some id → id.val < l.outsecs.val.length
  small : l.segments.val.length + l.note_segments.val.length + l.outsecs.val.length < 2 ^ 31
  planned : l.phnum.val = HeaderKinds.total l + l.spare_program_headers.val
  few : l.phnum.val < 2 ^ 16

theorem fits (k : Kept x before final_) (h : valid x u v)
    (b : Limits (writer x (source x .properties))) :
    Fits before final_ (writer x (source x .properties)) (v.lead u) := by
  have s := special k h
  exact ⟨b.align,b.loads,b.relro,b.tls,b.frames,b.small,b.planned,b.few,s.named,s.live,s.property⟩

open LayoutStage OrdinaryStage LayoutOrdinary

/-- In the ordinary path Carried.outputs supplies the final identities.
Only the earlier note contents still have to survive assignment. -/
theorem delivered {o : bald_layout_default_addresses.Options} {r : bald_layout_default_addresses.Relro}
    {ids : Slice LoadBody.Id} {a : BaldStage.Addresses} {page : Nat}
    (w : HeaderSections.Whole x) (c : Carried u.setting o r before final_ ids x a v.image)
    (same : a.outputs = final_.val.map staged) (alone : Alone a) (paged : Paged a page)
    (early : ∀ (j : Nat) s, (final_.val.map row)[j]? = some s → titled .properties s → (before.val.map row)[j]? = some s)
    (h : valid x u v) (b : Limits (writer x (source x .properties))) :
    let l := writer x (source x .properties)
    bald_output_header_layout.of x = ok (HeaderSections.passed x (source x .properties)) ∧
      ∃ ph, bald_output_program_headers.program_headers l = ok (.Ok ph) ∧
        (LayoutHeaders.Shows v.image ph.val → Passed u.setting o r before final_ ids l a ph.val v.image (v.lead u)) := by
  have run := identity w h
  obtain ⟨found,call,_,use⟩ := carried w c same alone paged
  have sameCall := call.symm.trans run
  rw [ok.injEq] at sameCall
  have eq : found = source x .properties :=
    congrArg (fun l : From.Headers => l.gnu_property_sec) sameCall
  subst found
  have last : final_.val.map row = rows x := by
    let project (s : Out.Section) : Row :=
      ⟨NameBytes.bytes s.name,s.flags.val,s.sh_type.val,s.size.val,s.align.val⟩
    have e := congrArg (List.map project) (same.symm.trans c.outputs)
    simp only [writer,given,HeaderSections.passed,written,over,Slice.from_val,List.map_map] at e
    exact e
  have k : Kept x before final_ := ⟨last,fun j s at_ title => by
    rw [← last] at at_
    exact early j s at_ title⟩
  exact ⟨run,use _ (fits k h b)⟩

#print axioms fits
#print axioms delivered
#print axioms special
end HeaderFits125
