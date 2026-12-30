import MachoOfferList

/-! From what Bald collects to the stage `Exports` of the claim. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open MachoLink.Bald (Offering Selected)
open MachoLink.Meaning (Link Seen)
open MachoOfferSymbol MachoOfferList
open MachoOctets (octets octet)
namespace MachoOfferStage
variable {σ : Type} [Foreign σ] [Calls σ]

theorem name_inj {a b : Slice Std.U8} (h : nameOf a = nameOf b) : a = b := by
  rw [Slice.eq_iff]
  have back (l : List Std.U8) : CoreLink.letters (MachoLink.Image.letters (octets l)) = l.map UScalar.val := by
    unfold MachoLink.Image.letters
    rw [CoreLink.letters_exact]
    · simp [octets,octet,Function.comp_def]
    · intro c mem
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
      exact u.toBitVec.isLt
  have := congrArg CoreLink.letters h
  unfold nameOf at this
  rw [back,back] at this
  exact List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) this

/-- What else the file has to say about exports. Reading the command and the libraries, and writing the header and the tables, owe this. -/
structure Announced (input : ExportInputs) (out : Exports) (t : Offering) (x : Selected) (l : Link) (seen : Seen) (yes no : String → Bool)
    (passed : List MachoLink.Export) : Prop where
  picked : ∀ n, t.concealed n = false → MachoLink.Bald.picked l.job.options n = (yes n && !no n)
  /-- Bald hides the aliases that an object keeps to this image as if the command named them. -/
  hides : ∀ n, t.concealed n = true → no n = true
  shown : ∀ e, t.Lists x e → t.concealed e.name = false
  kind : seen.view.kind = 2 ↔ dylib input.mode = false
  base : seen.view.base = input.base.val
  /-- Exports that are passed on from libraries. -/
  passes : ∀ e ∈ passed, l.passes seen e
  all : ∀ r ∈ l.job.reexports, ∃ e ∈ passed, e.name = r.1
  /-- The names that libraries have as weak definitions. -/
  weak : ∀ n, (l.job.resolved.offered[n]?).any (·.provider.weak) = true → ∃ s ∈ input.dylib_weak_exports.keys, nameOf s = n
  header : (l.job.resolved.offered[Link.headerName]?).any (·.provider.weak) = false
  known : ∀ e, t.Lists x e → e.weak = false → (x.names e.name).isSome = true
  flags : out.strong_overrides.val ≠ [] → MachoLink.Image.bit seen.view.flags 15 = true ∧
    (seen.view.tables.toList.any (·.name == "chained fixups") = true ∨ ∀ s ∈ out.strong_overrides.val, nameOf s ∈ seen.view.strong)

private theorem passes_is {l : Link} {seen : Seen} {e : MachoLink.Export} (h : l.passes seen e) : Link.isPassed e = true := by
  unfold Link.passes at h
  unfold Link.isPassed
  split at h
  · simp [*]
  · exact h.elim

omit [Calls σ] in
/-- **What Bald collects is the list that the claim asks for.** -/
theorem listed {input : ExportInputs} {t : Offering} {x : Selected} {yes no : String → Bool} {out : Exports} {l : Link} {seen : Seen}
    {passed : List MachoLink.Export} (h : Collected input t x yes no out) (a : Announced input out t x l seen yes no passed) :
    t.Listed x l seen (out.exports.val.map (MachoOfferSymbol.seen input.base.val) ++ passed) where
  «only» e mem := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨f,there,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,y,n,lists | ⟨d,is⟩⟩ := h.own f there
      · exact .inl ⟨lists,by rw [a.picked _ (a.shown _ lists)]; simp only [MachoOfferSymbol.seen,y,n]; rfl⟩
      · exact .inr (.inl ⟨by rw [is],a.kind.mpr d,by rw [is,a.base]⟩)
    · exact .inr (.inr (a.passes e mem))
  all e lists pick := by
    rw [a.picked _ (a.shown _ lists),Bool.and_eq_true,Bool.not_eq_true'] at pick
    rcases h.all e lists pick.1 pick.2 with ⟨f,mem,called⟩ | ⟨d,rest⟩
    · exact .inl ⟨_,List.mem_append_left _ (List.mem_map_of_mem mem),called⟩
    · exact .inr ⟨a.kind.mpr d,rest⟩
  passed r mem := by
    obtain ⟨e,mem,is⟩ := a.all r mem
    exact ⟨e,List.mem_append_right _ mem,is⟩
  replaces e mem weak own offered := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨f,there,rfl⟩ := List.mem_map.mp mem
      obtain ⟨s,key,is⟩ := a.weak _ offered
      obtain rfl := name_inj is
      obtain ⟨_,_,_,lists | ⟨_,is⟩⟩ := h.own f there
      · have mem := h.replaces f there weak key (a.known _ lists weak)
        obtain ⟨flag,rest⟩ := a.flags (List.ne_nil_of_mem mem)
        exact ⟨flag,rest.imp_right fun h => h _ mem⟩
      · rw [is,a.header] at offered; cases offered
    · rw [passes_is (a.passes e mem)] at own; cases own
#print axioms listed
end MachoOfferStage
