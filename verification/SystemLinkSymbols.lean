import SystemLinkInput

/-! What the reference reads from the symbol table of a shared library. -/
namespace SystemLink
open Relr.Elf Relr.Elf.Objects
open CoreLink (bind_ok require_ok)

/-- The value, if there is one. -/
def given {α ε : Type} : Except ε (Option α) → Option α
  | .ok z => z
  | .error _ => none

theorem filterMapM_ok {α β : Type} {g : α → CoreLink.Result (Option β)} : ∀ {xs : List α} {ys : List β}, xs.filterMapM g = .ok ys →
    (∀ x ∈ xs, ∃ z, g x = .ok z) ∧ ys = xs.filterMap fun x => given (g x)
  | [], ys, h => by cases h; exact ⟨fun _ h => (nomatch h),rfl⟩
  | x :: xs, ys, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨z,one,h⟩ := bind_ok.mp h
    have head : given (g x) = z := by rw [one]; rfl
    cases z with
    | none =>
      obtain ⟨each,rfl⟩ := filterMapM_ok h
      exact ⟨List.forall_mem_cons.mpr ⟨⟨_,one⟩,each⟩,by rw [List.filterMap_cons,head]⟩
    | some z =>
      obtain ⟨rest,run,h⟩ := bind_ok.mp h
      obtain ⟨each,rfl⟩ := filterMapM_ok run
      cases h
      exact ⟨List.forall_mem_cons.mpr ⟨⟨_,one⟩,each⟩,by rw [List.filterMap_cons,head]⟩

/-- Each symbol of the library comes from its own place in the table, in the same order. -/
theorem SharedFile.contents_ok {m : Machine} {b : ByteArray} {f : FileInfo} {symbols versions} (ok : contents m b f = .ok (symbols,versions)) :
    ∃ (dyn strings : Section) (defs needs : List (Nat × String)),
      let find := fun kind => f.sections.toList.find? (·.kind == kind)
      let at_ := symbolAt m b f defs needs (find 0x6fffffff)
      find 6 = some dyn ∧ f.sections[dyn.link]? = some strings ∧
      (find 0x6ffffffd).elim (pure []) (versionDefs m.read b strings) = .ok defs ∧
      (find 0x6ffffffe).elim (pure []) (versionNeeds m.read b strings) = .ok needs ∧
      ((find 0x6fffffff).all fun v => v.size == 2*f.symbols.size && v.start+v.size ≤ b.size) ∧
      (∀ i ∈ (List.range f.symbols.size).tail, ∃ z, at_ i = .ok z) ∧
        symbols.toList = (List.range f.symbols.size).tail.filterMap (fun i => given (at_ i)) ∧ versions = defs.map (·.2) := by
  unfold contents at ok
  dsimp only at ok
  cases hd : f.sections.toList.find? (·.kind == 6) with
  | none => rw [hd] at ok; cases ok
  | some dyn =>
    rw [hd] at ok
    cases hs : f.sections[dyn.link]? with
    | none => simp only [hs] at ok; cases ok
    | some strings =>
      simp only [hs] at ok
      obtain ⟨defs,h1,ok⟩ := bind_ok.mp ok
      obtain ⟨needs,h2,ok⟩ := bind_ok.mp ok
      obtain ⟨_,h3,ok⟩ := bind_ok.mp ok
      obtain ⟨list,run,ok⟩ := bind_ok.mp ok
      cases ok
      obtain ⟨each,is⟩ := filterMapM_ok run
      exact ⟨dyn,strings,defs,needs,hd,hs,h1,h2,require_ok.mp h3,each,is,rfl⟩

#print axioms SharedFile.contents_ok

end SystemLink
