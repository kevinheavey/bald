import WasmTabled
import WasmLinkBald

/-! `Selected.Fits` for the files as they are, from the same with the references that Bald adds. -/
open WasmLink WasmLink.Meaning CoreLink
namespace WasmReplay.Tabled
variable {g : ObjectFile → ObjectFile}

theorem makes_so (adds : Adds g) (l : Link) (k : SymbolKind) (z : String) : Link.makes {l with files := l.files.map g} k z = l.makes k z := by
  have sections : ∀ y, Link.section_ {l with files := l.files.map g} y = l.section_ y := fun y => by
    unfold Link.section_
    refine congrArg (l.listed.flatMap ·) (funext fun f => ?_)
    simp only [Array.getElem?_map,keeps_so adds]
    cases l.files[f]? with
    | none => rfl
    | some o => rcases adds o with e | ⟨j,e⟩ <;> simp only [Option.map_some,e]
  unfold Link.makes
  simp only [sections]

/-- **So what Bald selects with these references stands for the link without them.** -/
theorem fits_so (adds : Adds g) {l : Link} {x : Selected} (fits : x.Fits {l with files := l.files.map g}) (agreed : l.beyond = none) : x.Fits l where
  apart f k lf lk e := fits.apart f k (by simpa using lf) (by simpa using lk) e
  defined f i o s ho hs kind def_ := by
    have := fits.defined f i (g o) s (by simp [ho]) (by rw [adds.symbol (Array.getElem?_eq_some_iff.mp hs).1]; exact hs) kind (by rw [defines_so adds]; exact def_)
    rw [this]
    rcases adds o with e | ⟨j,e⟩ <;> rw [e]
    rfl
  undefined f i s h u := fits.undefined f i s (symbol_so adds h) u
  own f i s h k loc := fits.own f i s (symbol_so adds h) k loc
  chosen f i s c h k loc ch := fits.chosen f i s c (symbol_so adds h) k loc ch
  rest f i s h k loc ch := by
    have := fits.rest f i s (symbol_so adds h) k loc ch
    rwa [makes_so adds] at this
  agreed := agreed
  made f i lt := fits.made f i (by simpa using lt)

#print axioms fits_so
end WasmReplay.Tabled
