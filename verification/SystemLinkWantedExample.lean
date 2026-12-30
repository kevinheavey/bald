import SystemLinkWanted

/-! An example for `serves_iff`: which of two rules a library with data for a tentative name follows. A library with a function of that name and one with
data come first, then an object with the tentative storage, then an `--as-needed` library that also has data. The first library's function was in force when
the storage came, so the storage is in force, and the last library stays. Without the first library, the second one's data is in force and the last one goes. -/
namespace SystemLink.Wanted.Example
open Std
open CoreLink (Offer Demand Summary offersOf winner)

def plain : Request := {}

/-- A library with one definition, of `x`. -/
def library (soname : String) (kind : Nat) : SharedFile :=
  ⟨soname,.x86,soname,[],#[⟨"x",none,false,1,kind,0,true,false,0,4,false,4,false⟩],[],[],none,0,false,[]⟩

/-- An object with tentative storage for `x`. -/
def storage : ObjectFile := {(default : ObjectFile) with path := "common.o", machine := .x86, symbols := #[default,⟨"x",1,1,0,.common,4,4,0⟩]}

theorem free : "x" ∉ plain.supplied.supplied := by
  rw [HashSet.mem_iff_contains,Request.supplied,HashSet.contains_ofList]
  decide
theorem mode : plain.supplied.lld = false := rfl

def made (soname : String) (m : Meets) : Summary Claim := ⟨soname,#[⟨"x",0,.shared m⟩],#[]⟩

theorem function_ : (library "libf.so" 2).summary plain.supplied = made "libf.so" .yields := by
  simp [SharedFile.summary,library,free,mode,SharedSymbol.meets,made]
theorem data (soname : String) : (library soname 1).summary plain.supplied = made soname .replaces := by
  simp [SharedFile.summary,library,free,mode,SharedSymbol.meets,made]
theorem name_ : definedNames "x" = ["x"] := by cbv
theorem common_ : storage.summary {} = ⟨"common.o",#[⟨"x",1,.common 4 4 false⟩],#[]⟩ := by
  simp [ObjectFile.summary,storage,ObjectFile.loses,name_]

/-- The files before the last library, with the first one or without. -/
def files (first : Bool) : List Entered :=
  (if first then [Entered.shared (library "libf.so" 2) (made "libf.so" .yields)] else []) ++
    [.shared (library "libd.so" 1) (made "libd.so" .replaces),.object storage storage {}]

private theorem claims_ (path : String) (c : Claim) (i : Nat) : Summary.claims ⟨path,#[⟨"x",i,c⟩],#[]⟩ "x" = [c] := rfl

private theorem quiet (e : Entered) (h : e.summary.demands = #[]) : Entered.asks "x" e = false := by simp [Entered.asks,h]

private theorem apart : shelters storage "x" = false := by decide +kernel

/-- What Bald knows of `x` before the last library. -/
theorem known (first : Bool) : (run plain.multiple plain.base plain.needs (files first) "x").2 =
    if first then {defined := true, supplied := some false, common := true} else {defined := true, replaced := true, supplied := some true} := by
  have start_ : start plain.base plain.needs "x" = (none,{}) := rfl
  have asks : Entered.asks "x" (.object storage storage {}) = false := quiet _ (by show (storage.summary {}).demands = _; rw [common_])
  have one (x : State) : step false "x" x (.shared (library "libf.so" 2) (made "libf.so" .yields)) = Wanted.library false x [.shared .yields] false := by
    show Wanted.library false x [.shared .yields] (Entered.asks _ _) = _
    rw [quiet _ rfl]
  have two (x : State) : step false "x" x (.shared (library "libd.so" 1) (made "libd.so" .replaces)) = Wanted.library false x [.shared .replaces] false := by
    show Wanted.library false x [.shared .replaces] (Entered.asks _ _) = _
    rw [quiet _ rfl]
  have three (x : State) : step false "x" x (.object storage storage {}) = object false x [.common 4 4 false] false false := by
    show object false x (Summary.claims (storage.summary {}) "x") _ _ = _
    rw [common_,claims_,asks,apart]
  unfold run
  rw [start_,show plain.multiple = false from rfl]
  cases first
  · rw [show files false = [.shared (library "libd.so" 1) (made "libd.so" .replaces),.object storage storage {}] from rfl]
    simp only [List.foldl_cons,List.foldl_nil,two,three]; decide
  · rw [show files true = [.shared (library "libf.so" 2) (made "libf.so" .yields),.shared (library "libd.so" 1) (made "libd.so" .replaces),.object storage storage {}] from rfl]
    simp only [List.foldl_cons,List.foldl_nil,one,two,three]; decide

/-- **The last library stays exactly if the first one, which has the name as a function, is there.** -/
theorem stays (first : Bool) : Choosing.Serves plain.multiple plain.base plain.needs (files first) (.shared (library "libe.so" 1) false ((library "libe.so" 1).summary plain.supplied)) ↔
    first = true := by
  have single : ∀ o ∈ ((library "libe.so" 1).summary plain.supplied).offers, o = ⟨"x",0,.shared .replaces⟩ := by
    rw [data]; simp [made]
  have there : (⟨"x",0,.shared .replaces⟩ : Offer Claim) ∈ ((library "libe.so" 1).summary plain.supplied).offers := by
    rw [data]; simp [made]
  have libraries : (files first).filterMap Entered.library? = (if first then [library "libf.so" 2] else []) ++ [library "libd.so" 1] := by
    cases first <;> rfl
  rw [serves_iff]
  · constructor
    · rintro ⟨_,no | ⟨o,mem,yes⟩⟩
      · cases no
      · cases single o mem
        rw [known] at yes
        cases first
        · simp [Known.wanted] at yes
        · rfl
    · rintro rfl
      refine ⟨by rw [libraries]; decide,.inr ⟨_,there,?_⟩⟩
      rw [known]; simp [Known.wanted,worth]
  · intro l s mem
    cases first <;> simp only [files,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false,Entered.shared.injEq,
      reduceCtorEq] at mem
    · obtain ⟨rfl,rfl⟩ := mem; exact (data _).symm
    · rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact function_.symm
      · exact (data _).symm
  · intro o mem l s there
    cases single o mem
    cases first <;> simp only [files,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false,Entered.shared.injEq,
      reduceCtorEq] at there
    · obtain ⟨rfl,rfl⟩ := there; exact Nat.le_refl 1
    · rcases there with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Nat.le_refl 1
  · intro o mem
    cases single o mem
    have : (files first).map Entered.summary = (if first then [made "libf.so" .yields] else []) ++ [made "libd.so" .replaces,⟨"common.o",#[⟨"x",1,.common 4 4 false⟩],#[]⟩] := by
      rw [← common_]; cases first <;> rfl
    rw [this]
    cases first <;> exact ⟨_,rfl⟩

#print axioms stays

end SystemLink.Wanted.Example
