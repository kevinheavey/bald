import SystemLinkOfferRows
import LinkEvaluate

/-! A small link for the examples of `SystemNames`: two objects and a library. The command names them in the order `one`, `library`, `two`, and `two` is loaded first, like a
member of an archive in a group. Both objects have the COMDAT group `k` with a definition of `h`. -/
namespace SystemNamesLink
open SystemLink
open CoreLink (Summary)

def place (n : Nat) (name : String) : Contribution := ⟨n,name,1,6,1,8,0,0,.empty,#[]⟩
def sections : Array Contribution := #[⟨0,"",0,0,1,0,0,0,.empty,#[]⟩,place 1 ".text",place 2 ".text.h"]
private def none_ : InputSymbol := ⟨"",0,0,0,.undefined,0,0,0⟩

/-- A weak `f` and `w`, 4 bytes of COMMON storage `c`, a use of `p`, and the second copy of `h`. -/
def one : ObjectFile := { (default : ObjectFile) with
  path := "one.o"
  machine := .x86
  sections := sections
  symbols := #[none_,⟨"f",2,2,0,.inside 1,0,1,0⟩,⟨"w",2,2,0,.inside 1,1,1,0⟩,⟨"c",1,1,0,.common,4,4,0⟩,⟨"p",1,0,0,.undefined,0,0,0⟩,⟨"h",1,2,0,.inside 2,0,1,0⟩]
  comdats := [⟨"k",[2]⟩] }

/-- A strong `f`, a weak `w`, 8 bytes of `c` with a larger alignment, and the first copy of `h`. -/
def two : ObjectFile := { (default : ObjectFile) with
  path := "two.o"
  machine := .x86
  sections := sections
  symbols := #[none_,⟨"f",1,2,0,.inside 1,0,1,0⟩,⟨"w",2,2,0,.inside 1,1,1,0⟩,⟨"c",1,1,0,.common,16,8,0⟩,⟨"h",1,2,0,.inside 2,0,1,0⟩]
  comdats := [⟨"k",[2]⟩] }

/-- It defines `p` and also `f`, which the objects have. -/
def library : SharedFile := ⟨"libp.so",.x86,"libp.so",[],#[⟨"p",none,false,1,2,0,true,false,0,1,false,1,false⟩,⟨"f",none,false,1,2,0,true,false,8,1,false,1,false⟩],[],[],none,0,false,[]⟩

def request : Request := {}

def run : CoreLink.Result Choosing := do
  let c ← request.begin_
  let c ← c.load (.object two true (two.summary {}))
  let c ← c.load (.shared library true (library.summary {}))
  c.load (.object one true (one.summary {}))

/-- What the Lean linker has after it loaded the three files. -/
def chosen : Choosing := run.toOption.getD {}

attribute [local cbv_eval] Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashSet.insertMany_cons Std.HashSet.insertMany_nil Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity

set_option maxHeartbeats 1000000
set_option cbv.maxSteps 100000000
set_option maxRecDepth 100000

theorem loads : run.toOption.isSome = true := by cbv
theorem owners : ["f","w","c","p","h"].map chosen.owner =
    [(.regular 0 1,false),(.regular 0 2,true),(.common 8 16,false),(.shared 0 0,false),(.regular 0 4,false)] := by cbv

theorem settings : chosen.multiple = false := by cbv

private theorem tidy_one : Tidy.run one = .ok one := by rfl
private theorem tidy_two : Tidy.run two = .ok two := by rfl

/-- The files in the order in which they were loaded. Of the group `k`, the copy in `one` is lost. -/
theorem history : ∃ a b l m, chosen.History request.base [] [.object two a l,.shared library (library.summary {}),.object one b m] ∧
    (∀ n, l.contains n = false) ∧ ∀ n, m.contains n = (n == 2) := by
  obtain ⟨c,ran⟩ : ∃ c, run = .ok c := by
    have := loads
    cases h : run with
    | error => rw [h] at this; cases this
    | ok c => exact ⟨c,rfl⟩
  have is : chosen = c := by rw [chosen,ran]; rfl
  rw [is]
  unfold run at ran
  obtain ⟨c0,r0,ran⟩ := CoreLink.bind_ok.mp ran
  obtain ⟨c1,r1,ran⟩ := CoreLink.bind_ok.mp ran
  obtain ⟨c2,r2,r3⟩ := CoreLink.bind_ok.mp ran
  have h0 := (Request.begin_history r0).1
  obtain ⟨e1,i1,h1,_⟩ := Choosing.load_history h0 (supplied := {}) (x := .object two true (two.summary {})) rfl r1
  obtain ⟨e2,i2,h2,_⟩ := Choosing.load_history h1 (supplied := {}) (x := .shared library true (library.summary {})) rfl r2
  obtain ⟨e3,i3,h3,_⟩ := Choosing.load_history h2 (supplied := {}) (x := .object one true (one.summary {})) rfl r3
  cases e1 with
  | shared => cases i1
  | object t a l =>
  cases i1
  cases e2 with
  | object => cases i2
  | shared s u =>
  obtain ⟨rfl,rfl⟩ := i2
  cases e3 with
  | shared => cases i3
  | object o b m =>
  cases i3
  refine ⟨a,b,l,m,h3,?_,?_⟩
  · obtain ⟨tidy,lost⟩ := h3.groups [] two a l _ rfl
    cases Except.ok.inj (tidy_two.symm.trans tidy)
    refine fun n => Bool.eq_false_iff.mpr fun yes => ?_
    obtain ⟨before,g,after,split,_,seen⟩ := (lost n).mp (Std.HashSet.contains_iff_mem.mp yes)
    have : before = [] := by cases before with
      | nil => rfl
      | cons x xs => simp [two] at split
    subst this
    simp at seen
  · obtain ⟨tidy,lost⟩ := h3.groups [.object two a l,.shared library (library.summary {})] one b m [] rfl
    cases Except.ok.inj (tidy_one.symm.trans tidy)
    obtain ⟨tidy',_⟩ := h3.groups [] two a l _ rfl
    cases Except.ok.inj (tidy_two.symm.trans tidy')
    intro n
    rw [Bool.eq_iff_iff,Std.HashSet.contains_iff_mem,lost n,beq_iff_eq]
    constructor
    · rintro ⟨before,g,after,split,mem,_⟩
      have : g = ⟨"k",[2]⟩ := by
        have : g ∈ one.comdats := by rw [split]; simp
        simpa [one] using this
      subst this; simpa using mem
    · rintro rfl
      exact ⟨[],⟨"k",[2]⟩,[],rfl,by simp,.inl ⟨.object two two l,by simp,by simp [Entered.signatures,two]⟩⟩

theorem sorted : ∀ a b l m, Sorted request.base [.object two a l,.shared library (library.summary {}),.object one b m] := by
  refine fun a b l m => ⟨fun o ho => ?_,fun k s mem o ho => ?_⟩
  · simp only [Request.base,List.mem_toArray,List.mem_map] at ho
    obtain ⟨_,_,rfl⟩ := ho; rfl
  · simp only [List.mem_cons,reduceCtorEq,false_or,List.not_mem_nil,or_false] at mem
    cases mem
    obtain ⟨_,_,_,_,claim,_⟩ := ((library.summary_exact {}).1 o).mp ho
    exact ⟨_,claim⟩

#print axioms owners
#print axioms history
#print axioms sorted
end SystemNamesLink
