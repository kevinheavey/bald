import SystemExampleReadSecond
import SystemLinkOfferRows

/-! The two objects of `LinkShared` for the example of `SystemObjects`: the tables that the reader finds in them, and the link in which they are loaded in this order. -/
namespace SystemObjectsLink
open SystemLink LinkEvaluate LinkShared
open Relr.Elf.Objects (FileInfo Section Symbol readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def info1 : FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0x208,1,0,0,0⟩,⟨2,1,3,0x209,1,0,0,0⟩,⟨3,8,3,0x20a,1,0,0,0⟩,⟨4,2,0,0x1c0,72,5,1,24⟩,⟨5,3,0,0x20a,43,0,0,0⟩],4,
  #[⟨[],0,0,0,0,0⟩,⟨[95,115,116,97,114,116],1,0x10,0,0,0⟩,⟨[99],0x10000fff2,0x11,0,8,8⟩]⟩
def info2 : FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0x1f0,1,0,0,0⟩,⟨2,1,3,0x1f1,1,0,0,0⟩,⟨3,8,3,0x1f2,0,0,0,0⟩,⟨4,2,0,0x1c0,48,5,1,24⟩,⟨5,3,0,0x1f2,36,0,0,0⟩],4,
  #[⟨[],0,0,0,0,0⟩,⟨[102],1,0x10,0,0,0⟩]⟩

theorem read1 : readInfoAs 8 1 first = .ok info1 := by kernel_rfl
theorem read2 : readInfoAs 8 1 second = .ok info2 := by kernel_rfl

/-- What the two readers of the Lean linker agree on. -/
noncomputable def one := SystemExample.a
noncomputable def two := SystemExample.b

theorem symbols1 : one.symbols = #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"_start",1,0,0,.inside 1,0,0,0⟩,⟨"c",1,1,0,.common,8,8,0⟩] := rfl
theorem symbols2 : two.symbols = #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"f",1,0,0,.inside 1,0,0,0⟩] := rfl
theorem machines : one.machine = .x86 ∧ two.machine = .x86 := ⟨rfl,rfl⟩

def request : Request := {}
noncomputable def run : CoreLink.Result Choosing := do
  let c ← request.begin_
  let c ← c.load (.object one true (one.summary {}))
  c.load (.object two true (two.summary {}))
noncomputable def chosen : Choosing := run.toOption.getD {}

section
attribute [local cbv_eval] Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
theorem loads : run.toOption.isSome = true := by cbv
theorem owners : ["_start","c","f"].map chosen.owner = [(.regular 0 1,false),(.common 8 8,false),(.regular 1 1,false)] := by cbv
theorem settings : chosen.multiple = false := by cbv
end

theorem history : ∃ x y l m, chosen.History request.base [] [.object one x l,.object two y m] ∧ (∀ n, l.contains n = false) ∧ ∀ n, m.contains n = false := by
  obtain ⟨c,ran⟩ : ∃ c, run = .ok c := by
    have := loads
    cases h : run with
    | error => rw [h] at this; cases this
    | ok c => exact ⟨c,rfl⟩
  have is : chosen = c := by rw [chosen,ran]; rfl
  rw [is]
  unfold run at ran
  obtain ⟨c0,r0,ran⟩ := CoreLink.bind_ok.mp ran
  obtain ⟨c1,r1,r2⟩ := CoreLink.bind_ok.mp ran
  have h0 := (Request.begin_history r0).1
  obtain ⟨e1,i1,h1,_⟩ := Choosing.load_history h0 (supplied := {}) (x := .object one true (one.summary {})) rfl r1
  obtain ⟨e2,i2,h2,_⟩ := Choosing.load_history h1 (supplied := {}) (x := .object two true (two.summary {})) rfl r2
  cases e1 with
  | shared => cases i1
  | object o x l =>
  cases i1
  cases e2 with
  | shared => cases i2
  | object o y m =>
  cases i2
  have none_ : ∀ {b : ObjectFile} {d : Std.HashSet Nat} {seen}, b.comdats = [] → (∀ n, n ∈ d ↔ Choosing.Lost seen b.comdats n) → ∀ n, d.contains n = false := by
    intro b d seen empty is n
    refine Bool.eq_false_iff.mpr fun yes => ?_
    obtain ⟨before,g,after,split,_⟩ := (is n).mp (Std.HashSet.contains_iff_mem.mp yes)
    rw [empty] at split
    simp at split
  obtain ⟨tidy1,lost1⟩ := h2.groups [] one x l _ rfl
  obtain ⟨tidy2,lost2⟩ := h2.groups [.object one x l] two y m [] rfl
  exact ⟨x,y,l,m,h2,none_ (by cases tidy1; rfl) lost1,none_ (by cases tidy2; rfl) lost2⟩

theorem sorted (x l y m) : Sorted request.base [.object one x l,.object two y m] :=
  ⟨fun o ho => by simp only [Request.base,List.mem_toArray,List.mem_map] at ho; obtain ⟨_,_,rfl⟩ := ho; rfl,fun _ _ mem => by simp at mem⟩

#print axioms owners
#print axioms history
end SystemObjectsLink
