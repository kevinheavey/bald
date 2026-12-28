import DriverStrongHome

/-! The only use of f is a relocation in caller.o. Its undefined row and
the definition have different symbol indices. The name is absent from the roots. -/
namespace DriverStrongHome.Examples
open SystemLink SystemLink.Meaning SystemLink.Stages

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 10000000

private def call : Reloc := {offset := 1,code := 2,symbol := 1,addend := -4}

private def text : Contribution :=
  {index := 1,name := ".text",kind := 1,flags := 6,align := 1,size := 5,stride := 0,link := 0,
   data := ⟨#[0xe8,0,0,0,0]⟩,relocs := #[call]}

private def ref : InputSymbol :=
  {name := "f",binding := 1,kind := 2,visibility := 0,location := .undefined,value := 0,size := 0}

private def caller : ObjectFile :=
  {(default : ObjectFile) with
    path := "caller.o",machine := .x86,sections := #[default,text],
    symbols := #[default,ref]}

private def provider : ObjectFile :=
  {(default : ObjectFile) with
    path := "provider.o",machine := .x86,
    sections := #[default,{text with data := ⟨#[0x90,0x90,0xc3,0x90,0x90]⟩,relocs := #[]}],
    symbols := #[default,{ref with name := "local",binding := 0,location := .inside 1},
      {ref with location := .inside 1,value := 2,size := 1}]}

private def p : Selection :=
  {options := {fixed := true},atoms := #[⟨0,text⟩,⟨1,provider.sections[1]!⟩],named := {0,1},
   link := {bases := #[1,3],source := {
     files := #[caller,provider],names := #[#[none,some 0],#[none,none,some 0]],
     globals := #[{name := "f",owner := .regular 1 2,regular := true,strong := true}],
     index := {("f",0)}}}}

private def b : Binding := ⟨#[caller,provider],{("f",(1,2))}⟩

private def chosen : Chosen :=
  {files := [("caller.o",0),("provider.o",0)],homes := b.homes,
   kept := {(("caller.o",0),1),(("provider.o",0),1)}}

private theorem strong : Strong b.files "f" 1 2 :=
  ⟨by decide,by decide +kernel,rfl,rfl,.inl ⟨1,rfl⟩⟩

private theorem providerOnly {f j : Nat} (s : Strong p.link.source.files (p.link.name 0) f j) :
    f = 1 ∧ j = 2 := by
  have hf : f < 2 := s.file
  have bind := s.binding
  have loc := s.defined
  have hj := s.row
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact absurd bind (by decide +kernel)
    · change (∃ n, Location.undefined = .inside n) ∨ Location.undefined = .absolute at loc
      simp at loc
  · change j < 3 at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact absurd bind (by decide +kernel)
    · exact absurd bind (by decide +kernel)
    · exact ⟨rfl,rfl⟩

private theorem bound : Bound p b 0 := by
  refine ⟨rfl,⟨1,2,rfl,strong⟩,⟨1,2,?_⟩,?_⟩
  · exact ⟨by simp [b,Std.HashMap.singleton_eq_insert,show p.link.name 0 = "f" from rfl],
      strong,by decide,by decide +kernel,rfl,rfl,by decide +kernel,by cbv⟩
  · intro f j g s a d
    obtain ⟨rfl,rfl⟩ := providerOnly a
    obtain ⟨rfl,rfl⟩ := providerOnly d
    exact ⟨rfl,rfl⟩

private theorem uses : chosen.uses p = [(0,call)] := by cbv

private theorem used : chosen.used p = [0] := by
  unfold Chosen.used
  rw [uses]
  cbv

theorem passes : chosen.moved p = [] := by
  apply moved (b := b) rfl
  intro k hk
  rw [used,List.mem_singleton] at hk
  exact hk.symm ▸ bound

theorem remote :
    0 ∈ chosen.used p ∧ 0 ∉ chosen.moved p ∧
    ∃ g j, g ≠ 0 ∧ p.link.definition 0 = some (g,p.link.source.files[g]!.symbols[j]!) ∧
      b.winners[p.link.name 0]? = some (g,j) ∧
      chosen.homes[p.link.name 0]? = some (b.read (g,j)) := by
  refine crossFile (r := call) (by rw [uses]; exact .head _) (by decide) (by decide +kernel) rfl rfl ?_ rfl bound rfl
  intro j hj bind _
  change j < 2 at hj
  by_cases zero : j = 0
  · subst j
    exact absurd bind (by decide +kernel)
  change j = 1
  omega

private theorem providerHome : chosen.homes["f"]? = some (.inside ("provider.o",0) 1 2) := by
  simp [chosen,b,Binding.homes,Std.HashMap.singleton_eq_insert]
  rfl

example : chosen.homes["f"]? = some (.inside ("provider.o",0) 1 2) := providerHome

-- Changing only the reported homes leaves the relocation and its key unchanged.
private theorem movedWith (homes : Std.HashMap String Home)
    (wrong : (homes["f"]? != some (.inside ("provider.o",0) 1 2)) = true) :
    {chosen with homes}.moved p = [0] := by
  have keys : {chosen with homes}.used p = [0] := used
  have home : Chosen.homeIn p (Chosen.units p) 0 = .inside ("provider.o",0) 1 2 :=
    Option.some.inj (bound.homeIn.symm.trans providerHome)
  unfold Chosen.moved
  simp only [keys,List.filter_cons,home,show p.link.name 0 = "f" from rfl,wrong,
    ite_true,List.filter_nil]

-- Follow the caller's undefined row instead of the provider's definition.
example : {chosen with homes := {b with winners := {("f",(0,1))}}.homes}.moved p = [0] :=
  movedWith _ (by simp [Binding.homes,Std.HashMap.singleton_eq_insert]; decide +kernel)

-- The right section and offset in the wrong file still fail.
example : {chosen with homes := {("f",Home.inside ("caller.o",0) 1 2)}}.moved p = [0] :=
  movedWith _ (by simp [Std.HashMap.singleton_eq_insert])

example : {chosen with homes := {("f",Home.inside ("provider.o",0) 1 0)}}.moved p = [0] :=
  movedWith _ (by simp [Std.HashMap.singleton_eq_insert])

-- Removing the winner entirely cannot hide the relocation.
example : {chosen with homes := {}}.moved p = [0] :=
  movedWith _ (by simp)

-- A second definition at the same offset defeats positional uniqueness.
example : ¬ (∀ f j g s, Strong #[provider,provider] "f" f j →
    Strong #[provider,provider] "f" g s → f = g ∧ j = s) := by
  intro unique
  have first : Strong #[provider,provider] "f" 0 2 :=
    ⟨by decide,by decide +kernel,rfl,rfl,.inl ⟨1,rfl⟩⟩
  have second : Strong #[provider,provider] "f" 1 2 :=
    ⟨by decide,by decide +kernel,rfl,rfl,.inl ⟨1,rfl⟩⟩
  exact Nat.zero_ne_one (unique 0 2 1 2 first second).1

end DriverStrongHome.Examples
