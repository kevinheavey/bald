import MachoProvide

/-! Where `_malloc`, `_x` and `_main` come from if a bundle is linked with libSystem and two dylibs, of which the first has `_x` only weakly. -/
open Aeneas Aeneas.Std Result bald_macho_dylib_plan
open MachoLink (Offered)
namespace MachoProvideExample
open MachoProvide

/-- The library of each name, and the marked ones. -/
abbrev State := (String → Option Nat) × (String → Bool)

def inst : provide.Providers State String Nat where
  has w n := ok ((w.1 n).isSome,w)
  set w n l := ok (Function.update w.1 n (some l),w.2)
  mark w n := ok (w.1,Function.update w.2 n true)
  is_marked w n := ok (w.2 n)
  unmark w n := ok (w.2 n,(w.1,Function.update w.2 n false))

theorem keeps : Keeps inst Prod.fst Prod.snd where
  has w _ := ⟨w,rfl,rfl,rfl⟩
  set _ _ _ := ⟨_,rfl,rfl,rfl⟩
  mark _ _ := ⟨_,rfl,rfl,rfl⟩
  marked _ _ := rfl
  unmark _ _ := ⟨_,rfl,rfl,rfl⟩

def copy : core.marker.Copy String := ⟨⟨fun x => ok x,fun x _ => ok x⟩⟩

def library (install : String) (names : Array MachoLink.LibraryExport) (position : Nat) : MachoLink.Linked :=
  { library := { (default : MachoLink.Library) with installName := install }, loading := .regular, names, position }

def inputs : MachoLink.Inputs := { linked := #[library "/usr/lib/libweak.dylib" #[⟨"_x",true,false⟩] 1,
  library "/usr/lib/libstrong.dylib" #[⟨"_x",false,false⟩,⟨"_y",false,false⟩] 2, library "/usr/lib/libSystem.B.dylib" #[⟨"_malloc",false,false⟩] 3] }

/-- Libraries count from 1. The program that loads the bundle is 100. -/
def code : MachoLink.Origin → Nat
  | .library k => k+1
  | _ => 100

/-- The program has `_main`, `_y` and, weakly, `_malloc`. -/
def loader : List (String × Offered) := [("_main",⟨⟨.main,false,false⟩,0⟩),("_y",⟨⟨.main,false,false⟩,0⟩),("_malloc",⟨⟨.main,true,false⟩,0⟩)]

theorem names : ∃ w w', ((inputs.exports.map fun e => (id e.1,plain code e.2)).foldlM (fun w e => provide.offer copy inst w e.1 e.2.1 e.2.2) ((fun _ => none,fun _ => false) : State)) = ok w ∧
    (loader.map fun e => (id e.1,e.2.provider.weak)).foldlM (fun w e => provide.offer_loader copy inst w e.1 (code .main) e.2) w = ok w' ∧
    ["_x","_y","_malloc","_main","_z"].map w'.1 = [some 2,some 100,some 3,some 100,none] := by
  obtain ⟨w,run,are⟩ := library_is copy keeps (x := inputs) (id := id) Function.injective_id (code := code) rfl (w := ((fun _ => none,fun _ => false) : State)) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨w',run',are'⟩ := loaded_is copy keeps Function.injective_id are (loader := loader) (by simp [loader]) (by decide)
  refine ⟨w,w',run,run',?_⟩
  have is : ∀ n, w'.1 n = _ := fun n => (are' n).trans (by rw [MachoLink.offered_is])
  simp only [List.map_cons,List.map_nil,is]
  simp [inputs,library,MachoLink.Inputs.exports,MachoLink.provided,MachoLink.Inputs.provide,loader,code,Std.HashMap.ofList_cons,Std.HashMap.insertMany_cons,Std.HashMap.getElem_insert]

#print axioms names
end MachoProvideExample
