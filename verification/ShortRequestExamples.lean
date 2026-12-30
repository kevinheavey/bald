import ShortRequestNames
import ShortVersionedExports

/-! An object requests f@P1. A provider exports f@P1 and f@@P2.
Only P2 is a default, so the two definitions compete for different names. -/
namespace Short.RequestExamples
open CoreLink (letters)

private def sym (name : String) (bind place : Nat) : Symbol :=
  {(default : Symbol) with name := letters name, bind, kind := 2, place}

private def client : Inputs :=
  #[{(default : Object) with symbols := #[default, sym "f@P1" 1 0]}]

private theorem old : ExplicitVersion "f@P1" "f@P1" "f" "P1" false :=
  ⟨by
    rw [String.splitOn,ite_eq_right (by decide)]
    repeat' (rw [String.splitOnAux]; repeat' first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    rfl,rfl,by decide,by decide,rfl,rfl⟩

private theorem reference : SystemLink.referenceName "f@P1" = "f@P1" := by
  unfold SystemLink.referenceName SystemLink.splitVersion
  rw [old.parts]
  rfl

private def chosen : SystemLink.Choosing := {
  order := #[.object 0], dropped := #[{}]
  files := #[{(default : SystemLink.ObjectFile) with
    machine := .x86, path := "client.o", symbols := #[default, ⟨"f@P1",1,2,0,.undefined,0,0,0⟩]}] }

private theorem plain_client : plainObjects client = client := by
  simp [plainObjects,client]
  refine ⟨client[0]!,?_,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  · rfl
  · simp [client]
    exact ⟨rfl,rfl⟩

private theorem same : RequestObjects client chosen.files := by
  refine ⟨by rw [plain_client]; rfl,?_⟩
  · rw [plain_client]
    intro f lt
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    refine ⟨rfl,?_,?_,?_⟩
    · intro s at_
      change some (default : Symbol) = some s at at_
      cases at_; rfl
    · intro i s row ne
      have lt := (Array.getElem?_eq_some_iff.mp row).1
      change i < 2 at lt
      obtain rfl : i = 1 := by omega
      change some (sym "f@P1" 1 0) = some s at row
      cases row
      exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩,(by decide +kernel),
        fun _ => congrArg letters reference,by intro e; cases e⟩
    · intro i s row ne defined
      have lt := (Array.getElem?_eq_some_iff.mp row).1
      change i < 2 at lt
      obtain rfl : i = 1 := by omega
      exact absurd rfl defined

private theorem listed : SystemLink.Loaded.object 0 ∈ chosen.order := Array.mem_of_getElem? (i := 0) rfl

/-- A real strong note, with no command roots, gives a nonlocal nonweak input symbol. -/
theorem needs_old : Needs client (letters "f@P1") := by
  have there : Mentioned chosen "f@P1" 0 1 :=
    ⟨listed,⟨by decide,by decide⟩,by decide⟩
  have asks : Insists chosen "f@P1" 0 1 := .inl ⟨rfl,by decide,reference⟩
  apply needs_from same (by decide) there _ asks
  intro o mo s ms _ weak
  rw [plain_client] at mo
  obtain ⟨f,lt,rfl⟩ := Array.mem_iff_getElem.mp mo
  change f < 1 at lt
  obtain rfl : f = 0 := by omega
  obtain ⟨i,li,rfl⟩ := Array.mem_iff_getElem.mp ms
  change i < 2 at li
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> cases weak

theorem old_note : ∃ m ∈ SystemLink.Resolved.notes chosen [], m.name = "f@P1" ∧ m.strong = true := by
  apply strong_note.mpr
  right
  have order : ∀ f < chosen.files.size, ∃ g, SystemLink.Loaded.object g ∈ chosen.order ∧ chosen.files[g]! = chosen.files[f]! := by
    intro f lt
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    exact ⟨0,listed,rfl⟩
  apply insists_from same order _ needs_old
  intro o mo s ms _ _
  rw [plain_client] at mo
  obtain ⟨f,lt,rfl⟩ := Array.mem_iff_getElem.mp mo
  change f < 1 at lt
  obtain rfl : f = 0 := by omega
  obtain ⟨i,li,rfl⟩ := Array.mem_iff_getElem.mp ms
  change i < 2 at li
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> exact .inl rfl

private def provider : Inputs :=
  #[{(default : Object) with symbols := #[default,sym "f@P1" 1 1,sym "f@@P2" 1 1]}]

private def library : Request := {shared := true}

private theorem current : ExplicitVersion "f@@P2" "f" "f" "P2" true :=
  ⟨by
    rw [String.splitOn,ite_eq_right (by decide)]
    repeat' (rw [String.splitOnAux]; repeat' first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    rfl,rfl,by decide,by decide,rfl,rfl⟩

theorem old_offer : offers provider library (letters "f@P1") =
    some (some (sysvHash (letters "P1"),letters "P1"),true) :=
  (old.offer (x := provider) (r := library) (kind := 2) (by decide +kernel) (by decide +kernel)).1

theorem current_offer : offers provider library (letters "f") =
    some (some (sysvHash (letters "P2"),letters "P2"),false) :=
  (current.offer (x := provider) (r := library) (kind := 2) (by decide +kernel) (by decide +kernel)).1

theorem distinct_requests :
    asked client {} [] (letters "f@P1") = some (letters "f",some (sysvHash (letters "P1"),letters "P1")) ∧
    asked client {} [] (letters "f@P1") ≠ asked client {} [] (letters "f@P2") := by
  decide +kernel

end Short.RequestExamples
