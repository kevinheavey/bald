import DriverParsedStateNotesMir

/-! The paths in the direct GNU command cannot contribute a symbols_hash
update or an IgnoredArgs.push. The MIR event lists still contain repeated
effects in argv order on other commands. -/
namespace DriverParsedState
set_option maxRecDepth 4096

private theorem untouched {w : String} (first : w.toList.head?.any Char.isAlphanum = true) :
    (∀ next, dirWord w next = none) ∧ ignoreWord w = false := by
  have ne (s : String) : w ≠ "-" ++ s := by
    intro eq
    rw [eq] at first
    rw [String.toList_append] at first
    change false = true at first
    contradiction
  have no (s : String) : w.startsWith ("-" ++ s) = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨tail,e⟩
    rw [← e] at first
    rw [String.toList_append] at first
    change false = true at first
    contradiction
  have r : w.startsWith "-R" = false := no "R"
  have two : w.startsWith "--" = false := no "-"
  have one : w.startsWith "-" = false := no ""
  have plugin : w.startsWith "-plugin-opt=-fresolution=" = false := no "plugin-opt=-fresolution="
  simp [dirWord,separate,joined,ignoreWord,r,two,one,plugin,
    show w ≠ "-R" from ne "R",show w ≠ "-just-symbols" from ne "just-symbols",
    show w ≠ "--just-symbols" from ne "-just-symbols",show w ≠ "--stats" from ne "-stats",
    show w ≠ "-stats" from ne "stats",show w ≠ "-print_statistics" from ne "print_statistics",
    show w ≠ "--no-fork" from ne "-no-fork"]

theorem noNotes (strip : Bool) (paths : List String)
    (first : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true) :
    dirs (["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"] ++ paths) = [] ∧
    ignored (["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"] ++ paths) = [] := by
  have flags : ∀ w ∈ ["-static","-s","-z","noexecstack","-o","out"],
      separate w = false ∧ joined w = none ∧ ignoreWord w = false := by decide +kernel
  have all : ∀ w ∈ ["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"] ++ paths,
      (∀ n, dirWord w n = none) ∧ ignoreWord w = false := by
    intro w mem
    rcases List.mem_append.mp mem with flag | path
    · obtain ⟨s,j,i⟩ := flags w (by cases strip <;> simp at flag ⊢ <;> grind)
      exact ⟨fun _ => by simp [dirWord,s,j],i⟩
    exact untouched (first w path)
  generalize (["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"] ++ paths) = ws at all ⊢
  clear flags
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    have u := all w List.mem_cons_self
    obtain ⟨d,i⟩ := ih fun p hp => all p (List.mem_cons_of_mem _ hp)
    unfold ignored at i ⊢
    simp [dirs,u.1,u.2,d,i]

#guard dirs ["-R","a","-Rb","--just-symbols=c","-just-symbols","d","-R"] == ["a","b","c","d"]
#guard ignored ["--stats","a.o","-plugin-opt=-fresolution=file"] == ["--stats","-plugin-opt=-fresolution=file"]

#print axioms noNotes
end DriverParsedState
