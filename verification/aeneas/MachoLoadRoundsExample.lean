import MachoLoadRounds
import MachoSmallLink

/-! `main.o` calls `_f` and `_h`, and `a.o` has `_f` and calls `_g`. Only `a.o` asks for the archive of `b.o`, which has `_g`, and for a library with `_h`. So these come in a second round. -/
open CoreLink MachoLink
open MachoSmallLink MachoLoadRun MachoLoadRounds
namespace MachoLoadRoundsExample

/-- What `a.o` asks for. -/
def more : List (Resolved × List Candidate) := [(start,[b 2 2])]

theorem agree {cs : List Candidate} {p : Nat} (is : offers (MachoLoadMixed.members cs) = [("_f",0,p)]) : Agree {} cs more := by
  refine ⟨?_,by simp [b,Candidate.new],trivial⟩
  rw [is]; simp [provided,start]

/-- **`main.o libx.a`** -/
theorem rounds : ∃ r x y, Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok r ∧ Reads false {} ["_main"] [main 0,a 2 1] x ∧ Loop false ["_main"] x more y ∧
    r.files.toList.map some = y.placed.map (·.file.toOption) := by
  obtain ⟨r,ran⟩ := linked
  obtain ⟨y,reads,_,files⟩ := run_reads (cs := [main 0,a 2 1,b 2 2]) (final := []) (.inl rfl) rfl (by simp) (by simp) (fun _ => rfl)
    (by rw [show offers (MachoLoadMixed.members [main 0,a 2 1,b 2 2]) = [("_f",0,2),("_g",1,2),("_h",1,2)] from rfl]; simp) rfl rfl ran
  obtain ⟨x,one,loop,_⟩ := loop_is (cs := [main 0,a 2 1]) (agree rfl) reads
  exact ⟨r,x,y,ran,one,loop,by simpa using files⟩

/-- **`libx.a main.o`** -/
theorem line_rounds : ∃ r x y, ∃ l : List Candidate, Resolved.run start [[a 0 0],[main 1],[b 2 2]] ["_main"] { byPlace := true } = .ok r ∧ Reads true {} ["_main"] [a 0 0,main 1] x ∧
    Loop true ["_main"] x more y ∧ l.Perm y.placed ∧ (l.Pairwise fun a b => a.place ≤ b.place) ∧ r.files.toList.map some = l.map (·.file.toOption) := by
  obtain ⟨r,ran⟩ := linked_line
  obtain ⟨y,reads,_,l,perm,places,files⟩ := run_reads (rules := { byPlace := true }) (cs := [a 0 0,main 1,b 2 2]) (final := []) (.inl rfl) rfl (by simp) (by simp) (fun h => by cases h)
    (by rw [show offers (MachoLoadMixed.members [a 0 0,main 1,b 2 2]) = [("_f",0,0),("_g",1,2),("_h",1,2)] from rfl]; simp) rfl rfl ran
  obtain ⟨x,one,loop,_⟩ := loop_is (cs := [a 0 0,main 1]) (agree rfl) reads
  exact ⟨r,x,y,l,ran,one,loop,by simpa using perm,places,files⟩

#print axioms rounds
#print axioms line_rounds
end MachoLoadRoundsExample
