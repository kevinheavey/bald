import MachoLoadRounds
import MachoSmallLink

/-! `main.o` calls `_f` and `_h`, and `libx.a` has `a.o` with `_f`, which calls `_g`. Only `a.o` asks for `liby.a`, whose member `b.o` has `_g`. So this comes in a second round. -/
open Aeneas Aeneas.Std
open CoreLink MachoLink
open MachoSmallLink MachoLoadRun MachoLoadLater
namespace MachoLoadRoundsExample

/-- An archive member that was read is a file like any other. -/
def aRead : Candidate := { a 2 1 with always := true }

theorem read_tasks : aRead.tasks = [.start aRead,.need ⟨"_g",1,true,true⟩,.finish] := rfl
theorem read_offers : aRead.summary.offers = #[⟨"_f",0,{}⟩] := rfl
theorem read_file : aRead.file = .ok aFile := rfl

macro "one_more" : tactic => `(tactic| (rw [Walk.go]; simp [Choosing.walk,Choosing.step,Choosing.provided,start,Table.need,Table.add,Table.define,Table.find?,Table.missing,Global.missing,Table.put,
  Table.demand,Table.supplier,Table.offer,Claim.join,Pool.take,Pool.work?,Bind.bind,Except.bind,pure,Except.pure,main_offers,a_offers,b_offers,read_offers,read_file,main_file,a_file,b_file,a_tasks,b_tasks,
  Resolved.reorder,Std.HashMap.getElem?_insert,Std.HashMap.getElem_insert,Std.HashMap.contains_insert]))

/-- What a run gives. -/
def Gives (start : Resolved) (pool : Pool Task) (work : List Task) (files : List ObjectFile) : Prop :=
  ∃ x, Choosing.walk.run { resolved := start } pool work = .ok x ∧ (x.1.resolved.reorder x.1.done).files.toList = files

set_option linter.unusedSimpArgs false in
theorem first : ∃ r, Resolved.run {} [[main 0],[a 2 1]] ["_main"] {} = .ok r ∧ r.files.toList = [mainFile,aFile] := by
  suffices h : Gives {} #[some (a 2 1).tasks] ([.need ⟨"_main",0,true,true⟩] ++ (main 0).tasks ++ [.offer "_f" 0 2]) [mainFile,aFile] by
    obtain ⟨x,h,files⟩ := h
    refine ⟨_,(?_ : _ = (do let (c,_) ← (.ok x : CoreLink.Result (Choosing × Pool Task)); return c.resolved.reorder c.done)),files⟩
    rw [← h]; rfl
  unfold Gives
  simp only [main_tasks,List.cons_append,List.nil_append]
  unfold Walk.run
  repeat one_more

set_option linter.unusedSimpArgs false in
theorem whole : ∃ r, Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok r ∧ r.files.toList = [mainFile,aFile,bFile] := by
  suffices h : Gives start #[some (a 2 1).tasks,some (b 2 2).tasks] ([.need ⟨"_main",0,true,true⟩] ++ (main 0).tasks ++ [.offer "_f" 0 2,.offer "_g" 1 2,.offer "_h" 1 2]) [mainFile,aFile,bFile] by
    obtain ⟨x,h,files⟩ := h
    refine ⟨_,(?_ : _ = (do let (c,_) ← (.ok x : CoreLink.Result (Choosing × Pool Task)); return c.resolved.reorder c.done)),files⟩
    rw [← h]; rfl
  unfold Gives
  simp only [main_tasks,List.cons_append,List.nil_append]
  unfold Walk.run
  repeat one_more

set_option linter.unusedSimpArgs false in
theorem second : ∃ r, Resolved.run start [[main 0],[aRead],[b 2 2]] ["_main"] {} = .ok r ∧ r.files.toList = [mainFile,aFile,bFile] := by
  suffices h : Gives start #[some (b 2 2).tasks] ([.need ⟨"_main",0,true,true⟩] ++ (main 0).tasks ++ aRead.tasks ++ [.offer "_g" 0 2,.offer "_h" 0 2]) [mainFile,aFile,bFile] by
    obtain ⟨x,h,files⟩ := h
    refine ⟨_,(?_ : _ = (do let (c,_) ← (.ok x : CoreLink.Result (Choosing × Pool Task)); return c.resolved.reorder c.done)),files⟩
    rw [← h]; rfl
  unfold Gives
  simp only [main_tasks,read_tasks,List.cons_append,List.nil_append]
  unfold Walk.run
  repeat one_more

/-- **Both ways give `b.o` in the end.** -/
theorem both_ways : ∃ r1 ra rb, Resolved.run {} [[main 0],[a 2 1]] ["_main"] {} = .ok r1 ∧ Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok ra ∧
    Resolved.run start [[main 0],[aRead],[b 2 2]] ["_main"] {} = .ok rb ∧ ra.files.toList.map some = r1.files.toList.map some ++ [some bFile] ∧ rb.files.toList.map some = [some mainFile,some aFile] ++ [some bFile] := by
  obtain ⟨r1,ok1,f1⟩ := first
  obtain ⟨ra,ok2,f2⟩ := whole
  obtain ⟨rb,ok3,_⟩ := second
  obtain ⟨placed,files,next⟩ := MachoLoadRounds.round_by_round (z1 := [a 2 1]) (z2 := [b 2 2]) (e := [main 0]) rfl rfl rfl rfl (by simp [main,Candidate.new]) (by simp [a,Candidate.new]) (by simp [b,Candidate.new])
    (by rw [show offers ([a 2 1] ++ [b 2 2]) = [("_f",0,2),("_g",1,2),("_h",1,2)] from rfl]; simp) rfl rfl rfl rfl
    (by rw [show offers [a 2 1] = [("_f",0,2)] from rfl]; simp [provided,start]) ok1 ok2
  -- `a.o` has the number 0, and `main.o` 1.
  have placed_ : placed = [1,0] := by
    have one (m : Nat) : (file [main 0] [a 2 1] m).file.toOption = if m = 0 then some aFile else if m = 1 then some mainFile else none := by
      match m with
      | 0 => rfl
      | 1 => rfl
      | m+2 => simp [file,Candidate.new,Except.toOption]
    have differ : aFile ≠ mainFile := fun h => absurd (congrArg ObjectFile.path h) (by decide)
    rw [f1] at files
    match placed with
    | [] => simp at files
    | [_] => simp at files
    | x :: y :: z :: l => simp at files
    | [x,y] =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,one] at files
      obtain ⟨p,q⟩ := files
      have : x = 1 := by
        by_contra no
        split at p
        · exact differ (Option.some.inj p).symm
        · simp at p
      have : y = 0 := by
        by_contra no
        rw [ite_eq_right no] at q
        split at q
        · exact differ (Option.some.inj q)
        · cases q
      subst_vars; rfl
  subst placed_
  obtain ⟨new,same,other⟩ := next (e' := [main 0,aRead]) ⟨by simp [main,aRead,Candidate.new],fun s => by simp [show file [main 0] [a 2 1] 1 = main 0 from rfl,show file [main 0] [a 2 1] 0 = a 2 1 from rfl,aRead]⟩ rfl ok3
  have : new = [some bFile] := by
    rw [f1,f2] at same
    simpa using same.symm
  subst this
  exact ⟨r1,ra,rb,ok1,ok2,ok3,same,other⟩

#print axioms both_ways
end MachoLoadRoundsExample
