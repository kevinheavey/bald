import MachoLoadLineRounds
import MachoLoadRoundsExample

/-! `libx.a main.o`, with the same files as in `MachoLoadRoundsExample`: `b.o` comes from a library that only `a.o` asks for. -/
open Aeneas Aeneas.Std
open CoreLink MachoLink
open MachoSmallLink MachoLoadRun MachoLoadLater MachoLoadRoundsExample
namespace MachoLoadLineRoundsExample

def rules : Rules := { byPlace := true }

/-- What the Lean linker chooses, in the order of reading. -/
def Chooses (start : Resolved) (pool : Pool Task) (work : List Task) (files : List ObjectFile) (done places : Array Nat) : Prop :=
  ∃ x, Choosing.walk.run { resolved := start } pool work = .ok x ∧ x.1.resolved.files = files.toArray ∧ x.1.done = done ∧ x.1.places = places

theorem run_of {start : Resolved} {pools : List (List Candidate)} {roots : List String} {c : Choosing} {pool : Pool Task} {files : List ObjectFile} {done places : Array Nat} (h : start.walked pools roots false = .ok (c,pool))
    (is : c.resolved.files = files.toArray) (d : c.done = done) (p : c.places = places) :
    ∃ r, Resolved.run start pools roots rules = .ok r ∧ r.files.toList = ((done.toList.mergeSort fun f g => places.getD f 0 ≤ places.getD g 0).toArray.filterMap (files.toArray[·]?)).toList := by
  refine ⟨_,by rw [Resolved.run_walked,show rules.lax = false from rfl,h]; rfl,?_⟩
  simp only [Resolved.reorder,Choosing.order,rules,ite_true,is,d,p]

macro "all_of" : tactic => `(tactic| (unfold Chooses; simp only [main_tasks,read_tasks,List.cons_append,List.nil_append]; unfold Walk.run; repeat one_more))

set_option linter.unusedSimpArgs false in
theorem first : ∃ c pool, Resolved.walked {} [[a 0 0],[main 1]] ["_main"] false = .ok (c,pool) ∧ c.resolved.files = [mainFile,aFile].toArray ∧ c.done = #[1,0] ∧ c.places = #[1,0] := by
  have h : Chooses {} #[some (a 0 0).tasks] ([.need ⟨"_main",0,true,true⟩,.offer "_f" 0 0] ++ (main 1).tasks ++ []) [mainFile,aFile] #[1,0] #[1,0] := by all_of; exact ⟨rfl,rfl⟩
  obtain ⟨x,h,rest⟩ := h
  exact ⟨x.1,x.2,h,rest⟩

set_option linter.unusedSimpArgs false in
theorem whole : ∃ c pool, Resolved.walked start [[a 0 0],[main 1],[b 2 2]] ["_main"] false = .ok (c,pool) ∧ c.resolved.files = [mainFile,aFile,bFile].toArray ∧ c.done = #[1,0,2] ∧ c.places = #[1,0,2] := by
  have h : Chooses start #[some (a 0 0).tasks,some (b 2 2).tasks] ([.need ⟨"_main",0,true,true⟩,.offer "_f" 0 0] ++ (main 1).tasks ++ [.offer "_g" 1 2,.offer "_h" 1 2]) [mainFile,aFile,bFile] #[1,0,2] #[1,0,2] := by all_of; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨x,h,rest⟩ := h
  exact ⟨x.1,x.2,h,rest⟩

set_option linter.unusedSimpArgs false in
theorem second : ∃ c pool, Resolved.walked start [[main 0],[aRead],[b 2 2]] ["_main"] false = .ok (c,pool) ∧ c.resolved.files = [mainFile,aFile,bFile].toArray ∧ c.done = #[0,1,2] ∧ c.places = #[0,1,2] := by
  have h : Chooses start #[some (b 2 2).tasks] ([.need ⟨"_main",0,true,true⟩] ++ (main 0).tasks ++ aRead.tasks ++ [.offer "_g" 0 2,.offer "_h" 0 2]) [mainFile,aFile,bFile] #[0,1,2] #[0,1,2] := by all_of; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨x,h,rest⟩ := h
  exact ⟨x.1,x.2,h,rest⟩

/-- **Both ways read `b.o` in the end**, after `main.o` and `a.o`. In the image, `a.o` comes first. -/
theorem both_lines : ∃ r1 c1 c2 c3, Resolved.run {} [[a 0 0],[main 1]] ["_main"] rules = .ok r1 ∧ r1.files.toList = [aFile,mainFile] ∧ (∃ pool, Resolved.walked {} [[a 0 0],[main 1]] ["_main"] false = .ok (c1,pool)) ∧
    (∃ pool, Resolved.walked start [[a 0 0],[main 1],[b 2 2]] ["_main"] false = .ok (c2,pool)) ∧ (∃ pool, Resolved.walked start [[main 0],[aRead],[b 2 2]] ["_main"] false = .ok (c3,pool)) ∧
    c2.resolved.files.toList.map some = c1.resolved.files.toList.map some ++ [some bFile] ∧ c3.resolved.files.toList.map some = [some mainFile,some aFile] ++ [some bFile] := by
  obtain ⟨c1,_,ch1,f1,d1,p1⟩ := first
  obtain ⟨c2,_,ch2,f2,d2,p2⟩ := whole
  obtain ⟨c3,_,ch3,f3,d3,p3⟩ := second
  obtain ⟨r1,ok1,i1⟩ := run_of ch1 f1 d1 p1
  obtain ⟨ra,ok2,_⟩ := run_of ch2 f2 d2 p2
  obtain ⟨rb,ok3,_⟩ := run_of ch3 f3 d3 p3
  have i1 : r1.files.toList = [aFile,mainFile] := by rw [i1]; simp
  obtain ⟨placed,files,next⟩ := MachoLoadLineRounds.round_by_line (cs1 := [a 0 0,main 1]) (cs2 := [b 2 2]) rfl rfl rfl rfl (by simp [b,Candidate.new])
    (by rw [show offers (MachoLoadMixed.members [a 0 0,main 1] ++ [b 2 2]) = [("_f",0,0),("_g",1,2),("_h",1,2)] from rfl]; simp) rfl rfl rfl rfl
    (by rw [show offers (MachoLoadMixed.members [a 0 0,main 1]) = [("_f",0,0)] from rfl]; simp [provided,start]) ok1 ok2
  -- `a.o` has the number 0, and `main.o` 1.
  have placed_ : placed = [0,1] := by
    have one (m : Nat) : (file (MachoLoadMixed.objects [a 0 0,main 1]) (MachoLoadMixed.members [a 0 0,main 1]) m).file.toOption = if m = 0 then some aFile else if m = 1 then some mainFile else none := by
      match m with
      | 0 => rfl
      | 1 => rfl
      | m+2 => rw [show MachoLoadMixed.objects [a 0 0,main 1] = [main 1] from rfl,show MachoLoadMixed.members [a 0 0,main 1] = [a 0 0] from rfl]; simp [file,Candidate.new,Except.toOption]
    have differ : aFile ≠ mainFile := fun h => absurd (congrArg ObjectFile.path h) (by decide)
    rw [i1] at files
    match placed with
    | [] => simp at files
    | [_] => simp at files
    | x :: y :: z :: l => simp at files
    | [x,y] =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,one] at files
      obtain ⟨p,q⟩ := files
      have : x = 0 := by
        by_contra no
        rw [ite_eq_right no] at p
        split at p
        · exact differ (Option.some.inj p)
        · cases p
      have : y = 1 := by
        by_contra no
        split at q
        · exact differ (Option.some.inj q).symm
        · simp at q
      subst_vars; rfl
  subst placed_
  obtain ⟨new,same,other⟩ := next (e' := [main 0,aRead]) ⟨by simp [main,aRead,Candidate.new],fun s => by
    have x0 : file (MachoLoadMixed.objects [a 0 0,main 1]) (MachoLoadMixed.members [a 0 0,main 1]) 0 = a 0 0 := rfl
    have x1 : file (MachoLoadMixed.objects [a 0 0,main 1]) (MachoLoadMixed.members [a 0 0,main 1]) 1 = main 1 := rfl
    have y0 : aRead.summary = (a 0 0).summary := rfl
    have y1 : (main 0).summary = (main 1).summary := rfl
    simp [x0,x1,y0,y1,or_comm]⟩ rfl ok3 ch1 ch2 ch3
  have : new = [some bFile] := by
    rw [f1,f2] at same
    simpa using same.symm
  subst this
  exact ⟨r1,c1,c2,c3,ok1,i1,⟨_,ch1⟩,⟨_,ch2⟩,⟨_,ch3⟩,same,other⟩

#print axioms both_lines
end MachoLoadLineRoundsExample
