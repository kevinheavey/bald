import FoundReferences

/-! A finite GNU relocation walk pushes at most one use per relocation. -/
open Aeneas Aeneas.Std Result ControlFlow bald_undefined_diagnose
open bald_undefined_collect bald_input_types
namespace LinkReference.Equivalence.DriverRefusalReturns
variable {σ : Type} [Foreign σ] [Calls σ]

def usesCount (a : Uses) := a.1.val.length + a.2.val.length

private theorem walk {inputs : Inputs (σ := σ)} {o : ObjectFile (σ := σ)}
    {file sec : Std.Usize} {table it rs} (reads : Yields (σ := σ) it rs)
    (candidate : ∀ r ∈ rs, ∃ g, candidate_of inputs file o r = ok g)
    (discarded : Bool) (a : Uses) (room : usesCount a + rs.length ≤ Std.Usize.max) :
    ∃ b, relocated_references_loop inputs o it inputs.script inputs.ld_lld inputs.need_dead
      inputs.debug table file sec a.1 a.2 discarded false false none = ok b ∧
      usesCount b ≤ usesCount a + rs.length := by
  induction reads generalizing a with
  | nil stop =>
    refine ⟨a,?_,by simp⟩
    rw [relocated_references_loop]
    exact LoopRounds.last (by simp [relocated_references_loop.body,stop])
  | @cons it it' r rs next _ ih =>
    obtain ⟨g,pick⟩ := candidate r List.mem_cons_self
    have step : ∃ a' : Uses,
        relocated_references_loop.body inputs o inputs.script inputs.ld_lld inputs.need_dead
          inputs.debug table file sec discarded false false it a.1 a.2 none =
            ok (cont (it',a'.1,a'.2,none)) ∧ usesCount a' ≤ usesCount a + 1 := by
      simp [relocated_references_loop.body,next]
      rw [pick]
      cases g with
      | none => exact ⟨a.1,a.2,by simp,by simp⟩
      | some g =>
        simp only [usesCount,List.length_cons] at room
        cases discarded with
        | true =>
          obtain ⟨v,push,eq⟩ := Straight.result (alloc.vec.Vec.push_spec a.2 g (by omega))
          exact ⟨a.1,v,by simp [push],by simp [usesCount,eq,Nat.add_assoc]⟩
        | false =>
          obtain ⟨v,push,eq⟩ := Straight.result
            (alloc.vec.Vec.push_spec a.1 (g,sec,r.r_offset) (by omega))
          exact ⟨v,a.2,by simp [in_dead_record,push],by simp [usesCount,eq]; omega⟩
    obtain ⟨a',advance,size⟩ := step
    rw [List.length_cons] at room ⊢
    obtain ⟨b,run,bound⟩ := ih (fun x h => candidate x (List.mem_cons_of_mem _ h)) a' (by omega)
    refine ⟨b,?_,by omega⟩
    rw [relocated_references_loop,LoopRounds.more (y := (it',a'.1,a'.2,none)) (by exact advance)]
    exact run

/-- The relocation reader fixes the exact table consumed in this call.
No unwind-record scan is reached when the section is ordinary. -/
theorem relocated {inputs : Inputs (σ := σ)} {o : ObjectFile (σ := σ)}
    {file sec : Std.Usize} {table rs}
    (gnu : inputs.ld_lld = false) (ordinary : is_eh_frame o sec = ok false)
    (call : ObjectFile.relas_for o sec = ok (.Ok table)) (reads : Reads o sec rs)
    (candidate : ∀ r ∈ rs, ∃ g, candidate_of inputs file o r = ok g)
    (discarded : Bool) (a : Uses) (room : usesCount a + rs.length ≤ Std.Usize.max) :
    ∃ b, relocated_references inputs (file,o) (sec,discarded,true) table a = ok b ∧
      usesCount b ≤ usesCount a + rs.length := by
  obtain ⟨table',it,call',begin_,yields⟩ := reads
  have eq : table = table' := by simpa using call.symm.trans call'
  subst table'
  obtain ⟨b,run,bound⟩ := walk (table := table) (sec := sec) yields candidate discarded a room
  refine ⟨b,?_,bound⟩
  rcases a with ⟨live,dead⟩
  rw [gnu] at run
  cases discarded <;> simp [relocated_references,all_records_dead,ordinary,gnu,begin_,run]

#print axioms relocated

end LinkReference.Equivalence.DriverRefusalReturns
