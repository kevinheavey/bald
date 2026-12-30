import PeLinkMeaning

/-! Which sections of the inputs are members of a table, from the loops of `Link.tablesOf`. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link
open Std (HashMap)

/-- Whether section `n` of file `f` is a member of a table, and which. -/
def Link.member? (l : Link) (kept : Thing → Bool) (f : Nat) (o : ObjectFile) (n : Nat) : Option (String × Member) := do
  let s ← o.sections[n]?
  if s.dropped || !l.options.bfd && (s.discardable || s.flags &&& 0x20000000 != 0) || !listed l.options.job s.name || l.resolved.discarded f o n then none else
  let needed := s.size != 0 && !(s.discardable || s.flags &&& 0x20000000 != 0) && match s.parent o.leaders with
    | some p => kept (.part f p)
    | none => l.fixed s
  if !needed && !kept (.part f n) then none else some (tableName l.options.job s.name,⟨f,n,s,needed⟩)

private theorem loop_rec {β : Type} {motive : List Nat → β → Prop} {body : Nat → β → Id (ForInStep β)} : ∀ {xs pre : List Nat} {init : β}, motive pre init →
    (∀ x ∈ xs, ∀ pre s, motive pre s → ∃ s', body x s = pure (.yield s') ∧ motive (x :: pre) s') → ∃ last, motive last (forIn xs init body : Id β) ∧ ∀ x, x ∈ last ↔ x ∈ xs ∨ x ∈ pre
  | [], pre, init, start, _ => ⟨pre,start,by simp⟩
  | x :: xs, pre, init, start, each => by
    obtain ⟨s,run,next⟩ := each x List.mem_cons_self pre init start
    obtain ⟨last,holds,mem⟩ := loop_rec next fun y hy => each y (List.mem_cons_of_mem _ hy)
    refine ⟨last,?_,fun y => ?_⟩
    · rw [List.forIn_cons]
      show motive last (bind (body x init) _ : Id β)
      rw [run]
      exact holds
    · rw [mem]; simp only [List.mem_cons]; exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
        fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

private theorem insert_mem (out : HashMap String (List Member)) (name name' : String) (m m' : Member) :
    m' ∈ (out.insert name (m :: out.getD name [])).getD name' [] ↔ m' ∈ out.getD name' [] ∨ (name = name' ∧ m = m') := by
  rw [Std.HashMap.getD_insert]
  by_cases e : name = name'
  · subst e; simp only [beq_self_eq_true,ite_true,List.mem_cons,true_and]; exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl,fun h => h.elim .inr fun h => .inl h.symm⟩
  · simp [e]

private theorem forIn_same {β : Type} {f g : Nat → β → Id (ForInStep β)} : ∀ {xs : List Nat} {init : β}, (∀ x ∈ xs, ∀ s, f x s = g x s) → (forIn xs init f : Id β) = forIn xs init g
  | [], _, _ => rfl
  | x :: xs, init, h => by
    rw [List.forIn_cons,List.forIn_cons,h x List.mem_cons_self]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield s => exact forIn_same fun y hy => h y (List.mem_cons_of_mem _ hy)

private def add (out : HashMap String (List Member)) (m : Option (String × Member)) : HashMap String (List Member) :=
  match m with | none => out | some (name,m) => out.insert name (m :: out.getD name [])

private theorem add_mem (out : HashMap String (List Member)) (new : Option (String × Member)) (name : String) (m : Member) :
    m ∈ (add out new).getD name [] ↔ m ∈ out.getD name [] ∨ new = some (name,m) := by
  cases new with
  | none => simp [add]
  | some p =>
    unfold add
    rw [insert_mem]
    obtain ⟨a,b⟩ := p
    simp only [Option.some.injEq,Prod.mk.injEq]

private def Link.gather (l : Link) (kept : Thing → Bool) (f : Nat) (out : HashMap String (List Member)) : Id (ForInStep (HashMap String (List Member))) :=
  match l.object? f with
  | none => pure (.yield out)
  | some o => if (!o.sections.any fun s => listed l.options.job s.name) = true then pure (.yield out) else do
    let out ← forIn (List.range o.sections.size).reverse out fun n out => pure (.yield (add out (l.member? kept f o n)))
    pure (.yield out)

private theorem tables_loop (l : Link) (kept : Thing → Bool) : l.tablesOf kept = (forIn (List.range l.resolved.files.size).reverse ∅ (l.gather kept) : Id _) := by
  unfold Link.tablesOf
  simp only [Id.run]
  show (forIn _ _ _ : Id _) = _
  refine forIn_same fun f _ out => ?_
  unfold Link.gather
  cases l.object? f with
  | none => rfl
  | some o =>
    dsimp only
    split
    · rfl
    · congr 1
      refine forIn_same fun n _ out => ?_
      unfold Link.member?
      cases o.sections[n]? with
      | none => rfl
      | some s =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        split
        · rfl
        · cases s.parent o.leaders <;> dsimp only <;> split <;> rfl

/-- **The members of the tables** are the sections of the inputs that meet `Link.member?`. -/
theorem tables_mem (l : Link) (kept : Thing → Bool) (name : String) (m : Member) : m ∈ (l.tablesOf kept).getD name [] ↔
    ∃ f o n, l.object? f = some o ∧ l.member? kept f o n = some (name,m) := by
  -- A file without such sections has no member.
  have none_ : ∀ {f o n p}, (!o.sections.any fun s => listed l.options.job s.name) = true → l.member? kept f o n = some p → False := by
    intro f o n p no h
    unfold Link.member? at h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · rename_i yes
      simp only [Bool.not_eq_true',Array.any_eq_false] at no
      obtain ⟨lt,e⟩ := Array.getElem?_eq_some_iff.mp hs
      have := no n lt
      rw [e] at this
      simp_all
  rw [tables_loop]
  obtain ⟨last,holds,mem⟩ := loop_rec (motive := fun pre (out : HashMap String (List Member)) => ∀ m, m ∈ out.getD name [] ↔ ∃ f ∈ pre, ∃ o n, l.object? f = some o ∧ l.member? kept f o n = some (name,m))
    (xs := (List.range l.resolved.files.size).reverse) (pre := []) (init := ∅) (body := l.gather kept) (by simp) fun f _ pre out so_far => by
      unfold Link.gather
      cases ho : l.object? f with
      | none => exact ⟨out,rfl,fun m => by rw [so_far]; simp [ho]⟩
      | some o =>
        dsimp only
        split
        · rename_i no
          refine ⟨out,rfl,fun m => ?_⟩
          rw [so_far]
          simp only [List.mem_cons,exists_eq_or_imp,ho,Option.some.injEq]
          refine ⟨.inr,fun h => h.elim (fun ⟨_,n,e,h⟩ => ?_) id⟩
          cases e
          exact (none_ no h).elim
        · obtain ⟨last,holds,mem⟩ := loop_rec (motive := fun pre (out' : HashMap String (List Member)) => ∀ m, m ∈ out'.getD name [] ↔ m ∈ out.getD name [] ∨ ∃ n ∈ pre, l.member? kept f o n = some (name,m))
            (xs := (List.range o.sections.size).reverse) (pre := []) (init := out) (body := fun n out => pure (.yield (add out (l.member? kept f o n)))) (by simp) fun n _ pre out' so_far' =>
              ⟨_,rfl,fun m => by rw [add_mem,so_far']; simp only [List.mem_cons,exists_eq_or_imp]; exact ⟨fun h => h.elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h),
                fun h => h.elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr h)⟩⟩
          refine ⟨_,rfl,fun m => ?_⟩
          rw [show m ∈ HashMap.getD _ name [] ↔ _ from holds m,so_far]
          simp only [List.mem_cons,exists_eq_or_imp,ho,Option.some.injEq]
          constructor
          · rintro (h | ⟨n,_,h⟩)
            · exact .inr h
            · exact .inl ⟨o,n,rfl,h⟩
          · rintro (⟨_,n,rfl,h⟩ | h)
            · refine .inr ⟨n,(mem n).mpr (.inl ?_),h⟩
              unfold Link.member? at h
              obtain ⟨s,hs,_⟩ := Option.bind_eq_some_iff.mp h
              simpa using (Array.getElem?_eq_some_iff.mp hs).1
            · exact .inl h
  rw [show m ∈ HashMap.getD _ name [] ↔ _ from holds m]
  constructor
  · rintro ⟨f,_,h⟩; exact ⟨f,h⟩
  · rintro ⟨f,o,n,ho,h⟩
    refine ⟨f,(mem f).mpr (.inl ?_),o,n,ho,h⟩
    unfold Link.object? at ho
    split at ho
    · rename_i e; simpa using (Array.getElem?_eq_some_iff.mp e).1
    · cases ho

/-- What holds of the members of a table. -/
theorem member_is {l : Link} {kept : Thing → Bool} {f n : Nat} {o : ObjectFile} {name : String} {m : Member} (h : l.member? kept f o n = some (name,m)) :
    m.file = f ∧ m.number = n ∧ o.sections[n]? = some m.section_ ∧ name = tableName l.options.job m.section_.name ∧ listed l.options.job m.section_.name = true ∧
      (m.section_.dropped || !l.options.bfd && (m.section_.discardable || m.section_.flags &&& 0x20000000 != 0)) = false ∧ l.resolved.discarded f o n = false := by
  unfold Link.member? at h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · rename_i usual
    simp only [Option.ite_none_left_eq_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,rfl,rfl⟩ := h
    rw [Bool.not_eq_true,Bool.or_eq_false_iff,Bool.or_eq_false_iff,Bool.or_eq_false_iff,Bool.not_eq_false'] at usual
    refine ⟨rfl,rfl,hs,rfl,usual.1.2,?_,usual.2⟩
    rw [Bool.or_eq_false_iff]; exact usual.1.1

/-- A member has its own section. -/
theorem table_section {l : Link} {kept : Thing → Bool} {name : String} {m : Member} (h : m ∈ (l.tablesOf kept).getD name []) :
    l.section? m.file m.number = some m.section_ := by
  obtain ⟨f,o,n,ho,h⟩ := (tables_mem l kept name m).mp h
  obtain ⟨rfl,rfl,hs,_⟩ := member_is h
  unfold Link.section?; rw [ho]; exact hs

end PeLink.Meaning
