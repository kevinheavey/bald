import LinkTlsLowerProofs

/-! What the thread-local accesses of a section looked like before they were rewritten, seen from the result. A linker that rewrites the same accesses can then scan the original section. -/
namespace LinkReference.TlsLower
open LinkObjects Relr.Elf.Objects

/-- Each row of the list is one that `good` allows, an access that is rewritten alone, or one that is rewritten with the call in the next row. -/
inductive Handled (gap : Option Nat) (v : View) (good : Nat → Prop) : List Row → Prop
  | nil : Handled gap v good []
  | plain {x rest} : good x.record.code → Handled gap v good rest → Handled gap v good (x::rest)
  | alone {x rest c} : single gap v x = some c → Handled gap v good rest → Handled gap v good (x::rest)
  | pair {x y rest c} : TlsLower.pair gap v x y = some c → Handled gap v good rest → Handled gap v good (x::y::rest)

/-- **If all types are good after the rewriting, each original row is good or was rewritten.** -/
theorem handled {gap : Option Nat} {v : View} {good : Nat → Prop} : ∀ {rs : List Row}, (∀ r ∈ rewritten gap v rs, good r.record.code) → Handled gap v good rs
  | x::y::rest,all => by
    unfold rewritten at all
    cases p : TlsLower.pair gap v x y with
    | some c =>
      rw [p] at all
      exact .pair p (handled fun r m => all r (List.mem_append_right _ m))
    | none =>
      rw [p] at all
      have rest_ := handled (rs := y::rest) fun r m => all r (List.mem_append_right _ m)
      cases s : single gap v x with
      | some c => exact .alone s rest_
      | none => exact .plain (all x (List.mem_append_left _ (by simp [s]))) rest_
  | [x],all => by
    cases s : single gap v x with
    | some c => exact .alone s .nil
    | none => exact .plain (all x (by simp [rewritten,s])) .nil
  | [],_ => .nil

private theorem single_rows {gap : Option Nat} {v : View} {x : Row} {c : Change} (h : single gap v x = some c) : c.rows.map Row.pos = [x.pos] := by
  unfold single at h
  dsimp only at h
  split at h
  all_goals
    simp only [guard,bind,Option.bind,pure,failure,Functor.map] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
  all_goals
    simp only [Option.map_eq_some_iff,Option.some.injEq] at h
  all_goals first
    | (obtain rfl := h; rfl)
    | (obtain ⟨f,_,rfl⟩ := h; repeat' split)
  all_goals rfl

/-- A row keeps its place in the table. -/
theorem rewritten_places (gap : Option Nat) (v : View) : ∀ rs : List Row, (rewritten gap v rs).map Row.pos = rs.map Row.pos
  | x::y::rest => by
    have one : (((single gap v x).map Change.rows).getD [x]).map Row.pos = [x.pos] := by
      cases s : single gap v x with
      | none => rfl
      | some c => exact single_rows s
    unfold rewritten
    split
    · rename_i c p
      have two : c.rows.map Row.pos = [x.pos,y.pos] := by
        unfold TlsLower.pair at p
        simp only [bind,Option.bind_eq_some_iff,pure] at p
        obtain ⟨_,_,p⟩ := p
        split at p
        all_goals
          simp only [Option.bind_eq_some_iff,Option.some.injEq] at p
          obtain ⟨_,_,_,_,rfl⟩ := p
          dsimp only
          split <;> rfl
      rw [List.map_append,two,rewritten_places gap v rest]; rfl
    · rw [List.map_append,one,rewritten_places gap v (y::rest)]; rfl
  | [x] => by
    unfold rewritten
    cases s : single gap v x with
    | none => rfl
    | some c => exact single_rows s
  | [] => rfl

/-- What an access has to look like to be rewritten alone. -/
theorem single_needs {v : View} {x : Row} {c : Change} (made : single none v x = some c) : x.record.code = 21 ∨ x.record.code = 17 ∨
    (x.record.code = 35 ∧ v.read x.record.offset 2 = [0xff,0x10]) ∨ x.record.addend = minusFour ∧ x.record.offset + 4 ≤ v.text.size ∧
      ((x.record.code = 22 ∧ (ieForm (v.before x.record.offset 3)).isSome) ∨ (x.record.code = 34 ∧ (descForm (v.before x.record.offset 3)).isSome) ∨
        (x.record.code = 44 ∧ (apxForm 0x8b (v.before x.record.offset 4)).isSome) ∨ (x.record.code = 45 ∧ (apxForm 0x8d (v.before x.record.offset 4)).isSome) ∨
        (x.record.code = 50 ∧ (evexForm (v.before x.record.offset 6)).isSome)) := by
  unfold single at made
  dsimp only at made
  split at made
  · exact .inl ‹_›
  · exact .inr (.inl ‹_›)
  · rename_i e
    by_cases same : (v.read x.record.offset 2 == [0xff,0x10]) = true
    · exact .inr (.inr (.inl ⟨e,eq_of_beq same⟩))
    · simp [guard,same,failure,bind] at made
  · by_cases low : (x.record.addend == minusFour && decide (x.record.offset+4 ≤ v.text.size)) = true
    case neg => simp only [guard,low,failure,bind,Option.bind,Bool.false_eq_true,ite_false] at made; cases made
    simp only [guard,low,bind,Option.bind,pure,ite_true] at made
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at low
    refine .inr (.inr (.inr ⟨low.1,low.2,?_⟩))
    simp only [Functor.map,Option.map_eq_some_iff] at made
    obtain ⟨f,form,_⟩ := made
    split at form
    · exact .inl ⟨‹_›,by rw [form]; rfl⟩
    · exact .inr (.inl ⟨‹_›,by rw [form]; rfl⟩)
    · exact .inr (.inr (.inl ⟨‹_›,by rw [form]; rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨‹_›,by rw [form]; rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨‹_›,by rw [form]; rfl⟩)))
    · cases form

/-- What an access has to look like to be rewritten with the call in the next row. -/
theorem pair_needs {v : View} {x y : Row} {c : Change} (made : pair none v x y = some c) : ∃ f c',
    (x.record.code = 19 ∧ (gdForm (v.before x.record.offset 4) (v.after x.record.offset 15)).or (gdForm (v.before x.record.offset 3) (v.after x.record.offset 15)) = some (f,c') ∨
      x.record.code = 20 ∧ ldForm (v.before x.record.offset 3) (v.after x.record.offset 15) = some (f,c')) ∧
    y.record.offset = x.record.offset + c'.delta ∧ y.record.code ∈ c'.codes ∧ y.record.addend = c'.addend ∧ v.symbol y.record resolver = true ∧
      x.record.offset - f.back + f.code.length ≤ v.text.size := by
  unfold pair at made
  simp only [bind,Option.bind_eq_some_iff,Option.elim] at made
  obtain ⟨_,_,made⟩ := made
  split at made
  all_goals
    simp only [Option.bind_eq_some_iff] at made
    obtain ⟨⟨f,c'⟩,form,_,rest,_⟩ := made
  case h_3 => cases form
  all_goals
    simp only [guard] at rest
    split at rest
    case isFalse => cases rest
    rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨⟨at_,code⟩,addend⟩,call⟩,fits⟩ := ok
  · exact ⟨f,c',.inl ⟨‹_›,form⟩,at_,code,addend,call,fits⟩
  · exact ⟨f,c',.inr ⟨‹_›,form⟩,at_,code,addend,call,fits⟩

/-- Rows that name no TLS access stay as they are. -/
theorem rewritten_plain {gap : Option Nat} {v : View} : ∀ {rs : List Row}, (∀ r ∈ rs, tlsCode r.record.code = false) → rewritten gap v rs = rs := by
  have one {x : Row} (h : tlsCode x.record.code = false) : single gap v x = none := by
    unfold single
    dsimp only
    split
    all_goals first
      | (rename_i e; rw [e] at h; cases h; done)
      | skip
    split
    all_goals first
      | (rename_i e; rw [e] at h; cases h; done)
      | (simp only [Functor.map,bind,Option.bind,guard]; repeat' split)
    all_goals first
      | rfl
      | (rename_i e; rw [e] at h; cases h)
  have two {x y : Row} (h : tlsCode x.record.code = false) : TlsLower.pair gap v x y = none := by
    unfold TlsLower.pair
    dsimp only
    split
    all_goals first
      | (rename_i e; rw [e] at h; cases h; done)
      | simp
  intro rs all
  induction rs with
  | nil => rfl
  | cons x rest ih =>
    have hx := all x List.mem_cons_self
    cases rest with
    | nil => simp [rewritten,one hx]
    | cons y rest => simp only [rewritten,two hx,one hx,Option.map_none,Option.getD_none,ih fun r m => all r (List.mem_cons_of_mem _ m),List.singleton_append]

/-- **Each table for loaded contents has the planned rows after the rewriting.** -/
theorem lower_rows {b out : ByteArray} {f g : FileInfo} {gap : Option Nat} (ok : lower b f gap = .ok (out,g)) {t s : Section}
    (mt : t ∈ f.sections.toList) (kind : t.kind = 4) (stride : t.stride = 24) (fits : t.start+t.size ≤ b.size)
    (target : f.sections[t.info]? = some s) (loaded : s.flags &&& 2 ≠ 0) :
    ∀ r ∈ results b f gap t s, StaticRelocations.row out r.pos = r.record := by
  unfold lower at ok
  split at ok
  · rename_i idle
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,_⟩ := ok
    have own : ∀ r ∈ rowsAt b t, StaticRelocations.row b r.pos = r.record := by
      intro r m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      rfl
    unfold results
    split
    · rename_i code
      rw [rewritten_plain]
      · exact own
      intro r m
      rw [Bool.eq_false_iff]
      intro tls
      have : (tables b f) = [] := by simpa [needed] using idle
      unfold tables at this
      rw [List.filterMap_eq_nil_iff] at this
      have := this t mt
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at code
      have some_ : (rowsAt b t).any (fun r => tlsCode r.record.code) = true := List.any_eq_true.mpr ⟨r,m,tls⟩
      simp [kind,stride,fits,target,code,some_,guard,pure,bind] at this
    · exact own
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨_,all,ok⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,_⟩ := ok
    have := List.all_eq_true.mp (checked all) t mt
    simpa [kind,stride,fits,target,loaded] using this
  · cases ok

#print axioms handled
#print axioms lower_rows
#print axioms rewritten_places
end LinkReference.TlsLower
