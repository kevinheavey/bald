import BaldStage

/-! Stage 82: the relocations that stage 79 reads for a section name the same symbols as the tables of the file, in any of their forms. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
variable {σ : Type} [bald_output_apply_types.Foreign σ]

private theorem mapped {α β : Type} {k : α → ResultOf β} {u : α → Nat} {v : β → Nat} (same : ∀ x y, k x = .ok y → v y = u x) :
    ∀ {l : List α} {m}, l.mapM k = .ok m → m.map v = l.map u
  | [],m,h => by cases h; rfl
  | x::l,m,h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,one,h⟩ := bind_read h
    obtain ⟨ys,rest,h⟩ := bind_read h
    cases h
    rw [List.map_cons,List.map_cons,same x y one,mapped same rest]

/-- The rows of a table name the symbols that `symbolsOf` lists. -/
theorem rows_symbols {b : ByteArray} {f : FileInfo} {t : Objects.Section} {rs} (ok : Edited.rowsIn b f t = some rs) : rs.map (·.symbol) = Edited.symbolsOf b t := by
  unfold Edited.rowsIn at ok
  unfold Edited.symbolsOf
  split at ok
  · rename_i four
    rw [ite_eq_left four]
    split at ok
    · cases ok
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply,StaticRelocations.row,Nat.mul_comm 24 i]
    · cases ok
  · rename_i four
    rw [ite_eq_right four]
    cases e : StaticRelocations.records b f t with
    | error _ => rw [e] at ok; cases ok
    | ok r =>
      rw [e] at ok
      cases ok
      unfold StaticRelocations.records at e
      split at e
      case h_2 => cases e
      obtain ⟨_,_,e⟩ := bind_read e
      obtain ⟨table,made,e⟩ := bind_read e
      obtain ⟨_,_,e⟩ := bind_read e
      dsimp only at e
      obtain ⟨held,s,e⟩ : ∃ held s, table.rows.mapM (fun r => do
          need (r.symbol < f.symbols.size) "bad relocation symbol index"
          if table.hasAddends then return r
          return {r with addend := ← StaticRelocations.implicitWord held s r}) = .ok rs := by
        split at e
        · exact ⟨_,_,e⟩
        · obtain ⟨x,_,e⟩ := bind_read e
          exact ⟨x.1,x.2,e⟩
      rw [mapped (u := (·.symbol)) (fun x y one => ?_) e]
      · unfold StaticRelocations.decodeTable at made
        split at made
        · rename_i crel
          have : t.kind ≠ 9 := by rw [beq_iff_eq.mp crel]; decide
          rw [ite_eq_right (by simpa using this)]
          obtain ⟨_,_,made⟩ := bind_read made
          rw [made]
        · obtain ⟨_,check,made⟩ := bind_read made
          have nine := checked check
          simp only [Bool.and_eq_true] at nine
          rw [ite_eq_left nine.1.1]
          cases made
          rw [List.map_map]
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply,Nat.mul_comm 16 i]
      · obtain ⟨_,_,one⟩ := bind_read one
        split at one
        · cases one; rfl
        · obtain ⟨_,_,one⟩ := bind_read one
          cases one; rfl

/-- `rows` in `Agrees`, for what stage 79 says about a loaded section whose tables can be read. -/
theorem Reads.uses {u : Parsed σ} {b : ByteArray} {f : FileInfo} (h : Reads u b f) {s : Objects.Section} (ms : s ∈ f.sections.toList)
    (loaded : s.flags &&& 2 ≠ 0) (plain : s.flags &&& 0x800 = 0) {rs} (rows : Edited.rowsFor b f s = some rs) (n : Nat) :
    (∃ r ∈ u.rows s.index, r.r_info.val / 2^32 = n) ↔ ∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = s.index ∧ n ∈ Edited.symbolsOf b q := by
  have eq := h.relocations s ms loaded plain rs rows
  have left : (∃ r ∈ u.rows s.index, r.r_info.val / 2^32 = n) ↔ n ∈ rs.map (·.symbol) := by
    rw [← eq,List.map_map]; simp [record]
  rw [left]
  have right : (∃ q ∈ f.sections.toList, q.relocations = true ∧ q.info = s.index ∧ n ∈ Edited.symbolsOf b q) ↔ ∃ q ∈ tablesFor f s, n ∈ Edited.symbolsOf b q := by
    unfold tablesFor
    simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    exact ⟨fun ⟨q,m,r,i,u⟩ => ⟨q,⟨m,i,r⟩,u⟩,fun ⟨q,⟨m,i,r⟩,u⟩ => ⟨q,m,r,i,u⟩⟩
  rw [right]
  unfold Edited.rowsFor at rows
  clear eq left right
  revert rows rs
  generalize tablesFor f s = l
  intro rs rows
  clear * - rows
  induction l generalizing rs with
  | nil => cases rows; simp
  | cons t l ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rows
    obtain ⟨_,⟨x,first,y,rest,rfl⟩,rfl⟩ := rows
    have more := ih (rs := y.flatten) (by simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq]; exact ⟨y,rest,rfl⟩)
    rw [List.flatten_cons,List.map_append,List.mem_append,rows_symbols first]
    simp only [List.mem_cons,exists_eq_or_imp]
    exact or_congr Iff.rfl more

#print axioms rows_symbols
#print axioms Reads.uses
end BaldStage
