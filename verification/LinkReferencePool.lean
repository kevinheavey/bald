import LinkReferenceElf
import LinkReferenceStrings

/-! Read byte names back from the two emitted string tables. A repeated
name may reuse the first occurrence, but a prefix is not a match. -/
namespace LinkReference
open LinkObjects Relr.Elf Relr.Elf.Objects

theorem pool_split {name : Name} {names : List Name} (mem : name ∈ names ∨ name = []) :
    ∃ pre rest, pool names = pre ++ (name ++ 0 :: rest) ∧ pre.length = nameOffset name names := by
  by_cases empty : name = []
  · subst name
    exact ⟨[],_,rfl,rfl⟩
  have h := mem.resolve_right empty
  simp only [nameOffset,List.isEmpty_iff,empty,ite_false]
  clear mem
  induction names with
  | nil => contradiction
  | cons x xs ih =>
    have cons : pool (x :: xs) = 0 :: (x ++ pool xs) := by simp [pool]
    rw [cons,offset]
    by_cases same : x = name
    · subst x
      exact ⟨[0],_,rfl,by simp⟩
    rw [ite_eq_right (by simpa using same)]
    obtain ⟨before,after,split,len⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm same))
    rw [split]
    exact ⟨0 :: (x ++ before),after,by simp,by simp [len]; omega⟩

def Present (b : ByteArray) (cs : List Cell) := ∀ c ∈ cs, number b c.pos c.width = c.val

theorem Present.append {b xs ys} (h : Present b (xs ++ ys)) : Present b xs ∧ Present b ys :=
  ⟨fun c m => h c (List.mem_append_left _ m),fun c m => h c (List.mem_append_right _ m)⟩

theorem literal_read {b p xs i n} (ok : Present b (literalCells p xs)) (m : xs[i]? = some n) :
    bytes b (p+i) = n := by
  have cell : Cell.mk (p+i) 1 n ∈ literalCells p xs :=
    List.mem_map.mpr ⟨(i,n),List.mk_mem_indexed_iff_getElem?.mpr m,rfl⟩
  have h : number b (p+i) 1 = n := ok _ cell
  simpa [number,Relr.Store.read,Relr.value] using h

theorem pool_read {b : ByteArray} {p : Nat} {name : Name} {names : List Name}
    (ok : Present b (literalCells p (pool names))) (span : p + (pool names).length ≤ b.size)
    (mem : name ∈ names ∨ name = []) (valid : 0 ∉ name) :
    stringAt b (p + nameOffset name names) (p + (pool names).length) = .ok name := by
  obtain ⟨pre,rest,split,len⟩ := pool_split mem
  rw [← len]
  apply string_iff.mpr
  refine ⟨span,by simp only [split,List.length_append,List.length_cons]; omega,?_,?_⟩
  · rw [Nat.add_assoc]
    apply literal_read ok
    rw [split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_right (by omega),Nat.sub_self]
    rfl
  · intro j bound
    refine ⟨?_,fun zero => valid (zero ▸ List.getElem_mem bound)⟩
    rw [Nat.add_assoc]
    symm
    apply literal_read ok
    rw [split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left bound,List.getElem?_eq_getElem bound]

end LinkReference
