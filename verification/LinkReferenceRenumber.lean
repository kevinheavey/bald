import LinkReferenceDefinitions
import LinkReferenceNames
import LinkResolveAlike

/-! The reference numbers its files anew for each part of the command. A file
read under two numbers looks the same to the choice of archive members. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects

private theorem public_key {xs : List Nat} (small : ∀ b ∈ xs, b < 256) : Public (key xs) = true := by
  by_cases nil : xs = []
  · subst nil; rfl
  · have := external_key small nil
    simp only [external] at this
    simp [Public,this]

private theorem local_private (file i : Nat) : Public (localKey file i) = false := by
  have pos : localKey file i ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (by decide : 0 < 257))
  have := local_key file i
  unfold external at this
  unfold Public
  rw [beq_false_of_ne pos,this]
  rfl

attribute [local irreducible] localKey

/-- What the choice of members sees of one definition. -/
private def seen (x : Defn) : Option (Nat × Bool × Bool × Nat) := if Public x.key then some x.sight else none

private theorem seen_same (n m i : Nat) (sym : Symbol) (small : ∀ c ∈ sym.name, c < 256) :
    seen (fromSymbol n i sym) = seen (fromSymbol m i sym) := by
  -- Each side is reduced on its own, since comparing two file numbers in the kernel is slow.
  by_cases loc : sym.binding = 0
  · have none_ (k : Nat) : seen (fromSymbol k i sym) = none := by
      have key_ : (fromSymbol k i sym).key = localKey k i := by simp only [fromSymbol,loc,ite_true]
      unfold seen
      rw [key_,local_private,ite_eq_right Bool.false_ne_true]
    rw [none_,none_]
  · have some_ (k : Nat) : seen (fromSymbol k i sym) = some (key sym.name,sym.binding == 2,
        (if isCommon sym.sect then some sym.name else none).isNone,if isCommon sym.sect then 1 else sym.kind) := by
      have key_ : (fromSymbol k i sym).key = key sym.name := by simp only [fromSymbol,loc,ite_false]
      unfold seen Defn.sight
      rw [key_,public_key small,ite_eq_left rfl]
      simp only [fromSymbol,Defn.weak]
    rw [some_,some_]

private theorem seen_all (xs : List Defn) : (xs.filter fun x => Public x.key).map Defn.sight = xs.filterMap seen := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filterMap_cons]
    unfold seen
    cases Public x.key with
    | false => exact ih
    | true => exact congrArg _ ih

private theorem rows_sight {f : FileInfo} (n m : Nat) (rows : List (Nat × Symbol)) (small : ∀ r ∈ rows, ∀ c ∈ r.2.name, c < 256) :
    ((rows.map (declaration n f)).filterMap Prod.fst).filterMap seen = ((rows.map (declaration m f)).filterMap Prod.fst).filterMap seen := by
  rw [List.filterMap_filterMap,List.filterMap_filterMap,List.filterMap_map,List.filterMap_map]
  induction rows with
  | nil => simp only [List.filterMap_nil]
  | cons r rows ih =>
    have one : ((fun x : Declaration => x.1.bind seen) ∘ declaration n f) r = ((fun x : Declaration => x.1.bind seen) ∘ declaration m f) r := by
      obtain ⟨i,sym⟩ := r
      have norm (k : Nat) : ((fun x : Declaration => x.1.bind seen) ∘ declaration k f) (i,sym) =
          if defines f sym then seen (fromSymbol k i sym) else none := by
        simp only [Function.comp,declaration]
        cases defines f sym <;> simp only [ite_true,Bool.false_eq_true,ite_false,Option.bind_some,Option.bind_none]
      rw [norm,norm,seen_same n m i sym (small (i,sym) List.mem_cons_self)]
    rw [List.filterMap_cons,List.filterMap_cons,one,ih fun r h => small r (List.mem_cons_of_mem _ h)]

/-- The numbers of a file make no difference. -/
theorem IndexedDeclarations.sight {n m : Nat} {b : ByteArray} {f : FileInfo} {o p : Object} (read : readInfoAs 8 1 b = .ok f)
    (left : IndexedDeclarations n b f o) (right : IndexedDeclarations m b f p) : o.sight = p.sight := by
  have table := tables read
  have small : ∀ r ∈ f.symbols.toList.indexed, ∀ c ∈ r.2.name, c < 256 := by
    rintro ⟨i,sym⟩ h
    obtain ⟨_,_,_,_,_,_,_,_,s⟩ := table.symbol (by simpa using List.mk_mem_indexed_iff_getElem?.mp h)
    exact s
  have refs : o.refs = p.refs := by
    have one (k : Nat) : (declarationRows k f).filterMap Prod.snd =
        f.symbols.toList.indexed.filterMap fun r => if demands r.2 then some ⟨key r.2.name,r.2.binding == 2⟩ else none := by
      rw [declarationRows,List.filterMap_map]
      rfl
    rw [left.references,right.references,one,one]
  unfold Object.sight
  rw [refs,left.definitions,right.definitions]
  rw [seen_all,seen_all,declarationRows,declarationRows,rows_sight n m _ small]

theorem IndexedDeclarations.clean {n : Nat} {b : ByteArray} {f : FileInfo} {o : Object} (read : readInfoAs 8 1 b = .ok f)
    (d : IndexedDeclarations n b f o) : o.Clean := by
  have table := tables read
  constructor
  · intro r h
    rw [d.references,declarationRows] at h
    obtain ⟨row,mem,e⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨i,sym⟩,at_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol (by simpa using List.mk_mem_indexed_iff_getElem?.mp at_)
    simp only [declaration] at e
    split at e
    · cases e; exact public_key small
    · cases e
  · intro x h common
    rw [d.definitions,declarationRows] at h
    obtain ⟨row,mem,e⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨i,sym⟩,at_,rfl⟩ := List.mem_map.mp mem
    have atRow : f.symbols[i]? = some sym := by simpa using List.mk_mem_indexed_iff_getElem?.mp at_
    obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol atRow
    simp only [declaration] at e
    split at e
    · rename_i defined
      cases e
      have kind : LinkIndex.isCommon sym.sect = true := by
        cases k : LinkIndex.isCommon sym.sect with
        | true => rfl
        | false => simp only [fromSymbol,k,Bool.false_eq_true,ite_false,Option.isSome_none] at common
      have bounds := (d.ordinaryBounds i sym atRow (by simp [ordinaryKind,kind])).2 defined
      have bound : sym.binding = 1 := by
        rcases bounds.2.2 with h | ⟨sec,h,_⟩ | h
        · rw [h] at kind; cases kind
        · have lt := (Array.getElem?_eq_some_iff.mp h).choose
          exact (LinkIndex.physical (Nat.lt_trans lt table.2.1) kind).elim
        · exact h.2.1
      have key_ : (fromSymbol n i sym).key = key sym.name := by simp only [fromSymbol,bound,Nat.one_ne_zero,ite_false]
      rw [key_]
      exact public_key small
    · cases e

/-- The same for the reader of the archive index. -/
theorem index_same {n m : Nat} {b : ByteArray} {u v : UnitFile} (left : indexUnit n b .reference = .ok u)
    (right : indexUnit m b .reference = .ok v) : u.object.sight = v.object.sight ∧ u.object.Clean ∧ v.object.Clean := by
  obtain ⟨f,read,more⟩ := bind_read left
  obtain ⟨md,cat,e⟩ := bind_read more
  obtain ⟨g,read',more'⟩ := bind_read right
  obtain ⟨md',cat',e'⟩ := bind_read more'
  cases e
  cases e'
  rw [read] at read'
  cases read'
  exact ⟨(indexed_declarations cat).sight read (indexed_declarations cat'),(indexed_declarations cat).clean read,(indexed_declarations cat').clean read⟩

#print axioms index_same
end LinkObjects
