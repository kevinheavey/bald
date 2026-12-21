import LinkBatchWeak

/-! Scan the entire nonlocal suffix with the generated ELF symbol
and string readers. Preserve the input byte strings and the actual
weak-undefined predicate, even for rows with no incoming edges. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

structure Spelling where
  bytes : List Nat
  weak : Bool

def Spelling.query (s : Spelling) : Query := (some (key s.bytes),s.weak)

def spelling (s : Objects.Symbol) : Spelling := ⟨s.name,weakZero s⟩

def names (f : FileInfo) := (f.symbols.toList.drop (firstNonlocal f)).map spelling

def readName (b : ByteArray) (f : FileInfo) (n : Nat) : Result Spelling := do
  let raw ← Binding.rowAt b f n
  match raw with
  | none => fail .arrayOutOfBounds
  | some (s,word) =>
    let binding ← bald_elf_replace_resolve.bald_elf_replace_elf.Symbol.impl.binding s
    let bytes := word.val.map UScalar.val
    if binding.val = 0 then fail .panic
    else ok ⟨bytes,binding.val == 2 && s.shndx.val == 0 && LinkReserved.ordinary bytes⟩

def scanNames (b : ByteArray) (f : FileInfo) :=
  let first := number b (number b 40 8 + f.table*64 + 44) 4
  (List.range (count f - first)).mapM (fun i => readName b f (first + i))

variable {b : ByteArray} {f : FileInfo} {idx : Nat} {md : Metadata}

/-- The binding passed to the selector is exactly the one returned
by the translated ELF reader, including local and GNU unique rows. -/
theorem raw_binding (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    (file : Nat) {i : Nat} {sym : Objects.Symbol} (slot : f.symbols[i]? = some sym) :
    ∃ s word, Binding.rowAt b f i = ok (some (s,word)) ∧
      bald_elf_replace_resolve.bald_elf_replace_elf.Symbol.impl.binding s =
        ok (Extracted.bindingByte (fromSymbol file i sym)) := by
  obtain ⟨s,word,atRow,same⟩ := Binding.read_row size (tables read) slot
  have info : s.info.val < 256 := by scalar_tac
  have bound : (fromSymbol file i sym).binding < 16 := by
    change sym.binding < 16
    rw [Objects.Symbol.binding,← same.info]
    omega
  refine ⟨s,word,atRow.rowAt_ok,?_⟩
  rw [Binding.binding]
  exact congrArg ok (UScalar.eq_of_val_eq (same.header.1.trans (Extracted.binding_value bound).symm))

variable {o : LinkResolve.Object}

private theorem declared_length (read : readInfoAs 8 1 b = .ok f)
    (decl : Declarations idx b f o) (size : b.size ≤ Std.Usize.max) :
    firstNonlocal f + (names f).length = count f := by
  have first : firstNonlocal f ≤ f.symbols.size := by
    by_cases empty : f.table = 0
    · rw [(anonymous_table read empty).2.1]
      omega
    exact (decl.partition empty).bound
  obtain ⟨_,_,_,_,_,_,_,_,limit,_,_,_,total,_⟩ := tables read
  simp only [count,names,List.length_map,List.length_drop,Array.length_toList]
  omega

private theorem declared_slot (read : readInfoAs 8 1 b = .ok f)
    (decl : Declarations idx b f o) (size : b.size ≤ Std.Usize.max)
    {i : Nat} {x : Spelling} (atName : (names f)[i]? = some x) :
    readName b f (firstNonlocal f + i) = ok x ∧ symbolAt idx f (firstNonlocal f + i) = x.query := by
  rw [names,List.getElem?_map,List.getElem?_drop,Array.getElem?_toList] at atName
  obtain ⟨sym,slot,rfl⟩ := Option.map_eq_some_iff.mp atName
  have present : f.table ≠ 0 := by
    intro empty
    have := (anonymous_table read empty).1
    have := (Array.getElem?_eq_some_iff.mp slot).1
    omega
  have part := decl.partition present
  have nz : firstNonlocal f ≠ 0 := Nat.ne_of_gt part.nonempty
  have gl : sym.binding ≠ 0 := fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) ((part.local_iff slot).mpr h)
  obtain ⟨s,bytes,atRow,same⟩ := Binding.read_row size (tables read) slot
  simp [readName,atRow.rowAt_ok,Binding.binding,same.spelling,same.header.1,same.sect,
    symbolAt,nz,slot,markerRef,Spelling.query,spelling,weakZero,gl]

private theorem scan_all {xs : List Spelling} {start : Nat} {read : Nat → Result Spelling}
    (slots : ∀ i x, xs[i]? = some x → read (start+i) = ok x) :
    (List.range xs.length).mapM (fun i => read (start+i)) = ok xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (start := start+1) (by
      intro i y h
      rw [Nat.add_right_comm,Nat.add_assoc]
      exact slots (i+1) y h)
    rw [List.length_cons,List.range_succ_eq_map,List.mapM_cons,
      slots 0 x rfl,List.mapM_map]
    have align : (fun i => read (start+i)) ∘ Nat.succ = fun i => read (start+1+i) := by
      funext i
      simp only [Function.comp_apply]
      congr 1
      omega
    simp only [align,tail,bind_tc_ok]
    rfl

theorem scan_declared (read : readInfoAs 8 1 b = .ok f)
    (decl : Declarations idx b f o) (size : b.size ≤ Std.Usize.max) :
    scanNames b f = ok (names f) := by
  rw [scanNames,← firstNonlocal_input read,← declared_length read decl size,Nat.add_sub_cancel_left]
  exact scan_all (fun _ _ slot => (declared_slot read decl size slot).1)

theorem names_length (read : readInfoAs 8 1 b = .ok f)
    (parsed : metadata idx b .reference f = .ok md) (size : b.size ≤ Std.Usize.max) :
    firstNonlocal f + (names f).length = count f :=
  declared_length read (declarations parsed) size

theorem name_slot (read : readInfoAs 8 1 b = .ok f)
    (parsed : metadata idx b .reference f = .ok md) (size : b.size ≤ Std.Usize.max)
    {i : Nat} {x : Spelling} (atName : (names f)[i]? = some x) :
    readName b f (firstNonlocal f + i) = ok x ∧ symbolAt idx f (firstNonlocal f + i) = x.query :=
  declared_slot read (declarations parsed) size atName

theorem scan_names (read : readInfoAs 8 1 b = .ok f)
    (parsed : metadata idx b .reference f = .ok md) (size : b.size ≤ Std.Usize.max) :
    scanNames b f = ok (names f) :=
  scan_declared read (declarations parsed) size

end LinkReference.Batch
