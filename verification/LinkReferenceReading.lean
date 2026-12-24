import LinkReferenceRenumber
import LinkReferenceTargets

/-! A file read under two numbers looks the same to the choice of archive
members, in both readings of a static link: `.reference`, and `.runtime` for
files with unwind tables or thread-local data. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects LinkReference.Targets
set_option maxHeartbeats 1000000
attribute [local irreducible] localKey fromSymbol

/-- A row under another number. -/
private def Moved (m i : Nat) (s : Symbol) (x : ResultOf Declaration) : ResultOf Declaration :=
  match x with
  | .error e => .error e
  | .ok r => .ok (r.1.map (fun _ => fromSymbol m i s),r.2)

private theorem moved_need {m i : Nat} {s : Symbol} {c : Bool} {e : String} {k : Unit → ResultOf Declaration} :
    Moved m i s (need c e >>= k) = (need c e >>= fun u => Moved m i s (k u)) := by
  cases c <;> rfl

private theorem read_moved (n m : Nat) (f : FileInfo) (i : Nat) (s : Symbol) :
    readDeclaration m .reference f (i,s) = Moved m i s (readDeclaration n .reference f (i,s)) := by
  unfold readDeclaration
  dsimp only
  repeat' first
    | rfl
    | rw [moved_need]
    | (refine congrArg (Bind.bind _) (funext fun _ => ?_))
    | split

private theorem index_moved (n m : Nat) (f : FileInfo) (i : Nat) (s : Symbol) :
    indexDeclaration m f (i,s) = Moved m i s (indexDeclaration n f (i,s)) := by
  unfold indexDeclaration
  dsimp only
  repeat' first
    | exact read_moved n m f i s
    | rfl
    | rw [moved_need]
    | (refine congrArg (Bind.bind _) (funext fun _ => ?_))
    | split

private theorem runtime_moved (n m : Nat) (f : FileInfo) (i : Nat) (s : Symbol) :
    runtimeDeclaration m f (i,s) = Moved m i s (runtimeDeclaration n f (i,s)) := by
  unfold runtimeDeclaration
  dsimp only
  repeat' first
    | exact read_moved n m f i s
    | rfl
    | rw [moved_need]
    | (refine congrArg (Bind.bind _) (funext fun _ => ?_))
    | split

/-- A reference of a row has the name of the row. -/
private def Named (s : Symbol) (x : ResultOf Declaration) : Prop := ∀ d r, x = .ok (d,some r) → r.key = key s.name

private theorem named_need {s : Symbol} {c : Bool} {e : String} {k : Unit → ResultOf Declaration} (h : ∀ u, Named s (k u)) :
    Named s (need c e >>= k) := by
  cases c
  · intro d r e; cases e
  · exact h ()

private theorem read_named (n : Nat) (f : FileInfo) (i : Nat) (s : Symbol) : Named s (readDeclaration n .reference f (i,s)) := by
  unfold readDeclaration
  dsimp only
  repeat' first
    | (intro d r e; cases e; rfl)
    | (intro d r e; cases e; done)
    | (refine named_need fun _ => ?_)
    | split

private theorem index_named (n : Nat) (f : FileInfo) (i : Nat) (s : Symbol) : Named s (indexDeclaration n f (i,s)) := by
  unfold indexDeclaration
  dsimp only
  repeat' first
    | exact read_named n f i s
    | (intro d r e; cases e; rfl)
    | (intro d r e; cases e; done)
    | (refine named_need fun _ => ?_)
    | split

private theorem runtime_named (n : Nat) (f : FileInfo) (i : Nat) (s : Symbol) : Named s (runtimeDeclaration n f (i,s)) := by
  unfold runtimeDeclaration
  dsimp only
  repeat' first
    | exact read_named n f i s
    | (intro d r e; cases e; rfl)
    | (intro d r e; cases e; done)
    | (refine named_need fun _ => ?_)
    | split

/-- The reader of one row in each mode. -/
private def rowOf (mode : ReadMode) (n : Nat) (f : FileInfo) : Nat × Symbol → ResultOf Declaration :=
  match mode with
  | .certificate => readDeclaration n mode f
  | .reference => indexDeclaration n f
  | .pic => fun row => if gotDeclaration row.2 then pure (none,none) else indexDeclaration n f row
  | .runtime | .picRuntime => fun row => if runtimeKind row.2 then runtimeDeclaration n f row else indexDeclaration n f row

private theorem row_moved {mode : ReadMode} (static : Static mode) (n m : Nat) (f : FileInfo) (i : Nat) (s : Symbol) :
    rowOf mode m f (i,s) = Moved m i s (rowOf mode n f (i,s)) := by
  rcases static with rfl | rfl
  · exact index_moved n m f i s
  · unfold rowOf
    dsimp only
    split
    · exact runtime_moved n m f i s
    · exact index_moved n m f i s

private theorem row_named {mode : ReadMode} (static : Static mode) (n : Nat) (f : FileInfo) (i : Nat) (s : Symbol) :
    Named s (rowOf mode n f (i,s)) := by
  rcases static with rfl | rfl
  · exact index_named n f i s
  · unfold rowOf
    dsimp only
    split
    · exact runtime_named n f i s
    · exact index_named n f i s

/-- The rows of the symbol table, for the object that they make. -/
private theorem table_rows {mode : ReadMode} {n : Nat} {b : ByteArray} {f : FileInfo} {md : Metadata} (static : Static mode)
    (ok : catalogue n b mode f = .ok md) : ∃ rows, f.symbols.toList.indexed.mapM (rowOf mode n f) = .ok rows ∧
      md.object.defs = rows.filterMap Prod.fst ∧ md.object.refs = rows.filterMap Prod.snd := by
  unfold catalogue declarationTable at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨rows,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  refine ⟨rows,read,rfl,?_⟩
  rcases static with rfl | rfl <;> rfl

private theorem rows_same {mode : ReadMode} (static : Static mode) {n m : Nat} {f : FileInfo} {xs : List (Nat × Symbol)}
    (small : ∀ r ∈ xs, ∀ c ∈ r.2.name, c < 256) {rows rows' : List Declaration} (left : xs.mapM (rowOf mode n f) = .ok rows)
    (right : xs.mapM (rowOf mode m f) = .ok rows') :
    (rows.filterMap Prod.fst).filterMap seen = (rows'.filterMap Prod.fst).filterMap seen ∧ rows.filterMap Prod.snd = rows'.filterMap Prod.snd := by
  induction xs generalizing rows rows' with
  | nil => cases left; cases right; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨i,s⟩ := x
    rw [List.mapM_cons] at left right
    obtain ⟨a,one,more⟩ := bind_read left
    obtain ⟨as,rest,e⟩ := bind_read more
    cases e
    obtain ⟨b,one',more'⟩ := bind_read right
    obtain ⟨bs,rest',e⟩ := bind_read more'
    cases e
    obtain ⟨h1,h2⟩ := ih (fun r h => small r (List.mem_cons_of_mem _ h)) rest rest'
    have self := row_moved static n n f i s
    have other := row_moved static n m f i s
    rw [one] at self other
    rw [one'] at other
    simp only [Moved] at self other
    injection self with self
    injection other with other
    have self : a.1 = a.1.map fun _ => fromSymbol n i s := by conv => lhs; rw [self]
    have fst : b.1 = a.1.map fun _ => fromSymbol m i s := by rw [other]
    have snd : b.2 = a.2 := by rw [other]
    constructor
    · rw [List.filterMap_cons,List.filterMap_cons,fst,self]
      cases a.1 with
      | none => exact h1
      | some _ =>
        simp only [Option.map_some,List.filterMap_cons,seen_same n m i s (small (i,s) List.mem_cons_self),h1]
    · rw [List.filterMap_cons,List.filterMap_cons,snd,h2]

/-- The numbers of a file make no difference, in both readings. -/
theorem catalogue_same {mode : ReadMode} (static : Static mode) {n m : Nat} {b : ByteArray} {f : FileInfo} {md md' : Metadata}
    (read : readInfoAs 8 1 b = .ok f) (left : catalogue n b mode f = .ok md) (right : catalogue m b mode f = .ok md') :
    md.object.sight = md'.object.sight := by
  have table := tables read
  obtain ⟨rows,h,d,r⟩ := table_rows static left
  obtain ⟨rows',h',d',r'⟩ := table_rows static right
  obtain ⟨e1,e2⟩ := rows_same static (by
    rintro ⟨i,sym⟩ mem
    obtain ⟨_,_,_,_,_,_,_,_,s⟩ := table.symbol (by simpa using List.mk_mem_indexed_iff_getElem?.mp mem)
    exact s) h h'
  unfold Object.sight
  rw [seen_all,seen_all,d,d',r,r',e1,e2]

theorem catalogue_clean {mode : ReadMode} (static : Static mode) {n : Nat} {b : ByteArray} {f : FileInfo} {md : Metadata}
    (read : readInfoAs 8 1 b = .ok f) (ok : catalogue n b mode f = .ok md) : md.object.Clean := by
  have table := tables read
  constructor
  · intro r mem
    obtain ⟨rows,h,_,refs⟩ := table_rows static ok
    rw [refs] at mem
    obtain ⟨⟨d,q⟩,here,e⟩ := List.mem_filterMap.mp mem
    cases e
    obtain ⟨⟨i,s⟩,at_,made⟩ := (read_map h _).mp here
    obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol (by simpa using List.mk_mem_indexed_iff_getElem?.mp at_)
    rw [row_named static n f i s d r made]
    exact public_key small
  · intro x mem common
    obtain ⟨name,e⟩ := Option.isSome_iff_exists.mp common
    obtain ⟨k,small⟩ := ((catalogued static read ok).1 x mem).common name e
    rw [k]
    exact public_key small

#print axioms catalogue_same
#print axioms catalogue_clean
end LinkObjects
