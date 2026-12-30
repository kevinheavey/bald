import SeedCollect
import ServeStep

/-! The names that an object notes in the table of names behind archives: those that it defines and whose first archive member comes before it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
open LinkResolve (Object Provides)
namespace SeedNames
open SeedRows (Seed Keys Global Object_ Added Marks DefinitionSeed first strength)
open DrainRun (Archives)
open ProviderPick (label)
variable {σ : Type} [Foreign σ] [Calls σ]
private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The global symbols of an object that define a name. -/
def Defines (obj : ObjectFile (σ := σ)) (keys : Keys) (n : List Std.U8) : Prop :=
  ∃ (j : Std.Usize) (s : bald_elf_abi.Sym) (m : Slice Std.U8) (h c : Std.U64), first obj ≤ j.val ∧ obj.symbols.val[j.val]? = some s ∧ s.st_shndx.val ≠ 0 ∧
    ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (m,h,c) ∧ m.val = n

/-- The table finds the entry of each name of the object. `num` numbers the names. -/
def Finds (a : Archives) (t : LazyTable) (keys : Keys) (num : List Std.U8 → Nat) (obj : ObjectFile (σ := σ)) : Prop :=
  ∀ (j : Std.Usize) n h c, ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (n,h,c) →
    (LazyTable.may_contain t h = ok false → a.entry (num n.val) = none) ∧ ∀ o, t.entry h c n.len = ok o → o = a.entry (num n.val)

private theorem both_ways {A B : Type} {P : A → B → Prop} {l : List A} {r : List B} (each : List.Forall₂ P l r) :
    (∀ x ∈ l, ∃ y ∈ r, P x y) ∧ ∀ y ∈ r, ∃ x ∈ l, P x y := by
  induction each with
  | nil => exact ⟨nofun,nofun⟩
  | cons h _ ih =>
    refine ⟨fun x hx => ?_,fun y hy => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_,List.mem_cons_self,h⟩
      · obtain ⟨y,hy,w⟩ := ih.1 x hx; exact ⟨y,List.mem_cons_of_mem _ hy,w⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_,List.mem_cons_self,h⟩
      · obtain ⟨x,hx,w⟩ := ih.2 y hy; exact ⟨x,List.mem_cons_of_mem _ hx,w⟩

/-- **An object notes a name of the archives exactly if it defines the name, and the first member with the name comes before it.** The object
has no default versions. -/
theorem notes_exact {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {par} {a : Archives} {t : LazyTable} {keys : Keys}
    {num : List Std.U8 → Nat} {obj : ObjectFile (σ := σ)} (known : Object_ keys obj) (unversioned : obj.versioned_globals = false) (finds : Finds a t keys num obj)
    (one : ∀ k l e f, a.entry k = some e → a.entry l = some f → label e = label f → k = l) {file : Std.Usize} {seed seed' : Seed} (empty : seed.shadows.val = [])
    (run : bald_resolve_extract_seed_inputs.collect_object_seed (σ := σ) false names par keys file obj t rename false seed = ok seed')
    {k : Nat} {e : EntryRef} (entry : a.entry k = some e) {found m} (at_ : e.as_match t = ok found) (index : found.member.index = ok m) :
    (∃ f ∈ seed'.shadows.val, label f = label e) ↔ (∃ n, Defines obj keys n ∧ num n = k) ∧ ¬file.val < m.val := by
  obtain ⟨es,ds,qss,gets,plain,each⟩ := SeedCollect.seeds_exact known run
  obtain ⟨rfl,rfl⟩ := plain unversioned
  rw [gets.names,empty]
  simp only [List.nil_append,Added.all,List.mem_flatten,List.mem_map]
  obtain ⟨each_symbol,each_added⟩ := both_ways each
  constructor
  · rintro ⟨f,⟨_,⟨x,mx,rfl⟩,mf⟩,same⟩
    obtain ⟨i,_,j,s,n,h,c,ej,here,read,which⟩ := each_added x mx
    rcases which with ⟨_,rfl⟩ | ⟨o,look,which⟩
    · cases mf
    have is := (finds j n h c read).2 o look
    cases o with
    | none => obtain rfl := which; cases mf
    | some e' =>
      obtain ⟨_,marks⟩ := which
      unfold Marks at marks
      split at marks
      · rw [marks.1] at mf; cases mf
      · rename_i defined
        obtain ⟨found',m',_,h1,h2,_,h3,_⟩ := marks
        rw [h3] at mf
        split at mf
        · cases mf
        rename_i behind
        obtain rfl := List.mem_singleton.mp mf
        have key := one _ _ _ _ entry is.symm same.symm
        rw [← key,entry] at is
        cases is
        cases ok_inj (at_.symm.trans h1)
        cases ok_inj (index.symm.trans h2)
        exact ⟨⟨_,⟨j,s,n,h,c,by omega,here,defined,read,rfl⟩,key.symm⟩,behind⟩
  · rintro ⟨⟨_,⟨j,s,n,h,c,from_,here,defined,read,rfl⟩,rfl⟩,behind⟩
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨x,mx,j',s',n',h',c',ej,here',read',which⟩ := each_symbol (j.val - first obj) (List.mem_range.mpr (by omega))
    obtain rfl : j' = j := UScalar.eq_of_val_eq (by omega)
    cases here.symm.trans here'
    cases ok_inj (read.symm.trans read')
    refine ⟨e,⟨_,⟨x,mx,rfl⟩,?_⟩,rfl⟩
    rcases which with ⟨out,_⟩ | ⟨o,look,which⟩
    · rw [(finds _ _ _ _ read).1 out] at entry; cases entry
    obtain rfl := ((finds _ _ _ _ read).2 o look).trans entry
    obtain ⟨_,marks⟩ := which
    unfold Marks at marks
    rw [ite_eq_right defined] at marks
    obtain ⟨found',m',_,h1,h2,_,h3,_⟩ := marks
    cases ok_inj (at_.symm.trans h1)
    cases ok_inj (index.symm.trans h2)
    rw [h3,ite_eq_right behind]
    exact List.mem_singleton.mpr rfl

/-- A definition of an object that is to go into the table: the entry of its name, how strong it is, and what Bald writes down. -/
abbrev Row := EntryRef × bald_resolve_extract_pipeline.bald_resolve_lazy_table.Definition × DefinitionSeed

/-- Global symbol `i` gives the row `r`: it defines the name, and the file comes before the first member that has it. -/
def Gives (t : LazyTable) (keys : Keys) (obj : ObjectFile (σ := σ)) (file : Std.Usize) (i : Nat) (r : Row) : Prop :=
  ∃ (j : Std.Usize) (s : bald_elf_abi.Sym) (n : Slice Std.U8) (h c : Std.U64) (found : _) (m : Std.Usize), j.val = first obj + i ∧ obj.symbols.val[j.val]? = some s ∧ s.st_shndx.val ≠ 0 ∧
    ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (n,h,c) ∧ t.entry h c n.len = ok (some r.1) ∧ r.1.as_match t = ok found ∧
    found.member.index = ok m ∧ file.val < m.val ∧ r.2.1 = strength s ∧ bald_resolve_extract_seed_inputs.DefinitionSeed.new found r.2.1 = ok r.2.2

/-- One symbol gives at most one row. -/
private theorem one_row {a' : Archives} {t : LazyTable} {keys : Keys} {num : List Std.U8 → Nat} {obj : ObjectFile (σ := σ)} (finds : Finds a' t keys num obj) {file : Std.Usize} {i : Nat} {a : Added} (global : Global t keys obj file (first obj) i a) :
    ∃ rows : List Row, a.raises = rows.map (·.2.2) ∧ ∀ r, r ∈ rows ↔ Gives t keys obj file i r := by
  obtain ⟨j,s,n,h,c,ej,here,read,which⟩ := global
  have same {r} (g : Gives t keys obj file i r) : s.st_shndx.val ≠ 0 ∧ t.entry h c n.len = ok (some r.1) ∧ ∃ found m, r.1.as_match t = ok found ∧
      found.member.index = ok m ∧ file.val < m.val ∧ r.2.1 = strength s ∧ bald_resolve_extract_seed_inputs.DefinitionSeed.new found r.2.1 = ok r.2.2 := by
    obtain ⟨j',s',n',h',c',found,m,ej',here',defined,read',look,rest⟩ := g
    obtain rfl : j' = j := UScalar.eq_of_val_eq (by omega)
    cases here.symm.trans here'
    cases ok_inj (read.symm.trans read')
    exact ⟨defined,look,found,m,rest⟩
  have none_ (h0 : a.raises = []) (no : ∀ r, ¬Gives t keys obj file i r) : ∃ rows : List Row, a.raises = rows.map (·.2.2) ∧ ∀ r, r ∈ rows ↔ Gives t keys obj file i r :=
    ⟨[],h0,fun r => ⟨nofun,fun g => (no r g).elim⟩⟩
  rcases which with ⟨out,rfl⟩ | ⟨o,look,which⟩
  · exact none_ rfl fun r g => by cases ((finds j n h c read).1 out).symm.trans ((finds j n h c read).2 _ (same g).2.1).symm
  cases o with
  | none =>
    obtain rfl := which
    exact none_ rfl fun r g => by cases ok_inj (look.symm.trans (same g).2.1)
  | some e =>
    obtain ⟨_,marks⟩ := which
    unfold Marks at marks
    split at marks
    · rename_i undefined
      exact none_ marks.2 fun r g => (same g).1 undefined
    rename_i defined
    obtain ⟨found,m,d,h1,h2,h3,_,h5⟩ := marks
    by_cases before : file.val < m.val
    · rw [ite_eq_left before] at h5
      refine ⟨[(e,strength s,d)],h5,fun r => ?_⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨j,s,n,h,c,found,m,ej,here,defined,read,look,h1,h2,before,rfl,h3⟩
      · intro g
        obtain ⟨_,look',found',m',a1,_,_,a4,a5⟩ := same g
        obtain ⟨e',st,d'⟩ := r
        dsimp only at look' a1 a4 a5
        cases ok_inj (look.symm.trans look')
        cases ok_inj (h1.symm.trans a1)
        subst a4
        cases ok_inj (h3.symm.trans a5)
        rfl
    · rw [ite_eq_right before] at h5
      refine none_ h5 fun r g => ?_
      obtain ⟨_,look',found',m',a1,a2,a3,_⟩ := same g
      cases ok_inj (look.symm.trans look')
      cases ok_inj (h1.symm.trans a1)
      cases ok_inj (h2.symm.trans a2)
      exact before a3

private theorem all_rows {a' : Archives} {t : LazyTable} {keys : Keys} {num : List Std.U8 → Nat} {obj : ObjectFile (σ := σ)} (finds : Finds a' t keys num obj) {file : Std.Usize} {is : List Nat} {qss : List Added}
    (each : List.Forall₂ (Global t keys obj file (first obj)) is qss) : ∃ rows : List Row, (Added.all qss).raises = rows.map (·.2.2) ∧ ∀ r, r ∈ rows ↔ ∃ i ∈ is, Gives t keys obj file i r := by
  induction each with
  | nil => exact ⟨[],rfl,fun r => by simp⟩
  | cons h _ ih =>
    obtain ⟨one,h1,m1⟩ := one_row finds h
    obtain ⟨rest,h2,m2⟩ := ih
    refine ⟨one ++ rest,by rw [Added.all_cons,List.map_append,← h1,← h2],fun r => ?_⟩
    rw [List.mem_append,m1,m2]
    simp

/-- The global symbols of an object that define a name, and how strong they are. -/
def DefinesAs (obj : ObjectFile (σ := σ)) (keys : Keys) (n : List Std.U8) (d : bald_resolve_extract_pipeline.bald_resolve_lazy_table.Definition) : Prop :=
  ∃ (j : Std.Usize) (s : bald_elf_abi.Sym) (m : Slice Std.U8) (h c : Std.U64), first obj ≤ j.val ∧ obj.symbols.val[j.val]? = some s ∧ s.st_shndx.val ≠ 0 ∧
    ObjectFile.sym_name_hashed2_at (σ := σ) obj keys j = ok (m,h,c) ∧ m.val = n ∧ d = strength s

/-- **An object defines a name in the table before the scan exactly if it defines the name and comes before the first member that has it.** `rows` has the entry of the name for each definition that
Bald is to apply, and its strength. The object has no default versions. -/
theorem raises_exact {R : Type} {names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))} {rename : R} {par} {a : Archives} {t : LazyTable} {keys : Keys}
    {num : List Std.U8 → Nat} {obj : ObjectFile (σ := σ)} (known : Object_ keys obj) (unversioned : obj.versioned_globals = false) (finds : Finds a t keys num obj)
    (one : ∀ k l e, a.entry k = some e → a.entry l = some e → k = l) {file : Std.Usize} {seed seed' : Seed} (empty : seed.definitions.val = [])
    (run : bald_resolve_extract_seed_inputs.collect_object_seed (σ := σ) false names par keys file obj t rename false seed = ok seed') :
    ∃ rows : List Row, seed'.definitions.val = rows.map (·.2.2) ∧
      (∀ r ∈ rows, ∃ found, r.1.as_match t = ok found ∧ bald_resolve_extract_seed_inputs.DefinitionSeed.new found r.2.1 = ok r.2.2) ∧
      ∀ {k : Nat} {e : EntryRef} {found m}, a.entry k = some e → e.as_match t = ok found → found.member.index = ok m → ∀ d,
        (∃ r ∈ rows, r.1 = e ∧ r.2.1 = d) ↔ (∃ n, DefinesAs obj keys n d ∧ num n = k) ∧ file.val < m.val := by
  obtain ⟨es,ds,qss,gets,plain,each⟩ := SeedCollect.seeds_exact known run
  obtain ⟨rfl,rfl⟩ := plain unversioned
  obtain ⟨rows,is,mem⟩ := all_rows finds each
  refine ⟨rows,by rw [gets.raises,empty,is]; simp,fun r mr => ?_,fun {k e found m} entry at_ index d => ⟨?_,?_⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,found,_,_,_,_,_,_,h1,_,_,_,h2⟩ := (mem r).mp mr
    exact ⟨found,h1,h2⟩
  · rintro ⟨⟨_,_,d'⟩,mr,rfl,rfl⟩
    obtain ⟨i,_,j,s,n,h,c,found',m',ej,here,defined,read,look,h1,h2,before,h3,_⟩ := (mem _).mp mr
    dsimp only at look h1 h3 at_ entry
    cases ok_inj (at_.symm.trans h1)
    cases ok_inj (index.symm.trans h2)
    exact ⟨⟨_,⟨j,s,n,h,c,by omega,here,defined,read,rfl,h3⟩,one _ _ _ ((finds _ _ _ _ read).2 _ look).symm entry⟩,before⟩
  · rintro ⟨⟨_,⟨j,s,n,h,c,from_,here,defined,read,rfl,rfl⟩,rfl⟩,before⟩
    have lt := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨x,_,j',s',n',h',c',ej,here',read',which⟩ := (both_ways each).1 (j.val - first obj) (List.mem_range.mpr (by omega))
    obtain rfl : j' = j := UScalar.eq_of_val_eq (by omega)
    cases ok_inj (read.symm.trans read')
    have look : t.entry h c n.len = ok (some e) := by
      rcases which with ⟨out,_⟩ | ⟨o,look,_⟩
      · rw [(finds _ _ _ _ read).1 out] at entry; cases entry
      · rw [look,(finds _ _ _ _ read).2 o look,entry]
    obtain ⟨d,new⟩ : ∃ d, bald_resolve_extract_seed_inputs.DefinitionSeed.new found (strength s) = ok d := ⟨_,rfl⟩
    exact ⟨(e,strength s,d),(mem _).mpr ⟨j'.val - first obj,List.mem_range.mpr (by omega),j',s,n,h,c,found,m,by omega,here,defined,read,look,at_,index,before,rfl,new⟩,rfl,rfl⟩

#print axioms notes_exact
#print axioms raises_exact
end SeedNames
