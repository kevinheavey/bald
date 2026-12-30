import SeedCollect
import ServeStep

/-! The names that an object notes in the table of names behind archives: those that it defines and whose first archive member comes before it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_resolve_lazy_table (LazyTable EntryRef)
open LinkResolve (Object Provides)
namespace SeedNames
open SeedRows (Seed Keys Global Object_ Added Marks first)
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
  obtain ⟨es,qss,gets,plain,each⟩ := SeedCollect.seeds_exact known run
  obtain rfl := plain unversioned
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
      · rw [marks] at mf; cases mf
      · rename_i defined
        obtain ⟨found',m',h1,h2,h3⟩ := marks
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
    obtain ⟨found',m',h1,h2,h3⟩ := marks
    cases ok_inj (at_.symm.trans h1)
    cases ok_inj (index.symm.trans h2)
    rw [h3,ite_eq_right behind]
    exact List.mem_singleton.mpr rfl

#print axioms notes_exact
end SeedNames
