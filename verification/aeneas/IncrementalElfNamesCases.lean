import IncrementalElfNamesFound

/-! Promote f in file 4 over the weak definition in file 7. Discovery
visits 4 first, while the full link reads 7 first. Both symbols have
absolute index 1. The retained caller refers to f twice. -/
open Aeneas Aeneas.Std Result
open ChangedNames (Full Touched)
namespace IncrementalElfNames.Cases

def key : Spelling := [102#u8]
def weak : Row := ⟨7#u32,⟨1#u32,1#u32,0#u64,true⟩⟩
def fresh : Row := ⟨4#u32,⟨1#u32,3#u32,8#u64,false⟩⟩
def slot (f : File) : Std.Usize := if f = 4#u32 then 0#usize else 1#usize

def answer (rs : List Row) : Option (Option Nat) :=
  match (promote slot rs).match with
  | .ok k => some (k.map (·.val))
  | _ => none

#guard answer [fresh,weak] == some (some 0)
#guard answer [weak,fresh] == some (some 0)
#guard answer [weak] == some none
#guard answer [fresh,weak,fresh] == some none

def scan : Scan :=
  ⟨[7#u32,4#u32],[4#u32,7#u32],slot,fun _ => [fresh,weak],[(key,0#usize)]⟩

def caller : Site := (7#u32,1)

def input (edited : Bool) (f : File) : ChangedNames.Input File Spelling (List Def) where
  «says» n := if n = key then
    if f = 7#u32 then some [weak.symbol]
    else if f = 4#u32 ∧ edited then some [fresh.symbol] else none
    else none
  «uses» i n := (f,i) = caller ∧ n = key
  own _ _ := False

def cmd : Cmd where
  rule _ := fun t => resolve (rows scan.files t)
  load _ _ := True
  root _ _ _ := True

def image (edited : Bool) : Image where
  input := input edited
  loaded _ := True
  means n := resolve (rows scan.files fun f => (input edited f).says n)
  kept _ := True

private theorem full (e : Bool) : Full cmd (image e) where
  loads _ := Iff.rfl
  binds n := by
    have eq : (image e).said n = fun f => (input e f).says n := by
      funext f; simp [ChangedNames.Link.said,image]
    rw [eq]; rfl
  keeps _ := ⟨fun _ => .root trivial,fun _ => trivial⟩

private theorem success (n : Spelling) : (image false).means n ≠ none := by
  by_cases h : n = key <;> simp [image,scan,input,h,rows,strong,resolve,weak]

private theorem checked : CheckedScan scan (image false) (image true) [4#u32] where
  work f moved := by
    by_cases h : f = 4#u32
    · simp [h]
    · exfalso
      rcases moved with diff | diff
      · apply diff; simp [image,input,h]
      · exact diff Iff.rfl
  scheduled f _ n := by
    by_cases h : n = key
    · exact .inl (by simp [scan,h])
    · exact .inr (by simp [rows,image,input,ChangedNames.Link.said,h])
  inventory n k mem := by
    obtain ⟨rfl,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [scan] using mem)
    have eq : rows scan.files (reuse (image false) (image true) [4#u32] key) = [weak,fresh] := by
      simp [scan,reuse,rows,image,input,ChangedNames.Link.said,weak,fresh]
    rw [eq]
    exact List.Perm.swap _ _ []
  numbered n k _ r mem := by
    rcases (show r = fresh ∨ r = weak by simpa [scan] using mem) with rfl | rfl <;> rfl
  ran n k mem := by
    obtain ⟨_,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [scan] using mem)
    exact accepted.mpr ⟨fresh,rfl,rfl⟩

def sectionAt (_ : Site) : Section where
  index := 1#usize
  relas := .from [⟨0#u64,1#u32,2#u32,0#i64⟩,⟨4#u64,1#u32,2#u32,0#i64⟩] (by simp; scalar_tac)
  symbols := .from [⟨0#u32,0#u8,0#u8,0#u32,0#u64,0#u64⟩,
    ⟨1#u32,34#u8,0#u8,1#u32,0#u64,8#u64⟩] (by simp; scalar_tac)

def strings : Strings := fun f i => if f = 7#u32 ∧ i.val = 1 then key else []

def patch : Patch := ⟨(· = 4#u32),(· = caller),fun _ _ => some fresh.place⟩

#guard (emitted strings caller (sectionAt caller)).map (fun u => (u.site,u.sym.val,u.key)) ==
  [(caller,1,key),(caller,1,key)]

private theorem heard {uses i n} (run : walk strings caller (sectionAt caller) = ok (some (),uses))
    (mem : (⟨caller,i,n⟩ : Use) ∈ uses) : n = key := by
    rw [walk_exact,ok.injEq] at run
    cases run
    have eq : emitted strings caller (sectionAt caller) =
        [⟨caller,1#usize,key⟩,⟨caller,1#usize,key⟩] := by
      have cast : UScalar.cast .Usize 1#u32 = 1#usize := by scalar_tac
      simp [emitted,sectionAt,SectionTargets.targets,SectionTargets.Local,cast,emit,strings,caller]
    rw [eq] at mem
    simp at mem
    exact mem.2

private theorem refs : References scan (image false) (image true) patch strings sectionAt where
  relocation site has n use _ := by
    change site = caller at has
    change _ ∧ n = key at use
    subst site
    rw [use.2]
    refine ⟨rfl,⟨0#u64,1#u32,2#u32,0#i64⟩,List.mem_cons_self,_,rfl,?_,?_⟩
    decide
    simp [strings,caller]
  previous site has uses run i n mem _ skip := by
    change site = caller at has
    subst site
    simp [scan,heard run mem] at skip

theorem exchange :
    Touched (image false) (image true) key ∧
    (image false).means key = some weak.place ∧ (image true).means key = some fresh.place ∧
    (image true).means key ≠ none ∧ (image true).means key ≠ some .missing := by
  have touch : Touched (image false) (image true) key := by
    refine ⟨4#u32,.inl ?_,.inr ?_⟩
    · intro same
      have eq := congrArg (fun i => i.says key) same
      simp [image,input] at eq
    · simp [image,ChangedNames.Link.said,input]
  have rule : Ordinary cmd scan.files := fun _ _ => rfl
  exact ⟨touch,rfl,rfl,clear checked rule (full false) (full true) success key touch,
    found checked rule (full false) (full true) success refs caller key rfl ⟨rfl,rfl⟩ (.inr touch)⟩

/-- Repair just the caller after the promotion. Neither reference needs
another election. Both are backed by the old strong row in file 4. -/
theorem again : (image true).means key ≠ some .missing := by
  let same := { scan with answers := [] }
  let repair := { patch with repaired := (· = 7#u32) }
  have check : CheckedScan same (image true) (image true) [7#u32] := by
    constructor
    · intro f diff
      simp [ChangedNames.Moved] at diff
    · exact fun _ _ _ => .inr rfl
    all_goals simp [same]
  have reads : References same (image true) (image true) repair strings sectionAt := by
    constructor
    · intro site has n use _
      have touch : Touched (image false) (image true) n := by
        change _ ∧ n = key at use
        rw [use.2]; exact exchange.1
      exact refs.relocation site has n use (.inr touch)
    · intro site has uses run i n mem _ _
      change site = caller at has
      subst site
      rw [heard run mem]
      exact ⟨fresh,by simp [rows,same,scan,image,input,ChangedNames.Link.said,fresh],rfl⟩
  have okNow (n : Spelling) : (image true).means n ≠ none := by
    by_cases h : n = key
    · subst n; exact exchange.2.2.2.1
    · simp [image,scan,input,h,rows,strong,resolve]
  exact found check (c := cmd) (fun _ _ => rfl) (full true) (full true) okNow reads
    caller key rfl ⟨rfl,rfl⟩ (.inl rfl)

#print axioms exchange
#print axioms again
end IncrementalElfNames.Cases
