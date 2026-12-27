import IncrementalElfLeadsCalls

/-! File 9 calls f twice. The weak f in file 7 yields to file 4's new
strong definition. Use the same calls for a rewritten caller and for
an untouched caller whose former destination has a forwarding jump. -/
open Aeneas Aeneas.Std Result IncrementalElfNames bald_elf_replace_arch
open IncrementalElfNames.Cases (key weak fresh slot)
open ChangedNames (Full Touched)
namespace IncrementalElfLeads.Cases

def scan : Scan :=
  ⟨[7#u32,9#u32,4#u32],[4#u32,7#u32],slot,fun _ => [fresh,weak],[(key,0#usize)]⟩

def object (edited : Bool) (f : IncrementalElfNames.File) :
    ChangedNames.Input IncrementalElfNames.File Spelling (List Def) where
  «says» n := if f = 9#u32 ∧ n = key then some []
    else (IncrementalElfNames.Cases.input edited f).says n
  «uses» i n := (f,i) = caller ∧ n = key
  own _ _ := False

def cmd : Cmd where
  rule _ t := resolve (rows scan.files t)
  load _ _ := True
  root _ _ _ := True

def image (e : Bool) : Image where
  input := object e
  loaded _ := True
  means n := resolve (rows scan.files fun f => (object e f).says n)
  kept _ := True

private theorem full (e : Bool) : Full cmd (image e) where
  loads _ := Iff.rfl
  binds n := by
    have eq : (image e).said n = fun f => (object e f).says n := by
      funext f; simp [ChangedNames.Link.said,image]
    rw [eq]; rfl
  keeps _ := ⟨fun _ => .root trivial,fun _ => trivial⟩

private theorem checked : CheckedScan scan (image false) (image true) [4#u32] where
  work f moved := by
    by_cases h : f = 4#u32
    · simp [h]
    · exfalso
      rcases moved with diff | diff
      · apply diff; simp [image,object,IncrementalElfNames.Cases.input,h]
      · exact diff Iff.rfl
  scheduled f _ n := by
    by_cases h : n = key
    · exact .inl (by simp [scan,h])
    · exact .inr (by simp [rows,image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said,h])
  inventory n k mem := by
    obtain ⟨rfl,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [scan] using mem)
    have eq : rows scan.files (reuse (image false) (image true) [4#u32] key) = [weak,fresh] := by
      simp [scan,reuse,rows,image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said,weak,fresh]
    rw [eq]
    exact List.Perm.swap _ _ []
  numbered n k _ r mem := by
    rcases (show r = fresh ∨ r = weak by simpa [scan] using mem) with rfl | rfl <;> rfl
  ran n k mem := by
    obtain ⟨_,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [scan] using mem)
    exact accepted.mpr ⟨fresh,rfl,rfl⟩

def patch (rewrite : Bool) : Patch :=
  ⟨fun f => f = 4#u32 ∨ (f = 9#u32 ∧ rewrite), (· = caller), fun _ _ => none⟩

private theorem ref : Refers strings caller text key := by
  refine ⟨rfl,call 1#u64,List.mem_cons_self,_,rfl,?_,?_⟩
  · decide
  · simp [call,strings,caller]

private theorem evidence (b : Bool) : Evidence scan (image false) (image true) [4#u32] cmd
    (patch b) strings (fun _ => text) where
  scan := checked
  rule _ _ := rfl
  prior := full false
  full := full true
  success n := by
    by_cases h : n = key <;> simp [image,scan,object,IncrementalElfNames.Cases.input,h,rows,strong,resolve,weak]
  refs := by
    constructor
    · intro site has n use _
      change site = caller at has
      change _ ∧ n = key at use
      rw [has,use.2]
      exact ref
    · intro site has uses run i n mem _ skip
      change site = caller at has
      subst site
      rw [walk_exact,ok.injEq] at run
      cases run
      have eq : emitted strings caller text =
          [⟨caller,1#usize,key⟩,⟨caller,1#usize,key⟩] := by
        have cast : UScalar.cast .Usize 1#u32 = 1#usize := by scalar_tac
        simp [emitted,text,call,SectionTargets.targets,SectionTargets.Here,SectionTargets.Local,cast,emit,strings,caller]
      rw [eq] at mem
      simp at mem
      simp [scan,mem.2] at skip

private theorem touch : Touched (image false) (image true) key := by
  refine ⟨4#u32,.inl ?_,.inr ?_⟩
  · intro same
    have eq := congrArg (fun i => i.says key) same
    simp [image,object,IncrementalElfNames.Cases.input] at eq
  · simp [image,ChangedNames.Link.said,object,IncrementalElfNames.Cases.input]

def previous : Layout := ⟨fun _ => 8192#u64,[weak],fun _ => none⟩
def current (code : List Std.U8) : Layout :=
  ⟨fun _ => 12288#u64,[fresh],fun pc => if pc = 8192 then some code else none⟩

def output (a b : Data) (code : List Std.U8) : Output :=
  ⟨previous,current code,fun _ => calls a,fun _ => calls b,fun _ => 8192#u64⟩

private theorem oldBody : Body previous weak := by
  constructor <;> simp [previous]

private theorem newBody (code) : Body (current code) fresh := by
  constructor <;> simp [current]

private theorem picked : selected scan (image false) key = some fresh := by
  simp [selected,scan,strong,fresh,weak]

private theorem retarget {base} {f g : Rel → Std.U64} {rs src dst} (run : Batch Applied base f rs src dst)
    (same : ∀ r ∈ rs, g r = f r) : Batch Applied base g rs src dst := by
  induction run with
  | nil => exact .nil
  | cons first apart _ ih =>
    exact .cons (by rw [same _ List.mem_cons_self]; exact first) apart
      (ih fun r mem => same r (List.mem_cons_of_mem _ mem))

private theorem rewritten {b a code} (run : Fixed Applied (calls b) (fun _ => 12288#u64)) :
    Rewritten (output a b code) (patch true) scan (image false) strings (fun _ => text) where
  input site has _ := by
    change site = caller at has
    subst site; exact ⟨rfl,rfl,rfl⟩
  ran site _ _ := by
    obtain ⟨start,run⟩ := run
    refine ⟨start,?_⟩
    have eq : targets scan (image false) (current code) key = 12288#u64 := by
      simp [targets,picked,current]
    have same (x : Std.U64) : (calls b).key (call x) = key := by
      simp [Calls.key,calls,strings,caller,call]
    refine retarget run ?_
    intro rel mem
    change rel ∈ [call 1#u64,call 6#u64] at mem
    change targets scan (image false) (current code) ((calls b).key rel) = 12288#u64
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rw [same,eq]
  installed n r chose := by
    by_cases h : n = key
    · subst n; rw [picked] at chose; cases chose; exact newBody _
    · simp [selected,scan,h,Ne.symm h,image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said,rows,strong] at chose

private theorem kept {a b code} (run : Fixed Applied (calls a) (fun _ => 8192#u64))
    (made : Machine.thunk .X86_64 true 8192#u64 12288#u64 = ok (.Ok code)) :
    Retained (output a b code.val) (patch false) scan (image false) (image true) strings (fun _ => text) where
  ran _ _ _ := run
  input site has _ := by
    change site = caller at has
    subst site; exact ⟨rfl,rfl,rfl⟩
  redirect _ n r _ _ use _ chose := by
    change _ ∧ n = key at use
    rw [use.2,picked] at chose
    cases chose
    exact ⟨newBody _,.moved made rfl⟩
  recorded _ n _ _ use quiet := by
    change _ ∧ n = key at use
    rw [use.2] at quiet
    exact absurd touch quiet

theorem cross_file :
    ∃ o, (before o (patch false)).leads caller key = some weak.place ∧
      (after o (patch true)).leads caller key = some fresh.place ∧
      (after o (patch false)).leads caller key = some fresh.place ∧
      (before o (patch false)).leads caller key ≠ (after o (patch false)).leads caller key ∧
      observe o.previous (o.original caller) key = [some weak.place,some weak.place] ∧
      observe o.current (o.original caller) key = [some fresh.place,some fresh.place] ∧
      observe o.current (o.rewritten caller) key = [some fresh.place,some fresh.place] := by
  obtain ⟨a,left⟩ := written 8192#u64 (.inl rfl)
  obtain ⟨b,right⟩ := written 12288#u64 (.inr rfl)
  obtain ⟨code,made⟩ := installed
  let o := output a b code.val
  have before_ : (before o (patch false)).leads caller key = some weak.place :=
    read_back exact_fixup left ref oldBody (.direct rfl)
  have wrote_ : (after o (patch true)).leads caller key = some fresh.place :=
    wrote (evidence true) (rewritten right) caller key rfl (.inr ⟨rfl,rfl⟩) ⟨rfl,rfl⟩
  have kept_ : (after o (patch false)).leads caller key = some fresh.place :=
    reaches (evidence false) (kept left made) caller key rfl
      (by change ¬(patch false).repaired caller.1; simp [patch,caller]) ⟨rfl,rfl⟩ touch
  have twice (buf : Data) : ((calls buf).named key).length = 2 := by
    simp [Calls.named,Calls.key,calls,strings,caller,text,call]
  have moved : Entry (current code.val) 8192#u64 fresh := .moved made rfl
  refine ⟨o,before_,wrote_,kept_,?_,?_,?_,?_⟩
  · rw [before_,kept_]; simp [weak,fresh,Row.place]
  · exact (agreement (n := key) exact_fixup left oldBody (.direct rfl)).trans (by rw [twice]; rfl)
  · exact (agreement (n := key) exact_fixup left (newBody _) moved).trans (by rw [twice]; rfl)
  · exact (agreement (n := key) exact_fixup right (newBody code.val) (.direct rfl)).trans (by rw [twice]; rfl)

/-- Moving the same body behind a jump leaves an untouched name's
meaning unchanged despite a change of physical address. -/
theorem same_symbol :
    ∃ o, o.previous.address weak ≠ o.current.address weak ∧
      (before o (patch false)).leads caller key = some weak.place ∧
      (after o (patch false)).leads caller key = (before o (patch false)).leads caller key := by
  obtain ⟨a,left⟩ := written 8192#u64 (.inl rfl)
  obtain ⟨code,made⟩ := installed
  let next : Layout := { current code.val with bodies := [weak] }
  let o : Output := { output a a code.val with current := next }
  have quiet (n : Spelling) : ¬Touched (image false) (image false) n := by
    rintro ⟨_,m,_⟩
    simp [ChangedNames.Moved] at m
  have body : Body next weak := by constructor <;> simp [next,current]
  have keep : Retained o (patch false) scan (image false) (image false) strings (fun _ => text) := by
    constructor
    · exact fun _ _ _ => left
    · intro site has _
      change site = caller at has
      subst site; exact ⟨rfl,rfl,rfl⟩
    · exact fun _ n _ _ _ _ t => absurd t (quiet n)
    · intro site n has _ use _
      change site = caller at has
      change _ ∧ n = key at use
      rw [has,use.2]
      exact ⟨ref,weak,oldBody,.direct rfl,body,.moved made rfl⟩
  exact ⟨o,by change 8192#u64 ≠ 12288#u64; decide,
    read_back exact_fixup left ref oldBody (.direct rfl),
    stays (patch false) keep caller key rfl
      (by change ¬(patch false).repaired caller.1; simp [patch,caller]) ⟨rfl,rfl⟩ (quiet key)⟩

#print axioms cross_file
#print axioms same_symbol
end IncrementalElfLeads.Cases
