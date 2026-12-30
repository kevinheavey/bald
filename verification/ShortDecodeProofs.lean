import ShortSelectProofs
import CoreLinkLoop

/-! An object that the Lean linker has decoded is the one that the short description reads. -/
namespace Short
open SystemLink (ObjectFile InputSymbol Location)
open CoreLink (letters ofLetters bind_ok)
open Relr.Elf (Format)
open Relr.Elf.Objects (FileInfo)

attribute [local irreducible] num byte text signed

/-- The place of a symbol by the number that `Relr.Elf` gives it. -/
def placed (n : Nat) : Location :=
  if n == 0 then .undefined else if n == 0x10000fff1 then .absolute
  else if n == 0x10000fff2 || n == 0x10000ff02 then .common else .inside n

/-- The name of a group, from its symbol. -/
def signature (sections : Array SystemLink.Contribution) (y : InputSymbol) : String :=
  match y.location with
  | .inside k => if y.name.isEmpty && y.kind == 3 then sections[k]!.name else y.name
  | _ => y.name

/-- What decoding establishes, in terms of the tables. -/
structure Decoded (b : ByteArray) (f : ObjectFile) (i : FileInfo) : Prop where
  tables : Tables b i
  info : Format.readInfo {} 1 62 b = .ok i
  sections : f.sections.size = i.sections.size ∧ ∀ (n : Nat), n < i.sections.size → ∃ s, (readSections b)[n]? = some s ∧ SameSection b n s f.sections[n]!
  count : f.symbols.size = i.symbols.size
  symbols : ∀ (n : Nat) z, i.symbols[n]? = some z → n ≠ 0 → let y := f.symbols[n]!
    y.name = ofLetters z.name ∧ y.binding = z.binding ∧ y.kind = z.kind ∧ y.location = placed z.sect ∧ y.value = z.value ∧ y.size = z.size
  /-- The first symbol has no place, whatever its row says. -/
  empty : ∀ z, i.symbols[0]? = some z → f.symbols[0]!.name = ofLetters z.name ∧ f.symbols[0]!.location = .undefined
  comdats : f.comdats = (i.sections.toList.filter fun s => s.kind == 17 && num b s.start 4 == 1).map fun s =>
    ⟨signature f.sections f.symbols[s.info]!,
      SystemLink.follow (SystemLink.linkedSections i.sections.toList) ((List.range (s.size/4-1)).map fun j => num b (s.start+4+4*j) 4)⟩
  groups : ∀ s ∈ i.sections, s.kind = 17 → s.info < f.symbols.size ∧ num b s.start 4 ≤ 1 ∧ (signature f.sections f.symbols[s.info]!).isEmpty = false ∧ 4 ≤ s.size

/-- What the loop over the groups has made of the first sections. -/
def Grouped (b : ByteArray) (sections : Array SystemLink.Contribution) (symbols : Array InputSymbol) (before : List Relr.Elf.Objects.Section)
    (st : List SystemLink.Comdat × List (List Nat)) : Prop :=
  st.1.reverse = (before.filter fun s => s.kind == 17 && num b s.start 4 == 1).map (fun s =>
    (⟨signature sections symbols[s.info]!,(List.range (s.size/4-1)).map fun j => num b (s.start+4+4*j) 4⟩ : SystemLink.Comdat)) ∧
  ∀ s ∈ before, s.kind = 17 → s.info < symbols.size ∧ num b s.start 4 ≤ 1 ∧ (signature sections symbols[s.info]!).isEmpty = false ∧ 4 ≤ s.size

/-- One turn of the Lean linker's loop over the groups, as it is written there. -/
theorem group_step {b : ByteArray} {i : FileInfo} {sections : Array SystemLink.Contribution} {symbols : Array InputSymbol} {before : List Relr.Elf.Objects.Section}
    {a : Relr.Elf.Objects.Section} {st : List SystemLink.Comdat × List (List Nat)} {r : ForInStep (List SystemLink.Comdat × List (List Nat))}
    (h : Grouped b sections symbols before st)
    (step : (if (a.kind != 17) = true then pure (ForInStep.yield (st.fst,st.snd)) else do
      CoreLink.require (decide (a.size ≥ 4) && a.size % 4 == 0 && a.link == i.table) "invalid section group"
      CoreLink.require (decide (SystemLink.Machine.x86.read b a.start 4 ≤ 1)) "unsupported section group flags"
      let members := (List.range (a.size/4-1)).map fun j => SystemLink.Machine.x86.read b (a.start+4+4*j) 4
      CoreLink.require (members.all fun x => decide (x < sections.size)) "invalid section group member"
      match symbols[a.info]? with
      | some sym => do
        CoreLink.require (!(signature sections sym).isEmpty) "unnamed section group"
        if (SystemLink.Machine.x86.read b a.start 4 == 1) = true then pure (ForInStep.yield (⟨signature sections sym,members⟩ :: st.fst,members :: st.snd))
        else pure (ForInStep.yield (st.fst,members :: st.snd))
      | _ => do
        let _ ← (throw "invalid section group signature" : CoreLink.Result PUnit)
        pure (ForInStep.yield (st.fst,members :: st.snd)) : CoreLink.Result _) = .ok r) :
    ∃ c, r = .yield c ∧ Grouped b sections symbols (before++[a]) c := by
  obtain ⟨same,small⟩ := h
  by_cases other : a.kind = 17
  · rw [ite_eq_right (by simp [other])] at step
    obtain ⟨_,shape,step⟩ := bind_ok.mp step
    have long : 4 ≤ a.size := by
      have := CoreLink.require_ok.mp shape
      simp only [Bool.and_eq_true,decide_eq_true_eq] at this
      exact this.1.1
    obtain ⟨_,flags,step⟩ := bind_ok.mp step
    have flags := CoreLink.require_ok.mp flags
    rw [machine_read,decide_eq_true_eq] at flags
    obtain ⟨_,_,step⟩ := bind_ok.mp step
    split at step
    · rename_i sym at_
      obtain ⟨_,named,step⟩ := bind_ok.mp step
      have named := CoreLink.require_ok.mp named
      have lt := (Array.getElem?_eq_some_iff.mp at_).1
      have sym_ : symbols[a.info]! = sym := by rw [getElem!_def,at_]
      have small' : ∀ s ∈ before++[a], s.kind = 17 → s.info < symbols.size ∧ num b s.start 4 ≤ 1 ∧
          (signature sections symbols[s.info]!).isEmpty = false ∧ 4 ≤ s.size := fun s hs k => by
        rcases List.mem_append.mp hs with hs | hs
        · exact small s hs k
        · cases List.mem_singleton.mp hs; exact ⟨lt,flags,by rw [sym_]; simpa using named,long⟩
      simp only [machine_read] at step
      split at step
      · rename_i one
        cases step
        refine ⟨_,rfl,?_,small'⟩
        rw [List.reverse_cons,same,List.filter_append,List.map_append]
        simp [other,eq_of_beq one,sym_]
      · rename_i zero
        cases step
        refine ⟨_,rfl,?_,small'⟩
        rw [same,List.filter_append,List.map_append]
        simp [other,show ¬num b a.start 4 = 1 from fun e => zero (beq_iff_eq.mpr e)]
    · obtain ⟨_,no,_⟩ := bind_ok.mp step
      cases no
  · rw [ite_eq_left (by simpa using other)] at step
    cases step
    refine ⟨_,rfl,?_,fun s hs k => ?_⟩
    · rw [same,List.filter_append,List.map_append]
      simp [other]
    · rcases List.mem_append.mp hs with hs | hs
      · exact small s hs k
      · cases List.mem_singleton.mp hs; exact absurd k other

theorem decoded {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.decode b = .ok f) (x86 : f.machine = .x86) : ∃ i, Decoded b f i := by
  unfold ObjectFile.decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m machine
  obtain ⟨i,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i names named
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨sections,ss,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := bind_ok.mp ok
  have mx : m = .x86 := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact x86
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact x86
  subst mx
  have t := readInfo_tables info
  obtain ⟨size,each⟩ := array_mapM_ok ss
  obtain ⟨count,rows⟩ := array_mapM_ok ys
  simp only [Array.size_range] at count
  have row_at : ∀ (n : Nat) z, i.symbols[n]? = some z → ∃ y, symbols[n]! = y ∧ y.name = ofLetters z.name ∧ y.binding = z.binding ∧ y.kind = z.kind ∧
      (y.location = if n = 0 then .undefined else placed z.sect) ∧ y.value = z.value ∧ y.size = z.size := fun n z hz => by
    have lt := (Array.getElem?_eq_some_iff.mp hz).1
    obtain ⟨y,hy,read⟩ := rows n n (by simp [lt])
    rw [show i.symbols[n]! = z by rw [getElem!_def,hz]] at read
    refine ⟨y,by rw [getElem!_def,hy],?_⟩
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    have final : ∀ {place : Location} {other low : Nat}, (pure (⟨ofLetters z.name,z.binding,z.kind,other,place,z.value,z.size,low⟩ : InputSymbol) : CoreLink.Result InputSymbol) = .ok y →
        y.name = ofLetters z.name ∧ y.binding = z.binding ∧ y.kind = z.kind ∧ y.location = place ∧ y.value = z.value ∧ y.size = z.size := fun h => by cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    have ends : y.name = ofLetters z.name ∧ y.binding = z.binding ∧ y.kind = z.kind ∧ y.location = (if (n == 0) = true then .undefined else placed z.sect) ∧
        y.value = z.value ∧ y.size = z.size := by
      dsimp only at read
      by_cases zero : (n == 0) = true
      all_goals
        simp only [zero,ite_true,ite_false,Bool.false_eq_true] at read ⊢
        repeat' split at read
        all_goals first
          | exact final read
          | (obtain ⟨_,_,read⟩ := bind_ok.mp read
             first
               | exact final read
               | (obtain ⟨_,_,read⟩ := bind_ok.mp read
                  exact final read))
    simpa using ends
  have parts : ∀ (n : Nat), n < i.sections.size → ∃ s, (readSections b)[n]? = some s ∧ SameSection b n s sections[n]! := fun n lt => by
    have lt' : n < (readSections b).size := by rw [t.sections] at lt; simpa using lt
    obtain ⟨c,hc,read⟩ := each n (row b n) (by rw [t.sections,Array.getElem?_map,Array.getElem?_range,ite_eq_left lt']; rfl)
    rw [show sections[n]! = c by rw [getElem!_def,hc]]
    exact section_same t named lt' read
  have closed : ∀ {s : List SystemLink.Comdat × List (List Nat)} {g : ObjectFile}, g.sections = sections → g.symbols = symbols → g.comdats = s.1.reverse.map (fun c => {c with members := SystemLink.follow (SystemLink.linkedSections i.sections.toList) c.members}) →
      Grouped b sections symbols i.sections.toList s → ∃ i, Decoded b g i :=
    fun {s g} hs hy hc h => ⟨i,t,info,by rw [hs]; exact ⟨size,parts⟩,by rw [hy]; exact count,
      fun n z hz ne => by
        obtain ⟨y,eq,a,b,c,d⟩ := row_at n z hz
        rw [hy,eq]; exact ⟨a,b,c,by rw [d.1,ite_eq_right ne],d.2⟩,
      fun z hz => by
        obtain ⟨y,eq,a,_,_,d⟩ := row_at 0 z hz
        rw [hy,eq]; exact ⟨a,by rw [d.1,ite_eq_left rfl]⟩,
      by rw [hc,hs,hy,h.1,List.map_map]; rfl,by rw [hy,hs]; exact fun s m => h.2 s (Array.mem_toList_iff.mpr m)⟩
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨s,ran,ok⟩ := bind_ok.mp ok
    cases ok
    rw [← Array.forIn_toList] at ran
    refine closed (s := s) rfl rfl rfl (CoreLink.loop_ok (P := Grouped b sections symbols) ran ⟨by simp,by simp⟩ fun before a after st r _ h step => ?_)
    exact group_step h step
  · obtain ⟨s,ran,ok⟩ := bind_ok.mp ok
    cases ok
    rw [← Array.forIn_toList] at ran
    refine closed (s := s) rfl rfl rfl (CoreLink.loop_ok (P := Grouped b sections symbols) ran ⟨by simp,by simp⟩ fun before a after st r _ h step => ?_)
    exact group_step h step

/-! ## The object of the short description -/

theorem name_small {b : ByteArray} {sections : Array Section} {s : Symbol} (h : s ∈ readSymbols b sections) : ∀ c ∈ s.name, c < 256 := by
  unfold readSymbols at h
  split at h
  · simp at h
  · obtain ⟨j,_,rfl⟩ := Array.mem_map.mp h
    dsimp only
    with_unfolding_all exact text_small _ _

/-- The sections of both, side by side. -/
theorem paired {b : ByteArray} {i : FileInfo} (t : Tables b i) : (readSections b).toList.map (fun s => (s.kind,s.offset,s.size,s.info)) =
    i.sections.toList.map fun s => (s.kind,s.start,s.size,s.info) := by
  apply List.ext_getElem?
  intro n
  rw [t.sections]
  simp only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_map]
  by_cases lt : n < (readSections b).size
  · rw [ours_section lt,Array.getElem?_range,ite_eq_left lt]
    rfl
  · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp; omega)]
    rfl

/-- Both add the same sections to a group. -/
theorem with_those (links : List (Nat × Nat)) (members : List Nat) : withThose links members = SystemLink.follow links members := by
  have go : ∀ fuel ms, widen links fuel ms = SystemLink.spread links fuel ms := by
    intro fuel
    induction fuel with
    | zero => intro ms; rfl
    | succ n ih => intro ms; simp only [widen,SystemLink.spread,ih]
  exact go _ _

/-- Both find the same sections that describe others. -/
theorem describing_same {b : ByteArray} {i : FileInfo} (t : Tables b i) :
    describing (readSections b) = SystemLink.linkedSections i.sections.toList := by
  have zipped : (readSections b).toList.zipIdx.map (fun (s,n) => (s.flags,s.link,n)) =
      i.sections.toList.zipIdx.map fun (s,n) => (s.flags,s.link,n) := by
    apply List.ext_getElem?
    intro n
    rw [t.sections]
    simp only [List.getElem?_map,List.getElem?_zipIdx,Array.getElem?_toList,Array.getElem?_map]
    by_cases lt : n < (readSections b).size
    · rw [ours_section lt,Array.getElem?_range,ite_eq_left lt]
      rfl
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp; omega)]
      rfl
  have both : ∀ {α : Type} (xs : List (α × Nat)) (flags link : α → Nat),
      (xs.filterMap fun (s,n) => if flags s &&& 0x80 != 0 then some (n,link s) else none) =
        (xs.map fun (s,n) => (flags s,link s,n)).filterMap fun (f,l,n) => if f &&& 0x80 != 0 then some (n,l) else none :=
    fun xs flags link => by rw [List.filterMap_map]; rfl
  exact (both _ Section.flags Section.link).trans
    ((congrArg _ zipped).trans (both _ Relr.Elf.Objects.Section.flags Relr.Elf.Objects.Section.link).symm)

/-- A symbol names a section of the file, unless its number has another meaning. -/
theorem sect_inside {b : ByteArray} {i : FileInfo} (t : Tables b i) {n : Nat} {z : Relr.Elf.Objects.Symbol} (at_ : i.symbols[n]? = some z)
    (small : z.sect < 0x100000000) : z.sect < (readSections b).size := by
  rcases t.symbols with ⟨none_,_⟩ | ⟨st,strings,_,_,_,_,_,rows⟩
  · rw [none_] at at_; simp at at_
  · rcases (rows n z at_).sect with ⟨_,_,_,lt⟩ | ⟨_,_,lt⟩ | ⟨_,eq⟩
    · exact lt
    · exact lt
    · omega

/-- An object that the Lean linker accepts is the one that the short description reads from the same bytes. The conditions leave out
damaged tables, symbol versions, and definitions in sections that no linker puts in its output. -/
theorem decoded_same {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.decode b = .ok f) (x86 : f.machine = .x86) (member : Bool)
    (first : ∀ s, (readObject b member).symbols[0]? = some s → s.bind = 0 ∧ s.place = 0)
    (plain : ∀ (n : Nat), n < f.symbols.size → f.symbols[n]!.name.splitOn "@" = [f.symbols[n]!.name])
    (stays : ∀ (n : Nat), n < f.symbols.size → f.symbols[n]!.binding ≠ 0 → ∀ k, f.symbols[n]!.location = .inside k → f.sections[k]!.flags &&& 0x80000000 = 0)
    (relocs : ∀ (n : Nat) (s : Section), (readSections b)[n]? = some s → s.loaded = true →
      (readObject b member).relocs[n]! = f.sections[n]!.relocs.toList.map fun r => ⟨s.source r.offset,r.code,r.symbol,r.addend⟩) :
    SameObject (readObject b member) f := by
  obtain ⟨i,d⟩ := decoded ok x86
  obtain ⟨size,each⟩ := ours_symbols d.tables
  have both : ∀ (n : Nat) s, (readSymbols b (readSections b))[n]? = some s → ∃ z, i.symbols[n]? = some z ∧ SameRow s z := fun n s hs => by
    have lt := (Array.getElem?_eq_some_iff.mp hs).1
    have hz : i.symbols[n]? = some (i.symbols[n]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    obtain ⟨s',hs',row⟩ := each n _ hz
    cases hs.symm.trans hs'
    exact ⟨_,hz,row⟩
  have spelt : ∀ {n : Nat} {s : Symbol} {z}, (readSymbols b (readSections b))[n]? = some s → SameRow s z → letters (ofLetters z.name) = s.name := fun hs row => by
    rw [← row.name]
    exact CoreLink.letters_exact (name_small (Array.mem_of_getElem? hs))
  refine ⟨by rw [d.count]; exact size.symm,fun s hs => ?_,x86,fun n s hs ne => ?_,?_,plain,stays,fun n s hs ne => ?_,?_,relocs⟩
  · obtain ⟨z,_,row⟩ := both 0 s hs
    exact ⟨(first s hs).1,row.same,(first s hs).2⟩
  · obtain ⟨z,hz,row⟩ := both n s hs
    obtain ⟨name,bind,kind,place,_⟩ := d.symbols n z hz ne
    refine ⟨by rw [name]; exact spelt hs row,by rw [bind]; exact row.bind.symm,by rw [kind]; exact row.kind.symm,row.same,?_⟩
    rw [place]
    rcases row.place with ⟨c,a,p,small⟩ | ⟨a,sect⟩ | ⟨c,a,sect⟩
    · by_cases zero : z.sect = 0
      · exact .inl ⟨by simp [placed,zero],row.solid.mpr zero,c,a⟩
      · refine .inr (.inr (.inr ⟨?_,by rw [p]; exact zero,c,a⟩))
        have x : z.sect ≠ 0x10000fff1 ∧ z.sect ≠ 0x10000fff2 ∧ z.sect ≠ 0x10000ff02 := by omega
        simp [placed,zero,x,p]
    · refine .inr (.inr (.inl ⟨by simp [placed,sect],fun e => ?_,?_,a⟩))
      · have := row.solid.mp e; omega
      · simp only [Symbol.absolute,Bool.and_eq_true,beq_iff_eq] at a
        simp [Symbol.common,a.2]
    · refine .inr (.inl ⟨by rcases sect with e | e <;> simp [placed,e],fun e => ?_,c,a⟩)
      have := row.solid.mp e; omega
  · -- Both lists come from the same rows.
    let ours := fun (r : Nat × Nat × Nat × Nat) => (let s := (readSymbols b (readSections b))[r.2.2.2]!
      (if s.name = [] then (readSections b)[s.place]!.name else s.name,withThose (describing (readSections b)) ((List.range (r.2.2.1/4-1)).map fun j => num b (r.2.1+4+4*j) 4)))
    have left : (readObject b member).groups = (((readSections b).toList.map fun s => (s.kind,s.offset,s.size,s.info)).filter
        fun r => r.1 == 17 && num b r.2.1 4 % 2 == 1).map ours := by
      rw [List.filter_map,List.map_map]
      rfl
    rw [left,paired d.tables,List.filter_map,List.map_map,d.comdats,List.map_map]
    have same : i.sections.toList.filter ((fun r : Nat × Nat × Nat × Nat => r.1 == 17 && num b r.2.1 4 % 2 == 1) ∘ fun s => (s.kind,s.start,s.size,s.info)) =
        i.sections.toList.filter fun s => s.kind == 17 && num b s.start 4 == 1 := by
      apply List.filter_congr
      intro s hs
      by_cases k : s.kind = 17
      · have := (d.groups s (Array.mem_toList_iff.mp hs) k).2.1
        have : num b s.start 4 = 0 ∨ num b s.start 4 = 1 := by omega
        rcases this with e | e <;> simp [k,e]
      · have : (s.kind == 17) = false := beq_eq_false_iff_ne.mpr k
        simp only [Function.comp_apply,this,Bool.false_and]
    rw [same]
    apply List.map_congr_left
    intro s hs
    obtain ⟨mem,k⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    obtain ⟨lt,_,named,_⟩ := d.groups s (Array.mem_toList_iff.mp mem) k.1
    have lt' : s.info < (readSymbols b (readSections b)).size := by rw [size,← d.count]; exact lt
    obtain ⟨u,hs'⟩ : ∃ u, (readSymbols b (readSections b))[s.info]? = some u := ⟨_,Array.getElem?_eq_getElem lt'⟩
    obtain ⟨z,hz,row⟩ := both _ _ hs'
    have empty : ∀ t : String, t.isEmpty = true ↔ letters t = [] := fun t => by
      rw [String.isEmpty_iff]
      constructor
      · rintro rfl; rfl
      · intro h; exact SystemLink.letters_injective (h.trans rfl)
    have name : letters f.symbols[s.info]!.name = u.name := by
      by_cases zero : s.info = 0
      · rw [zero] at hz
        have := (d.empty z hz).1
        rw [zero] at hs'
        have e := spelt hs' row
        simp only [zero]
        rw [this]; exact e
      · rw [(d.symbols _ z hz zero).1]; exact spelt hs' row
    simp only [Function.comp_apply,ours]
    rw [show (readSymbols b (readSections b))[s.info]! = u by rw [getElem!_def,hs']]
    refine Prod.ext ?_ (by rw [describing_same d.tables]; exact with_those _ _)
    dsimp only
    by_cases bare : u.name = []
    · rw [ite_eq_left bare]
      have none_ : f.symbols[s.info]!.name.isEmpty = true := (empty _).mpr (name.trans bare)
      have ne : s.info ≠ 0 := fun e => by
        rw [e] at hz named none_
        rw [signature,(d.empty z hz).2] at named
        simp only [none_] at named
        cases named
      have loc := (d.symbols _ z hz ne).2.2.2.1
      unfold signature at named ⊢
      rcases row.place with ⟨c,a,p,small⟩ | ⟨a,sect⟩ | ⟨c,a,sect⟩
      · by_cases zero : z.sect = 0
        · rw [loc] at named; simp [placed,zero,none_] at named
        · have x : z.sect ≠ 0x10000fff1 ∧ z.sect ≠ 0x10000fff2 ∧ z.sect ≠ 0x10000ff02 := by omega
          have inside : f.symbols[s.info]!.location = .inside z.sect := by rw [loc]; simp [placed,zero,x]
          have section_ : f.symbols[s.info]!.kind = 3 := Classical.byContradiction fun other => by
            rw [inside] at named
            simp [other,String.isEmpty_iff.mp none_] at named
          rw [inside]
          simp only [none_,section_,beq_self_eq_true,Bool.and_self,ite_true]
          rw [p]
          have lt := sect_inside d.tables hz small
          obtain ⟨v,hv,match_⟩ := d.sections.2 z.sect (by rw [d.tables.sections]; simpa using lt)
          rw [match_.name,getElem!_def,hv]
      · rw [loc] at named; simp [placed,sect,none_] at named
      · rw [loc] at named; rcases sect with e | e <;> simp [placed,e,none_] at named
    · rw [ite_eq_right bare,← name]
      have some_ : f.symbols[s.info]!.name.isEmpty = false := by
        rw [Bool.eq_false_iff]; exact fun e => bare (name.symm.trans ((empty _).mp e))
      unfold signature
      split
      · rw [some_]; rfl
      · rfl
  · obtain ⟨z,hz,row⟩ := both n s hs
    obtain ⟨_,_,_,_,value,size⟩ := d.symbols n z hz ne
    exact ⟨value.trans row.value.symm,size.trans row.size.symm⟩
  · have many : i.sections.size = (readSections b).size := by rw [d.tables.sections]; simp
    refine ⟨d.sections.1.trans many,fun n s hs => ?_⟩
    have lt : n < (readSections b).size := (Array.getElem?_eq_some_iff.mp hs).1
    obtain ⟨s',hs',same⟩ := d.sections.2 n (by omega)
    cases hs.symm.trans hs'
    exact same

end Short
