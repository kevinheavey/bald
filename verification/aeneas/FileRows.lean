import Batteries.Tactic.OpenPrivate
import PltWritten

/-! Which relocations the claim about whole links finds in a file (`File.open`): the packed ones, then those of the main table, then those of the PLT. A row of the
PLT's table is what the loader does with its word. -/
namespace FileRows
open Std Relr SystemLink SystemLink.Meaning
open private parse rela from SystemLinkAudit

/-- The relocation in the 24 bytes at a place of the file. Without a kind, there is none. -/
def row (b : ByteArray) (p : Nat) : Option Entry :=
  let info := Elf.number b (p+8) 8
  if info%2^32 == 0 then none else some ⟨Elf.number b p 8,info%2^32,info/2^32,Elf.number b (p+16) 8⟩

/-- All relocations of a table of `n` bytes. -/
def rows (b : ByteArray) (p n : Nat) : List Entry := (List.range (n/24)).filterMap fun i => row b (p+24*i)

theorem rela_rows (b : ByteArray) (ss : List Mapping.Segment) (t : Elf.Table) : rela .x86 b ss (some t) = rows b t.offset t.size := by
  unfold rela rows
  simp [row,Machine.format,Machine.word,Machine.relocation,Machine.inPlace,Elf.Format.address,Elf.Format.number,Elf.Format.info,Elf.Format.relocation]

theorem table_main {b : ByteArray} {ss : List Mapping.Segment} {ts : Elf.Tags} {t : Option Elf.Table} (ok : Elf.table b ss ts 7 8 9 (Machine.relocation .x86) = .ok t)
    {p n : Nat} (at_ : ts.lookup 7 = some p) (size : ts.lookup 8 = some n) : ∃ o, Mapping.mapRange ss b.size p n = some o ∧ rela .x86 b ss t = rows b o n := by
  unfold Elf.table at ok
  simp only [at_,size] at ok
  split at ok
  · simp_all
  · rename_i p' n' k e1 e2 e3
    cases e1; cases e2
    obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    split at ok
    · rename_i o found
      cases ok
      exact ⟨o,found,rela_rows ..⟩
    · cases ok
  · cases ok

/-- The relocation of a packed one. Its addend is what the word holds. -/
def packed (b : ByteArray) (ss : List Mapping.Segment) (p : Nat) : Option Entry := (Mapping.mapRange ss b.size p (Machine.word .x86)).map fun o => ⟨p,8,0,Elf.number b o 8⟩

theorem packed_loop {b : ByteArray} {ss : List Mapping.Segment} {f : Nat → List Entry → Result (ForInStep (List Entry))}
    (step : ∀ p done, f p done = match packed b ss p with | some e => .ok (.yield (e :: done)) | none => .error "unmapped packed relocation") :
    ∀ (sites : List Nat) (done all : List Entry), forIn sites done f = .ok all → ∃ es, sites.mapM (packed b ss) = some es ∧ all = es.reverse ++ done
  | [], done, all, h => by cases h; exact ⟨[],rfl,rfl⟩
  | p :: sites, done, all, h => by
    rw [List.forIn_cons,step] at h
    cases e : packed b ss p with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      obtain ⟨es,is,rfl⟩ := packed_loop step sites (x :: done) all h
      exact ⟨x :: es,by simp [e,is],by simp⟩

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {out : List β}, l.mapM f = some out → ∀ {x}, x ∈ l → ∃ y ∈ out, f x = some y
  | a :: l, out, h, x, mem => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨y,one,ys,rest,rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,List.mem_cons_self,one⟩
    · obtain ⟨z,own,is⟩ := mapM_mem rest mem
      exact ⟨z,List.mem_cons_of_mem _ own,is⟩

/-- What the tables of a file have. `startup` is the table that a program without a dynamic section reads itself. -/
structure Tables (b : ByteArray) (startup : Option (Nat × Nat)) (v : View) (packed main jumps : List Entry) : Prop where
  all : v.entries = packed ++ main ++ jumps
  /-- The words of the packed table name the sites. -/
  sites : ∃ t sites, Elf.table b v.segments v.tags 36 35 37 8 = .ok t ∧ readIncremental (Elf.payload b t) = some sites ∧ sites.mapM (FileRows.packed b v.segments) = some packed.reverse
  rest : ∀ p n, v.tags.lookup 7 = some p → v.tags.lookup 8 = some n → ∃ o, v.offset b p n = some o ∧ main = rows b o n
  calls : ∀ p n, v.tags.lookup 23 = some p → v.tags.lookup 2 = some n → n ≠ 0 → ∃ o, v.offset b p n = some o ∧ jumps = rows b o n
  direct : ∀ a z, startup = some (a,z) → a ≠ z → ∃ o, v.offset b a (z-a) = some o ∧ jumps = rows b o (z-a)

theorem tables {b : ByteArray} {startup : Option (Nat × Nat)} {f : File} (opened : File.open b startup = .ok f) :
    f.view.machine = .x86 ∧ ∃ packed main jumps, Tables b startup f.view packed main jumps := by
  unfold File.open at opened
  split at opened
  case h_2 => cases opened
  rename_i v read
  cases opened
  refine ⟨(View.read_sound read).2,?_⟩
  unfold View.read at read
  obtain ⟨w,parsed,read⟩ := CoreLink.bind_ok.mp read
  split at read
  case isFalse => cases read
  cases read
  unfold parse at parsed
  dsimp only at parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case h_3 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
  · obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨ts,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨x,same,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases same
    obtain ⟨_,from_,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    case h_2 => cases parsed
    rename_i decoded
    obtain ⟨_,loop,parsed⟩ := CoreLink.bind_ok.mp parsed
    have all := fun ss step => packed_loop (b := b) (ss := ss) step _ _ _ loop
    obtain ⟨es,sites,rfl⟩ := all _ fun p done => by
      unfold packed
      generalize Mapping.mapRange _ b.size p (Machine.word .x86) = r
      cases r <;> rfl
    obtain ⟨m,main,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    case h_4 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
    case h_3 =>
      rename_i q n kind _ e1 e2 e3
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      split at parsed
      case h_2 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
      rename_i o found
      obtain ⟨_,same,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases same
      obtain ⟨⟨_,_,_⟩,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases parsed
      refine ⟨_,_,_,rfl,⟨_,_,from_,decoded,by simpa using sites⟩,fun _ _ => table_main main,fun p' n' a s _ => ?_,nofun⟩
      cases e1.symm.trans a; cases e2.symm.trans s
      exact ⟨o,found,rela_rows ..⟩
    all_goals
      obtain ⟨_,same,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases same
      obtain ⟨⟨_,_,_⟩,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases parsed
      refine ⟨_,_,_,rfl,⟨_,_,from_,decoded,by simpa using sites⟩,fun _ _ => table_main main,fun p' n' a s no => ?_,nofun⟩
      simp_all
  · rename_i first stop _
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    · rename_i same
      obtain ⟨x,h,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases h
      obtain ⟨_,from_,parsed⟩ := CoreLink.bind_ok.mp parsed
      split at parsed
      case h_2 => cases parsed
      rename_i decoded
      obtain ⟨_,loop,parsed⟩ := CoreLink.bind_ok.mp parsed
      have all := fun ss step => packed_loop (b := b) (ss := ss) step _ _ _ loop
      obtain ⟨es,sites,rfl⟩ := all _ fun p done => by
        unfold packed
        generalize Mapping.mapRange _ b.size p (Machine.word .x86) = r
        cases r <;> rfl
      obtain ⟨m,main,parsed⟩ := CoreLink.bind_ok.mp parsed
      obtain ⟨_,h,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases h
      obtain ⟨⟨_,_,_⟩,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases parsed
      refine ⟨_,_,_,rfl,⟨_,_,from_,decoded,by simpa using sites⟩,fun _ _ => nofun,fun _ _ => nofun,fun a z h no => ?_⟩
      cases h
      exact absurd (by simpa using same) no
    · split at parsed
      case h_2 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
      rename_i o found
      obtain ⟨x,h,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases h
      obtain ⟨_,from_,parsed⟩ := CoreLink.bind_ok.mp parsed
      split at parsed
      case h_2 => cases parsed
      rename_i decoded
      obtain ⟨_,loop,parsed⟩ := CoreLink.bind_ok.mp parsed
      have all := fun ss step => packed_loop (b := b) (ss := ss) step _ _ _ loop
      obtain ⟨es,sites,rfl⟩ := all _ fun p done => by
        unfold packed
        generalize Mapping.mapRange _ b.size p (Machine.word .x86) = r
        cases r <;> rfl
      obtain ⟨m,main,parsed⟩ := CoreLink.bind_ok.mp parsed
      obtain ⟨_,h,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases h
      obtain ⟨⟨_,_,_⟩,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases parsed
      refine ⟨_,_,_,rfl,⟨_,_,from_,decoded,by simpa using sites⟩,fun _ _ => nofun,fun _ _ => nofun,fun a z h no => ?_⟩
      cases h
      exact ⟨o,found,rela_rows ..⟩

/-! ## What the loader does with a word -/

theorem row_in {b : ByteArray} {o n i : Nat} {e : Entry} (inside : 24*i+24 ≤ n) (is : row b (o+24*i) = some e) : e ∈ rows b o n :=
  List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (by omega),is⟩

theorem mem_rows {b : ByteArray} {o n : Nat} {e : Entry} (mem : e ∈ rows b o n) : ∃ i, 24*i+24 ≤ n ∧ row b (o+24*i) = some e := by
  obtain ⟨i,lt,is⟩ := List.mem_filterMap.mp mem
  exact ⟨i,by have := List.mem_range.mp lt; omega,is⟩

/-- Only a copy can have no bytes. -/
theorem writes_some {v : View} {b : ByteArray} (machine : v.machine = .x86) {e : Entry} (code : e.code ≠ 5) : 0 < v.written b e := by
  unfold View.written
  rw [machine]
  cases h : Machine.x86.request e.code with
  | none => exact (by decide : 0 < Machine.word .x86)
  | some r =>
    have wide : 0 < Machine.written .x86 r := by cases r <;> decide
    cases r <;> try exact wide
    unfold Machine.request at h
    split at h
    · cases h
    · have := List.find?_some h
      simp only [Machine.number,beq_iff_eq] at this
      exact absurd this.symm code

theorem insert_other {a : Nat} : ∀ (l : List Entry) (m : HashMap Nat Entry), (∀ e ∈ l, e.site ≠ a) → (l.foldl (fun m e => m.insert e.site e) m)[a]? = m[a]?
  | [], _, _ => rfl
  | e :: l, m, no => by
    rw [List.foldl_cons,insert_other l _ fun x mem => no x (List.mem_cons_of_mem _ mem),HashMap.getElem?_insert]
    simp [no e List.mem_cons_self]

/-- **The loader fills the word of a relocation in the last table by this relocation**, if none of the table is a copy. -/
theorem last {v : View} {b : ByteArray} (read : v.Read b) (machine : v.machine = .x86) {before jumps : List Entry} (all : v.entries = before ++ jumps) (copies : ∀ e ∈ jumps, e.code ≠ 5)
    {e : Entry} (mem : e ∈ jumps) : v.sites[e.site]? = some e := by
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem mem
  have apart := read.apart
  unfold View.writes at apart
  have apart := (List.pairwise_append.mp apart).1
  rw [all,← List.append_assoc,List.map_append,List.map_cons,List.pairwise_append] at apart
  have apart := (List.pairwise_cons.mp apart.2.1).1
  rw [read.sites,all,← List.append_assoc,List.foldl_append,List.foldl_cons,insert_other,HashMap.getElem?_insert_self]
  intro x mem' same
  have := apart _ (List.mem_map_of_mem mem')
  have one := writes_some (b := b) machine (copies e (by simp))
  have two := writes_some (b := b) machine (copies x (by simp [mem']))
  simp only at this
  omega

/-- A word that is found by the symbol of its relocation. -/
theorem bound_slot {c : Case} {site : Nat} {e : Entry} {k : Key} (machine : c.view.machine = .x86) (listed : c.view.sites[site]? = some e) (code : e.code = 7)
    (direct : c.indirect k = false) (finds : c.finds k e.row = true) : c.bound site k = true := by
  have request : Machine.x86.request 7 = some .jump := by decide
  unfold Case.bound View.word
  simp [listed,machine,code,request,direct,finds,Machine.distant]

/-- **An entry of the PLT calls the function whose symbol the relocation of its word names.** -/
theorem calls_slot {c : Case} {a site : Nat} {seen : Bool} {e : Entry} {k : Key} (machine : c.view.machine = .x86) (entry : c.entry a seen = some site)
    (listed : c.view.sites[site]? = some e) (code : e.code = 7) (direct : c.indirect k = false) (finds : c.finds k e.row = true) : c.calls a k seen = true := by
  have request : Machine.x86.request 7 = some .jump := by decide
  unfold Case.calls
  simp [entry,listed,bound_slot machine listed code direct finds,direct,Case.slotted,machine,code,request]

/-- **An entry for an indirect function of this file calls it** if the addend of its relocation is the address of the resolver. -/
theorem calls_resolver {c : Case} {a site g n off : Nat} {seen : Bool} {e : Entry} {k : Key} (machine : c.view.machine = .x86) (entry : c.entry a seen = some site)
    (listed : c.view.sites[site]? = some e) (code : e.code = 37) (indirect : c.indirect k = true) (at_ : c.place k = .inside g n off)
    (home : c.home (g,n) off = some e.addend) (own : c.foreign site = true) : c.calls a k seen = true := by
  have request : Machine.x86.request 37 = some .indirect := by decide
  unfold Case.calls Case.bound
  simp [entry,listed,indirect,machine,code,request,at_,home,own]

/-- A part of bytes that nothing changes. -/
theorem constant_part {c : Case} {a n flags k m : Nat} (all : c.constant a n flags = true) (_ : 0 < m) (fits : k+m ≤ n) : c.constant (a+k) m flags = true := by
  unfold Case.constant Case.writable File.still at all ⊢
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.all_eq_true,View.allows,List.any_eq_true,Bool.or_eq_true,decide_eq_true_eq,not_and] at all ⊢
  obtain ⟨⟨⟨x,mem,h⟩,no⟩,quiet⟩ := all
  refine ⟨⟨⟨x,mem,⟨⟨h.1.1,by omega⟩,by omega⟩⟩,fun x mem h below => ?_⟩,fun w mem => ?_⟩
  · have := no x mem ⟨h.1,by omega⟩
    omega
  · have := quiet w mem
    omega

/-- Where a part of stored bytes is. -/
theorem near_part {c : Case} {a n p k m : Nat} (all : c.near a n = some p) (some_ : 0 < m) (fits : k+m ≤ n) : c.near (a+k) m = some (p+k) :=
  Mapping.mapRange_subrange c.file.read.layout all k m (by omega) fits

#print axioms tables
#print axioms last
#print axioms calls_slot
#print axioms calls_resolver
end FileRows
