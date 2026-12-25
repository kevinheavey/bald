import PltCallsWitness
import GotWords
import SectionMeans
import LoaderRows

/-! The file of `PltCallsWitness` meets all that `ContentsClaim` says about a file. Its code calls `f` through the PLT and loads the address of `f` from the GOT, so it has relocated
code, a PLT entry, a word of the GOT and relocations of the loader. -/
open SystemLink SystemLink.Meaning PltCallsWitness
namespace ContentsExample

/-- What the proofs below read from the file. -/
structure Reads (c : Case) : Prop where
  machine : c.view.machine = .x86
  entries : c.view.entries = [⟨0x1250,6,1,0⟩,⟨0x1248,7,1,0⟩]
  writes : c.view.writes c.bytes = [(0x1250,8),(0x1248,8),(0x1238,16)]
  near : c.near 368 16 = some 368
  allows : c.view.allows 5 368 16 = true
  closed : c.writable 368 16 = false
  symbol : c.view.symbol c.bytes 1 = some ⟨[102],false,0,none,none⟩
  opens : c.view.allows 2 0x1248 16 = true
  tags : c.view.tags.lookup 20 = some 7 ∧ c.view.tags.lookup 0x6ffffff9 = none ∧ c.view.tags.lookup 23 = some 312 ∧ c.view.tags.lookup 2 = some 24
  rows : c.near 312 24 = some 312
  dynamic : c.view.kind = 3 ∧ c.view.tags.lookup 12 = none ∧ c.view.tags.lookup 13 = none
  plain : c.view.segments.find? (·.kind == 0x6474e552) = none ∧ c.view.access.filter (·.1.kind == 0x6474e553) = []

theorem reads {f : File} (own : f.bytes = bytes) (all : facts f.view = true) : Reads (case f) := by
  unfold facts at all
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,rows⟩,_⟩,list⟩,size⟩,_⟩,_⟩,_⟩,symbol⟩,writes⟩,machine⟩,near⟩,allows⟩,closed⟩,entries⟩,opens⟩,kind⟩,count⟩,⟨⟨⟨⟨dyn,init⟩,fini⟩,relro⟩,note⟩⟩ := all
  rw [← own] at symbol writes near rows
  exact ⟨machine,entries,writes,near,allows,closed,symbol,opens,⟨kind,count,list,size⟩,rows,⟨dyn,init,fini⟩,⟨Option.isNone_iff_eq_none.mp relro,List.isEmpty_iff.mp note⟩⟩

/-- The loader finds `f` by the only symbol. -/
theorem finds {f : File} (r : Reads (case f)) : (case f).finds 0 1 = true := by
  unfold Case.finds Case.asks Case.dynamic
  rw [show (case f).view.symbol (case f).bytes 1 = _ from r.symbol,Option.any_some,show (case f).label 0 = "f" from rfl,PltCallsWitness.plain,show (case f).version 0 = none from version,
    show (case f).plan.dynamic 0 = true from bound_.1,show ((case f).place 0 != .missing) = true from bound_.2]
  simp only [show letters "f" = [102] from by decide +kernel]
  rfl

/-- **The word at 0x1250 has the address of `f`** once the file is loaded. -/
theorem word {f : File} (r : Reads (case f)) : Stages.Spots.holds (case f) .address 0 0x1250 = true := by
  refine GotWords.address_found (row := 1) (addend := 0) r.machine ?_ (finds r)
  have mem : (⟨0x1250,6,1,0⟩ : Entry) ∈ (case f).view.entries := by rw [r.entries]; exact List.mem_cons_self
  refine GotWords.listed r.machine mem fun x mem _ => ?_
  rw [r.entries] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> decide

/-- Numbers in the code. -/
theorem numbers {f : File} (own : f.bytes = bytes) (r : Reads (case f)) : (case f).number 369 4 = some 0xffffffeb ∧ (case f).number 376 4 = some 0x10d4 ∧ (case f).number 374 1 = some 0x8b := by
  have at_ (k n : Nat) (some_ : 0 < n) (fits : k+n ≤ 16) := FileRows.near_part r.near some_ fits
  unfold Case.number
  rw [show 369 = 368+1 from rfl,at_ 1 4 (by decide) (by decide),show 376 = 368+8 from rfl,at_ 8 4 (by decide) (by decide),show 374 = 368+6 from rfl,at_ 6 1 (by decide) (by decide),
    show (case f).bytes = bytes from own]
  decide +kernel

theorem quiet {f : File} (r : Reads (case f)) {k n : Nat} (fits : k+n ≤ 16) : (case f).file.still (368+k) n = true := by
  unfold File.still
  rw [show (case f).file.view.writes (case f).file.bytes = _ from r.writes]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- **The section is right**: both instructions reach `f`, and nothing else has changed. -/
theorem section_ {f : File} (opened : File.open bytes none = .ok f) (own : f.bytes = bytes) (all : facts f.view = true) : (case f).holds 0 368 = true := by
  have r := reads own all
  obtain ⟨n1,n2,n3⟩ := numbers own r
  have is : (case f).data 0 = PltCallsWitness.code := by
    change (if _ then _ else if _ then PltCallsWitness.code else PltCallsWitness.code) = _
    split
    · rfl
    · split <;> rfl
  have key : (case f).link.key 0 1 = 0 := rfl
  refine SectionMeans.holds (p := 368) (start := none) (keeps := fun _ => true) (joins := fun _ => false) (what := fun n => if n = 0 then (1,4) else (8,4)) ?_ ?_ (fun _ => rfl) ?_
    (fun _ _ => rfl) ?_ ?_
  all_goals simp only [is]
  · exact ⟨rfl,rfl,r.near,rfl,nofun,r.allows,.inr (.inl r.closed)⟩
  · intro n lt mark
    have : n = 0 ∨ n = 1 := by have : n < 2 := lt; omega
    rcases this with rfl | rfl <;> cases mark
  · intro n lt _
    have : n = 0 ∨ n = 1 := by have : n < 2 := lt; omega
    rcases this with rfl | rfl
    · refine ⟨rfl,.whole .branch 4 .signed,rfl,?_⟩
      refine FieldMeans.branch (S := 0x160) (y := -21) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨?_,quiet (k := 1) (n := 4) r (by decide)⟩ ?_
      · exact n1
      · have dynamic : (case f).dynamic 0 = true := by
          unfold Case.dynamic
          rw [show (case f).plan.dynamic 0 = true from bound_.1,show ((case f).place 0 != .missing) = true from bound_.2]
          rfl
        change (case f).reaches 0 0x160 0 = true
        unfold Case.reaches
        simp only [dynamic,ite_true,calls opened all,Bool.true_or]
    · refine ⟨rfl,.whole (.slotRelative .address) 4 .signed,rfl,?_⟩
      refine FieldMeans.slot (S := 0x1250) (y := 0x10d4) (by decide) (by decide) (by decide) (by decide) ⟨?_,quiet (k := 8) (n := 4) r (by decide)⟩ (fun _ => ?_) ?_
      · exact n2
      · exact n3
      · exact word r
  · rw [show (case f).bytes = bytes from own]
    intro q lt
    have lt : q < 16 := lt
    by_cases one : 1 ≤ q ∧ q < 5
    · exact .inl ⟨(1,4),by decide,one⟩
    by_cases two : 8 ≤ q ∧ q < 12
    · exact .inl ⟨(8,4),by decide,two⟩
    · exact .inr ((by decide +kernel : ∀ q < 16, ¬(1 ≤ q ∧ q < 5) → ¬(8 ≤ q ∧ q < 12) → Relr.Elf.bytes bytes (368+q) = Relr.Elf.bytes PltCallsWitness.code.data q) q lt one two)
  · intro w mem
    rw [r.writes] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    refine .inr (.inl ?_)
    rcases mem with rfl | rfl | rfl <;> decide

/-- **The assumptions of `FieldsWritten.field_written` about the file hold for its call**, with the addresses, the bytes and the place of `FieldsExample.call_written`. -/
theorem call_meant {f : File} (opened : File.open bytes none = .ok f) (own : f.bytes = bytes) (all : facts f.view = true) :
    FieldMeans.Meant (case f) 0x170 0 PltCallsWitness.code {offset := 1, code := 4, symbol := 1, addend := -4} ⟨0x160,0x160,0,fun _ => 0,0,0,0,0⟩ (.whole .branch 4 .signed) ∧
      (case f).near 0x171 4 = some 369 ∧ (List.range 4).map (fun i => Relr.Elf.bytes (case f).bytes (369+i)) = [0xeb,0xff,0xff,0xff] ∧ (case f).file.still 0x171 4 = true := by
  have r := reads own all
  refine ⟨⟨by decide,?_⟩,FileRows.near_part r.near (k := 1) (m := 4) (by decide) (by decide),by rw [show (case f).bytes = bytes from own]; decide +kernel,quiet (k := 1) (n := 4) r (by decide)⟩
  have dynamic : (case f).dynamic 0 = true := by
    unfold Case.dynamic
    rw [show (case f).plan.dynamic 0 = true from bound_.1,show ((case f).place 0 != .missing) = true from bound_.2]
    rfl
  change (case f).reaches 0 0x160 0 = true
  unfold Case.reaches
  simp only [dynamic,ite_true,calls opened all,Bool.true_or]

/-- One word of the GOT and one PLT entry, both for `f`, which has a row in the table for the dynamic symbols. -/
def spots : Stages.Spots := {words := [((.address,0),0x1250)], calls := [(0,0x160)], rows := [(0,1)]}

/-- **The loader's relocations are in order**: `R_X86_64_GLOB_DAT` and `R_X86_64_JUMP_SLOT` for `f`. -/
theorem loader {f : File} (own : f.bytes = bytes) (r : Reads (case f)) : (∀ e ∈ (case f).view.entries, LoaderRows.Proper (case f) spots e) ∧ LoaderRows.Tables (case f) := by
  obtain ⟨kind,count,list,size⟩ := r.tags
  have listed : 1 < (case f).places.count ∧ ∃ k, (k,1) ∈ spots.rows ∧ (case f).finds k 1 = true := ⟨Nat.lt_succ_self 1,0,List.mem_cons_self,finds r⟩
  have opens (k : Nat) (le : k ≤ 8) : (case f).view.allows 2 (0x1248+k) 8 = true := by
    have := r.opens
    unfold View.allows at this ⊢
    obtain ⟨x,mem,h⟩ := List.any_eq_true.mp this
    refine List.any_eq_true.mpr ⟨x,mem,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1,by omega⟩,by omega⟩
  have eight (e : Entry) (plain : Machine.x86.request e.code = some .slot ∨ Machine.x86.request e.code = some .jump) : (case f).view.written (case f).bytes e = 8 := by
    unfold View.written
    rw [r.machine]
    rcases plain with h | h <;> rw [h] <;> rfl
  refine ⟨fun e mem => ?_,⟨by rw [kind]; rfl,fun _ _ table size' one two i lt => ?_,fun n h => ?_⟩⟩
  · rw [r.entries] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide,by decide,fun _ => listed,fun _ => rfl,by rw [eight _ (.inl (by decide))]; exact opens 8 (by decide),nofun⟩
    · exact ⟨by decide,by decide,fun _ => listed,fun _ => rfl,by rw [eight _ (.inr (by decide))]; exact opens 0 (by decide),nofun⟩
  · cases list.symm.trans one
    cases size.symm.trans two
    obtain rfl : i = 0 := by omega
    refine ⟨7,?_,by decide⟩
    unfold Case.number
    rw [show 312+24*0+8 = 312+8 from rfl,FileRows.near_part r.rows (k := 8) (m := 4) (by decide) (by decide),show (case f).bytes = bytes from own]
    decide +kernel
  · rw [count] at h; cases h

/-! ## All conditions of the stage -/

theorem present (f : File) : (case f).present = [(0,368)] := by
  have base : (case f).places.base[((0,1) : Section)]? = some 368 := by simp [case,places]
  unfold Case.present
  rw [show (case f).program.atoms.size = 1 from rfl,show List.range 1 = [0] from rfl]
  exact List.filterMap_cons_some (b := (0,368)) (by change Option.map _ ((case f).places.base[((0,1) : Section)]?) = _; rw [base]; rfl)

theorem data (f : File) : (case f).data 0 = PltCallsWitness.code := by
  change (if _ then _ else if _ then PltCallsWitness.code else PltCallsWitness.code) = _
  split
  · rfl
  · split <;> rfl

/-- The program has no code to run at the start. -/
theorem routines {f : File} (r : Reads (case f)) : (case f).routines = true := by
  have none_ (s : String) (differs : (PltCallsWitness.code.name == s) = false) : (case f).parts (·.name == s) = some [] := by
    unfold Case.parts
    rw [show (case f).program.atoms.size = 1 from rfl,show List.range 1 = [0] from rfl,List.filter_cons_of_neg (by
      change ¬((PltCallsWitness.code.size != 0 && PltCallsWitness.code.name == s) = true)
      rw [differs]; simp)]
    simp
  have index (s : String) : (case f).link.source.index[s]? = none := Std.HashMap.getElem?_empty
  unfold Case.routines
  simp only [List.all_cons,List.all_nil,Bool.and_true,none_ ".init" (by decide +kernel),none_ ".fini" (by decide +kernel),index,Option.filter_none,r.dynamic.2.1,r.dynamic.2.2]
  simp [Case.inTurn]

/-- Words alone don't get in each other's way. -/
theorem words_only : ∀ (l : List (Nat × Nat × Bool)) (w : Nat), (∀ x ∈ l, x.2.2 = false) →
    (l.foldl (init := some (0,w)) fun ends (a,n,mine) => do
      let (vars,words) ← ends
      guard ((if mine then words else vars) ≤ a)
      return if mine then (max vars (a+n),words) else (vars,max words (a+n))).isSome = true
  | [], _, _ => rfl
  | (a,n,mine)::l, w, h => by
    obtain rfl : mine = false := h _ List.mem_cons_self
    simpa using words_only l (max w (a+n)) fun x mem => h x (List.mem_cons_of_mem _ mem)

theorem slots (f : File) : (case f).slots = true := by
  unfold Case.slots
  refine words_only _ 0 fun x mem => ?_
  rw [List.mem_mergeSort,List.mem_append,List.mem_append] at mem
  rw [present] at mem
  rcases mem with (mem | mem) | mem
  · obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,_,is⟩ := List.mem_filterMap.mp mem
    simp only [Option.bind_eq_bind,Option.pure_def] at is
    obtain ⟨rule,_,is⟩ := Option.bind_eq_some_iff.mp is
    split at is <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,false_and,exists_false] at is
    all_goals
      obtain ⟨_,_,_,_,_,_,rfl⟩ := is
      rfl
  · obtain ⟨e,_,is⟩ := List.mem_filterMap.mp mem
    split at is <;> cases is
    rfl
  · obtain ⟨p,one,is⟩ := List.mem_filterMap.mp mem
    cases List.mem_singleton.mp one
    simp only [data] at is
    cases is

theorem guarded {f : File} (r : Reads (case f)) : (case f).guarded = true := by
  have open_ : (case f).sealed = none := by unfold Case.sealed; rw [r.plain.1]; rfl
  unfold Case.guarded
  rw [open_,present,r.entries,show (case f).options.relro = true from rfl,show (case f).options.protect = false from rfl]
  simp [r.machine,show Machine.x86.request 6 = some .slot by decide,show Machine.x86.request 7 = some .jump by decide]

theorem featured {f : File} (r : Reads (case f)) : (case f).featured = true := by
  unfold Case.featured Case.promised
  rw [r.plain.2,show SystemLink.features (case f).plan = SystemLink.features program.plan from rfl,show SystemLink.features program.plan = 0 by decide +kernel]
  rfl

/-- **The file has all that the stage for contents owes.** -/
theorem all_conditions {f : File} (opened : File.open bytes none = .ok f) (own : f.bytes = bytes) (all : facts f.view = true) :
    LinkReference.Equivalence.Delivers .contents (case f) := by
  have r := reads own all
  obtain ⟨rows,tables⟩ := loader own r
  have sections : (case f).sections = true := by
    unfold Case.sections
    rw [present]
    simp [section_ opened own all]
  have edges : (case f).edges = true := by
    unfold Case.edges
    rw [show (case f).places.edge.toList = [] from Std.HashMap.toList_empty]
    rfl
  have applied : (case f).applied = true := by
    unfold Case.applied
    rw [r.dynamic.1]
    simp [show (case f).places.startup = none from rfl]
  intro x mem owner_
  have conditions : ∀ x ∈ (case f).conditions, x.2 = true ∨ LinkReference.Equivalence.owner x.1 ≠ .contents := by
    unfold Case.conditions
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨.inl sections,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inl (routines r),.inr ?_,.inr ?_,.inl edges,.inl applied,.inl (LoaderRows.written r.machine rows tables),.inl (slots f),
      .inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inl (featured r),.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inl (LoaderRows.resolvers r.machine rows),.inl (guarded r),.inr ?_,.inr ?_⟩ <;>
      decide +kernel
  exact (conditions x mem).resolve_right (fun h => h owner_)

/-- **There is a file with all that `ContentsClaim` promises about one**: its word in the GOT and its PLT entry lead to `f`, the loader's relocations name `f`, and each condition of
the stage holds. -/
theorem example_file : ∃ c : Case, File.open c.bytes none = .ok c.file ∧ spots.Filled c ∧ spots.Named c ∧ LinkReference.Equivalence.Delivers .contents c := by
  obtain ⟨f,opened,all⟩ := opens
  have own : f.bytes = bytes := by
    unfold File.open at opened
    split at opened <;> cases opened
    rfl
  have r := reads own all
  refine ⟨case f,by rw [show (case f).bytes = bytes from own]; exact opened,⟨fun x mem => ?_,fun x mem => ?_⟩,LoaderRows.named (loader own r).1,all_conditions opened own all⟩
  · cases List.mem_singleton.mp mem
    exact word r
  · cases List.mem_singleton.mp mem
    exact calls opened all

#print axioms word
#print axioms section_
#print axioms call_meant
#print axioms loader
#print axioms all_conditions
#print axioms example_file
end ContentsExample
