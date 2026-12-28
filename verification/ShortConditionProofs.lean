import ShortAlikeProofs

/-! What `Case.unusual` checks is what the proof about the short description assumes of unwind records. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

theorem usual_spec (h : Alone c β) {r : Nat} (ok : c.usual r = true) : ∃ p n, Usual c r p n := by
  unfold Case.usual at ok
  have ok := getD_true ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at ok
  obtain ⟨back,read,_,⟨some_,low⟩,len,_,q,near',letters,found,ok⟩ := ok
  rw [List.find?_range_eq_some] at found
  obtain ⟨zero,few,before⟩ := found
  have rest : ∃ n p, (Elf.number c.bytes (q+(13+letters+Elf.number c.bytes (q+(13+letters)) 1)) 1 = 0x1b ∧ n = 4 ∨
      Elf.number c.bytes (q+(13+letters+Elf.number c.bytes (q+(13+letters)) 1)) 1 = 0x1c ∧ n = 8) ∧ c.near r (8+2*n) = some p ∧
      14+letters+Elf.number c.bytes (q+(13+letters)) 1 ≤ 4+len ∧
      SystemLink.Frames.encoding c.bytes q = .ok (Elf.number c.bytes (q+(13+letters+Elf.number c.bytes (q+(13+letters)) 1)) 1) ∧
      c.file.still (r+4-back) (4+len) = true ∧ c.file.still r (8+2*n) = true ∧ back ≤ p+4 ∧ q = p+4-back ∧
      ((r : Int)+8+Case.signed n (Elf.number c.bytes (p+8) n)) % 2^64 < 2^63 := by
    have ends : ∀ n, (c.near r (8+2*n)).bind (fun p => (guard (((r : Int)+8+Case.signed n (Elf.number c.bytes (p+8) n)) % 2^64 < 2^63) : Option Unit).bind fun _ => some (decide (14+letters+Elf.number c.bytes (q+(13+letters)) 1 ≤ 4+len) &&
        (SystemLink.Frames.encoding c.bytes q).toOption == some (Elf.number c.bytes (q+(13+letters+Elf.number c.bytes (q+(13+letters)) 1)) 1) &&
        c.file.still (r+4-back) (4+len) && c.file.still r (8+2*n) && decide (back ≤ p+4) && q == p+4-back)) = some true →
        ∃ p, c.near r (8+2*n) = some p ∧ 14+letters+Elf.number c.bytes (q+(13+letters)) 1 ≤ 4+len ∧
      SystemLink.Frames.encoding c.bytes q = .ok (Elf.number c.bytes (q+(13+letters+Elf.number c.bytes (q+(13+letters)) 1)) 1) ∧
      c.file.still (r+4-back) (4+len) = true ∧ c.file.still r (8+2*n) = true ∧ back ≤ p+4 ∧ q = p+4-back ∧
      ((r : Int)+8+Case.signed n (Elf.number c.bytes (p+8) n)) % 2^64 < 2^63 := by
      intro n ok
      obtain ⟨p,near,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,within,ok⟩ := Option.bind_eq_some_iff.mp ok
      have within := guard_some.mp within
      simp only [Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩ := ok
      refine ⟨p,near,a,?_,d,e,f,g,within⟩
      cases enc : SystemLink.Frames.encoding c.bytes q with
      | error => rw [enc] at b; cases b
      | ok v => rw [enc] at b; exact congrArg _ (Option.some.inj b)
    split at ok
    · rename_i four
      obtain ⟨p,h⟩ := ends 4 ok
      exact ⟨4,p,.inl ⟨beq_iff_eq.mp four,rfl⟩,h⟩
    · split at ok
      · rename_i eight
        obtain ⟨p,h⟩ := ends 8 ok
        exact ⟨8,p,.inr ⟨beq_iff_eq.mp eight,rfl⟩,h⟩
      · cases ok
  obtain ⟨n,p,width,near,fits,encoding,s1,s2,high,rfl,within⟩ := rest
  have back_ : back = num c.bytes (p+4) 4 := near_number near (d := 4) (Nat.le_add_right 8 _) (by decide) read
  subst back_
  simp only [num_eq,← Nat.add_assoc] at near' before zero fits encoding width within high low some_ s1 ⊢
  exact ⟨p,n,near,⟨some_,high,low⟩,h.still s2,by unfold less; omega,_,letters,near',h.still s1,List.mem_range.mp few,fun i lt => by simpa using before i lt,by simpa using zero,fits,encoding,width⟩

theorem table_calm (h : Alone c β) (ok : c.tableCalm = true) : ∀ a rows, c.view.unwind c.bytes = some (a,rows) →
    (∀ g ∈ headers c.bytes, g.kind = 0x6474e550 → Still c.view g.address g.stored) ∧ ∀ row ∈ rows, ∃ p n, Usual c row.2 p n := by
  intro a rows table
  unfold Case.tableCalm at ok
  rw [table] at ok
  simp only [Bool.and_eq_true] at ok
  refine ⟨fun g mg kind => ?_,fun row mem => usual_spec h (Array.all_eq_true_iff_forall_mem.mp ok.2 row mem)⟩
  have := List.all_eq_true.mp ok.1 g.segment (by rw [h.reads.segments]; exact List.mem_map_of_mem mg)
  rcases Bool.or_eq_true _ _ |>.mp this with e | e
  · exact absurd kind (by simpa [Header.segment] using e)
  · exact h.still e

theorem chain_all {p stop : Nat} {us : List Nat} (k : Chain c.bytes p us stop) : ∀ fuel, stop-p ≤ fuel → c.trail stop fuel p = us := by
  induction k with
  | nil =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ => unfold Case.trail; rw [ite_eq_left (Nat.le_refl _)]
  | @cons p stop us some_ k ih =>
    intro fuel enough
    have := k.le
    obtain ⟨fuel,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by omega⟩
    unfold Case.trail
    rw [ite_eq_right (by omega),num_eq,ih fuel (by omega)]

theorem list_calm (h : Alone c β) {start : Nat} (ok : c.listCalm start = true) : ∀ rows p z us, Listed c start rows p z us →
    Still c.view start (z+4-p) ∧ ∀ u ∈ us, num c.bytes (u+4) 4 ≠ 0 → ∃ n, Usual c (start+(u-p)) u n := by
  intro rows p z us k
  unfold Case.listCalm at ok
  have ok := getD_true ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨room,_,q,near,stop,walk,_,inside,still,all⟩ := ok
  obtain ⟨room',near',fits⟩ := k.near
  have some_ : 0 < room := by
    cases room with
    | zero => cases walk
    | succ => omega
  have le := k.chain.le
  have same : p = q := by
    have a := near_part (d := 0) near (show 0+1 ≤ room by omega) (by omega)
    have b := near_part (d := 0) near' (show 0+1 ≤ room' by omega) (by omega)
    exact (Option.some.inj (a.symm.trans b)).symm
  subst same
  have fuel : stop-p ≤ room := by omega
  obtain ⟨vs,chain,zero⟩ := walk_chain walk
  obtain ⟨ws,rfl,rest⟩ := chain.same k.chain k.stop
  have none_ : ws = [] ∧ stop = z := by
    cases rest with
    | nil => exact ⟨rfl,rfl⟩
    | cons n _ => exact absurd zero n
  obtain ⟨rfl,rfl⟩ := none_
  rw [chain_all chain room fuel] at all
  refine ⟨h.still still,fun u mu some_ => ?_⟩
  have := List.all_eq_true.mp all u (by simpa using mu)
  rw [num_eq] at this
  rcases Bool.or_eq_true _ _ |>.mp this with e | e
  · exact absurd (beq_iff_eq.mp e) some_
  · obtain ⟨q,n,usual⟩ := usual_spec h e
    have in_ := k.chain.inside u (by simpa using mu)
    have a := near_part (d := 0) usual.near (Nat.le_trans (by decide : 0+4 ≤ 8) (Nat.le_add_right ..)) (by decide)
    have b := near_part (d := u-p) near' (show u-p+4 ≤ room' by omega) (by omega)
    have := Option.some.inj (a.symm.trans b)
    rw [show q = u by omega] at usual
    exact ⟨n,usual⟩

/-- `Case.once` finds every place of a record. -/
theorem shown_mem {rows : Array SystemLink.Unwind.Row} {i : Nat} {r header : SystemLink.Frames.Record} {code size n : Nat} (seen : Seen c rows i r header code size)
    (back : c.number ((SystemLink.Unwind.lookup rows code).2+4) 4 = some n) :
    ((i,r.start),(SystemLink.Unwind.lookup rows code).2) ∈ c.shown rows ∧ ((i,header.start),(SystemLink.Unwind.lookup rows code).2+4-n) ∈ c.shown rows := by
  obtain ⟨rs,read,mr,_⟩ := seen.read
  obtain ⟨s,f,m,off,base,subject,place,home,rfl⟩ := seen.covers.1.subject
  obtain ⟨encoding,enc,ext⟩ := seen.covers.1.extent
  suffices all : ∀ y ∈ [((i,r.start),(SystemLink.Unwind.lookup rows ((base : Int)+s.addend).toNat).2),
      ((i,header.start),(SystemLink.Unwind.lookup rows ((base : Int)+s.addend).toNat).2+4-n)], y ∈ c.shown rows from ⟨all _ (by simp),all _ (by simp)⟩
  intro y my
  unfold Case.shown
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr seen.atom.1,?_⟩
  dsimp only
  rw [ite_eq_right (by simp [seen.atom.2])]
  unfold recordsOf at read
  rw [read]
  refine List.mem_flatMap.mpr ⟨r,Array.mem_toList_iff.mpr mr,?_⟩
  have good : (size != 0 && rows.size != 0 && (SystemLink.Unwind.lookup rows ((base : Int)+s.addend).toNat).1 == ((base : Int)+s.addend).toNat) = true := by
    simp [seen.covers.2,seen.hit.row.1,seen.hit.row.2]
  simp only [Option.bind_eq_bind,seen.cie.1,subject,Option.bind_some,place,home,enc,ext,back,good]
  exact my

/-- The entries of a list that a table takes in agree about each key. -/
theorem agree {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] [BEq ν] [LawfulBEq ν] {all : List (κ × ν)} {seen out : Std.HashMap κ ν}
    (ok : all.foldl (fun (seen : Option (Std.HashMap κ ν)) (y : κ × ν) => do
      let seen ← seen
      match seen[y.1]? with
      | some b => if y.2 == b then some seen else none
      | none => some (seen.insert y.1 y.2)) (some seen) = some out) :
    (∀ (k : κ) a, seen[k]? = some a → out[k]? = some a) ∧ ∀ y ∈ all, out[y.1]? = some y.2 := by
  induction all generalizing seen with
  | nil => cases ok; exact ⟨fun _ _ h => h,nofun⟩
  | cons y all ih =>
    have stuck : ∀ all : List (κ × ν), all.foldl (fun (seen : Option (Std.HashMap κ ν)) (y : κ × ν) => do
      let seen ← seen
      match seen[y.1]? with
      | some b => if y.2 == b then some seen else none
      | none => some (seen.insert y.1 y.2)) none = none := by
      intro all
      induction all with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [List.foldl_cons] at ok
    simp only [Option.bind_eq_bind,Option.bind_some] at ok
    cases at_ : seen[y.1]? with
    | some b =>
      rw [at_] at ok
      dsimp only at ok
      split at ok
      · rename_i e
        obtain ⟨keep,rest⟩ := ih ok
        refine ⟨keep,fun z mz => ?_⟩
        rcases List.mem_cons.mp mz with rfl | mz
        · rw [beq_iff_eq.mp e]; exact keep _ _ at_
        · exact rest z mz
      · have := stuck all
        simp only [Option.bind_eq_bind] at this
        rw [this] at ok; cases ok
    | none =>
      rw [at_] at ok
      obtain ⟨keep,rest⟩ := ih ok
      refine ⟨fun k a h => keep k a ?_,fun z mz => ?_⟩
      · rw [Std.HashMap.getElem?_insert]
        split
        · rename_i e; rw [← beq_iff_eq.mp e,at_] at h; cases h
        · exact h
      · rcases List.mem_cons.mp mz with rfl | mz
        · exact keep _ _ (by simp)
        · exact rest z mz

theorem one_each {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] [BEq ν] [LawfulBEq ν] {all : List (κ × ν)} (ok : Case.oneEach all = true) :
    ∃ out : Std.HashMap κ ν, ∀ y ∈ all, out[y.1]? = some y.2 := by
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨out,(agree ok).2⟩

theorem once_spec (ok : c.once = true) : Once c := by
  obtain ⟨out,all⟩ := one_each ok
  unfold Case.allShown at all
  have found : ∀ {rows : Array SystemLink.Unwind.Row}, Lists c rows → rows.size ≠ 0 → ∀ y ∈ c.shown rows, out[y.1]? = some y.2 := by
    intro rows list some_ y my
    refine all y ?_
    cases list with
    | none => exact absurd rfl some_
    | table h => rw [h]; exact List.mem_append_left _ my
    | listed mem h => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,by rw [h]; exact my⟩)
  have one : ∀ i s a, Shown c i s a → out[(i,s)]? = some a := by
    intro i s a is
    cases is with
    | own seen =>
      obtain ⟨n,back,_⟩ := seen.hit.back
      exact found seen.list seen.hit.row.1 _ (shown_mem seen back).1
    | header seen back => exact found seen.list seen.hit.row.1 _ (shown_mem seen back).2
  intro i s a b ha hb
  exact Option.some.inj ((one i s a ha).symm.trans (one i s b hb))

/-- The inputs are as compilers and assemblers write them. -/
theorem tidy_spec (ok : c.tidy = true) {i' s : Nat} {o : Object} (hi : i' < c.program.atoms.size) (named : SystemLink.Frames.named c.program.atoms[i']!.data = true)
    (same : Contents o s c.program.atoms[i']!.data) : ∃ rs, SystemLink.Frames.records c.program.atoms[i']!.data = .ok rs ∧ Tidy o.sections[s]! c.program.atoms[i']!.data ∧
      ∀ r ∈ rs, c.described c.program.atoms[i']! r = true := by
  unfold Case.tidy at ok
  have := Array.all_eq_true_iff_forall_mem.mp ok c.program.atoms[i']! (by rw [getElem!_pos c.program.atoms i' hi]; exact Array.getElem_mem hi)
  rw [named] at this
  simp only [Bool.not_true,Bool.false_or] at this
  split at this
  · cases this
  rename_i rs read
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq] at this
  obtain ⟨⟨⟨⟨flags,kind⟩,codes⟩,up⟩,described⟩ := this
  refine ⟨rs,read,?_,fun r mr => Array.all_eq_true_iff_forall_mem.mp described r mr⟩
  have bits : ∀ m, m &&& 0x415 = m → o.sections[s]!.flags &&& m = 0 := by
    intro m e
    rw [← same.flags,← e,Nat.and_comm m,← Nat.and_assoc,flags,Nat.zero_and]
  refine ⟨?_,?_,?_,?_,?_,fun r mr => ?_,?_⟩
  · unfold Section.merges; rw [bits 0x10 (by decide)]; rfl
  · unfold Section.zeros; rw [← same.kind]; simpa using kind
  · unfold Section.writes; rw [bits 1 (by decide)]; rfl
  · unfold Section.code; rw [bits 4 (by decide)]; rfl
  · unfold Section.threads; rw [bits 0x400 (by decide)]; rfl
  · have := Array.all_eq_true_iff_forall_mem.mp codes r mr
    simpa using this
  · have next : ∀ i, i+1 < c.program.atoms[i']!.data.relocs.size → c.program.atoms[i']!.data.relocs[i]!.offset < c.program.atoms[i']!.data.relocs[i+1]!.offset :=
      fun i lt => by simpa using List.all_eq_true.mp up i (List.mem_range.mpr (by omega))
    intro i j lt hj
    obtain ⟨n,rfl⟩ : ∃ n, j = i+n+1 := ⟨j-i-1,by omega⟩
    clear lt
    induction n with
    | zero => exact next i hj
    | succ n ih => exact Nat.lt_trans (ih (by omega)) (next (i+n+1) hj)

theorem usual_all (ok : c.unusual = []) : (∀ p ∈ c.ordinary, p.2 = true) ∧ (c.loaded = false → c.options.tolerant = false ∧ c.options.ignored = [] → ∀ p ∈ c.alone, p.2 = true) := by
  unfold Case.unusual at ok
  rw [List.map_eq_nil_iff,List.filter_eq_nil_iff] at ok
  refine ⟨fun p mem => by simpa using ok p (List.mem_append_left _ mem),fun loaded strict p mem => ?_⟩
  simpa using ok p (List.mem_append_right _ (by rw [loaded,strict.1,strict.2]; exact mem))

/-- A file without unusual unwind records. -/
theorem usual_file (h : Alone c β) (ok : c.unusual = []) : Calm c ∧ Once c ∧ c.tidy = true := by
  have all := (usual_all ok).1
  have list : c.lists.all c.listCalm = true := all ("list",_) (by simp [Case.ordinary])
  exact ⟨⟨fun start mem => list_calm h (List.all_eq_true.mp list start mem),table_calm h (all ("table",c.tableCalm) (by simp [Case.ordinary]))⟩,
    once_spec (all ("once",c.once) (by simp [Case.ordinary])),all ("tidy",c.tidy) (by simp [Case.ordinary])⟩

end Short
