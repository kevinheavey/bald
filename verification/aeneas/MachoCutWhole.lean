import MachoCutPlace

/-! **What `cut` makes of an object, for the Lean linker.** -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoInput (Orderly recordOf sectionOf held rowOf)
open MachoLink.Bald (Held Follow Around PieceOf CutFrom Parts Pairs Renamed Clear names)
open bald_macho_types (Nlist64 RelocationInfo)
open bald_macho_ids (InputSectionId)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What `cut` uses of an object from the parser. -/
structure Sorted (o : MachoObject) : Prop where
  arch : IsArch o.cputype (held o).arch
  sections : ∀ s ∈ o.sections.val, Orderly o.data.val s
  places : o.sym_sect.val.length = o.symbols.val.length
  homes : ∀ (i : Nat) (y : Nlist64) (p : InputSectionId), o.symbols.val[i]? = some y → o.sym_sect.val[i]? = some p → y.n_type.val &&& 0xe0 = 0 → y.n_type.val &&& 0xe = 0xe →
    y.n_sect.val ≠ 0 → UScalar.val p + 1 = y.n_sect.val

omit [Calls σ] in
theorem known_arch {o : MachoObject} (h : ∃ arch, MachoLink.Read.archOf o.cputype.bv.toNat o.cpusubtype.bv.toNat = some arch) : IsArch o.cputype (held o).arch := by
  obtain ⟨arch,known⟩ := h
  have same_ : (held o).arch = arch := by
    show (MachoLink.Read.archOf o.cputype.bv.toNat o.cpusubtype.bv.toNat).getD .arm64 = arch
    rw [known]; rfl
  rw [same_]
  have which {c : Std.I32} (e : o.cputype.bv.toNat = c.bv.toNat) : o.cputype = c := (IScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq e)
  unfold MachoLink.Read.archOf at known
  split at known
  · rename_i e _
    cases known
    exact .inl ⟨which (e.trans (by unfold bald_macho_types.CPU_TYPE_X86_64; rfl)),rfl⟩
  all_goals try (rename_i e _; cases known; exact .inr ⟨which (e.trans (by unfold bald_macho_types.CPU_TYPE_ARM64; rfl)),by decide⟩)
  cases known

omit [Calls σ] in
/-- An object from the parser has all that. -/
theorem sorted {o : MachoObject} (ready : MachoInput.Ready o) : Sorted o := by
  refine ⟨known_arch ready.arch,ready.sections,ready.places.length_eq.symm,fun i y p hy hp _ _ nz => ?_⟩
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  obtain ⟨lt',rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have := List.forall₂_iff_get.mp ready.places |>.2 i lt lt'
  simp only [List.get_eq_getElem] at this
  omega

/-- Section `k` may be cut where `cuts` says so. -/
def Allowed (cuts : List (alloc.vec.Vec Std.U64)) (k c : Nat) : Prop := ∃ cs, cuts[k]? = some cs ∧ ∃ x ∈ cs.val, x.val = c

theorem order_all {cuts : alloc.vec.Vec (alloc.vec.Vec Std.U64)} {im back} (h : cut_loop0 ⟨cuts.slice,0⟩ (fun im => im) = ok (im,back)) :
    Every (fun _ a b => Ordered a.val b.val) cuts.val (back im).slice.val := by
  unfold cut_loop0 at h
  refine loop_ok (Inv := fun x => ∃ k, Walked (fun _ a b => Ordered a.val b.val) cuts.slice k x.1 x.2) (left := fun x => cuts.val.length - x.1.i)
    (Post := fun x => Every (fun _ a b => Ordered a.val b.val) cuts.val (x.2 x.1).slice.val) ?goes ?stops _ _ ⟨0,.start _ _⟩ h
  case stops =>
    rintro ⟨it,back⟩ ⟨im',back'⟩ ⟨k,walked⟩ run
    try dsimp only at walked run ⊢
    unfold cut_loop0.body at run
    three run with o1 it3 put_ step1
    rcases walked.next step1 with ⟨rfl,_,all⟩ | ⟨p,rfl,hp,_,more⟩
    · cases same run; exact all
    · exfalso
      try dsimp only at run
      peel run with c1 e1
      cases same run
  case goes =>
    rintro ⟨it,back⟩ ⟨it',back'⟩ ⟨k,walked⟩ run
    try dsimp only at walked run ⊢
    unfold cut_loop0.body at run
    three run with o1 it3 put_ step1
    rcases walked.next step1 with ⟨rfl,_,_⟩ | ⟨p,rfl,hp,next_,more⟩
    · cases same run
    try dsimp only at run
    peel run with c1 e1
    cases same run
    have lt : k < cuts.val.length := (List.getElem?_eq_some_iff.mp hp).1
    exact ⟨⟨k+1,more c1 (order_ok e1)⟩,by rw [next_,walked.place]; omega⟩

/-- A section that has got other relocations. -/
def Turned (R : RelocationInfo → RelocationInfo → Prop) (s s1 : MachoSection) : Prop :=
  ∃ w, s1 = { s with relocs := w } ∧ Every (fun _ => R) s.relocs.val w.val

theorem Sound.same {d : List Std.U8} {old old1 : List MachoSection} {pieces} (sound : Sound old pieces) (h : old1.map (sectionOf d) = old.map (sectionOf d)) : Sound old1 pieces := by
  have find_ {k : Nat} {s1 : MachoSection} (h1 : old1[k]? = some s1) : ∃ s, old[k]? = some s ∧ s1.addr.val = s.addr.val ∧ s1.size.val = s.size.val := by
    have := congrArg (·[k]?) h
    simp only [List.getElem?_map,h1,Option.map_some] at this
    obtain ⟨s,hs,e⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨s,hs,(congrArg MachoLink.Section.address e).symm,(congrArg MachoLink.Section.size e).symm⟩
  refine ⟨?_,sound.full,fun k s1 v h1 hv => ?_,fun k s1 v h1 hv several => ?_,sound.small⟩
  · have := congrArg List.length h
    simp only [List.length_map] at this
    rw [sound.long,this]
  · obtain ⟨s,hs,_,size⟩ := find_ h1
    rw [size]; exact sound.follow k s v hs hv
  · obtain ⟨s,hs,address,size⟩ := find_ h1
    rw [address,size]; exact sound.room k s v hs hv several

/-- All sections with new relocations. -/
theorem turn_ok {cputype : Std.I32} {H : Held} (is : IsArch cputype H.arch) {d : Slice Std.U8} {old old' : alloc.vec.Vec MachoSection} {pieces : alloc.vec.Vec (alloc.vec.Vec Cell)}
    (sound : Sound old.val pieces.val) (sections : H.sections = old.val.map (sectionOf d.val)) (good : ∀ s ∈ old.val, Orderly d.val s) {flags : alloc.vec.Vec Bool}
    (plain_ : ∀ (i : Nat) (s : MachoSection) flag, old.val[i]? = some s → flags.val[i]? = some flag → flag = false → ∀ r ∈ s.relocs.val, names H.arch (recordOf r) = false)
    {near near' : alloc.vec.Vec Std.Usize} {n : Std.Usize} (n_ : n.val = old.val.length) (h : cut_loop1 ⟨0#usize,n⟩ d cputype old flags pieces near = ok (old',near')) :
    old'.val.length = old.val.length ∧ ∀ (i : Nat) s, old.val[i]? = some s → ∃ s1, old'.val[i]? = some s1 ∧ Turned (Retargeted H pieces.val d.val s 0) s s1 := by
  unfold cut_loop1 at h
  have last := loop_ok (Inv := fun x => x.1.end = n ∧ x.2.1.val.length = old.val.length ∧ (∀ (i : Nat) s, i < x.1.start.val → old.val[i]? = some s → ∃ s1, x.2.1.val[i]? = some s1 ∧ Turned (Retargeted H pieces.val d.val s 0) s s1) ∧
      ∀ i, x.1.start.val ≤ i → x.2.1.val[i]? = old.val[i]?) (left := fun x => n.val - x.1.start.val)
    (Post := fun x => x.1.val.length = old.val.length ∧ ∀ (i : Nat) s, old.val[i]? = some s → ∃ s1, x.1.val[i]? = some s1 ∧ Turned (Retargeted H pieces.val d.val s 0) s s1) ?goes ?stops _ _
    ⟨rfl,rfl,fun _ _ lt => by simp at lt,fun _ _ => rfl⟩ h
  · exact last
  case stops =>
    rintro ⟨it,o1,near⟩ ⟨o2,near2⟩ ⟨stop,long,first,rest⟩ run
    try dsimp only at stop long first rest run ⊢
    unfold cut_loop1.body at run
    two run with o it1 step
    rcases range_ok step with ⟨rfl,past⟩ | ⟨rfl,_⟩
    · cases same run
      exact ⟨long,fun i s hs => first i s (by have := (List.getElem?_eq_some_iff.mp hs).1; rw [stop] at past; omega) hs⟩
    · exfalso
      try dsimp only at run
      peel run with b e1
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · two run with a1 a2 e2
        two run with a3 a4 e3
        peel run with a5 e4
        two run with a6 a7 e5
        two run with a8 a9 e6
        two run with a10 a11 e7
        two run with a12 a13 e8
        cases same run
      · cases same run
  case goes =>
    rintro ⟨it,o1,near⟩ ⟨it',o2,near2⟩ ⟨stop,long,first,rest⟩ run
    try dsimp only at stop long first rest run ⊢
    unfold cut_loop1.body at run
    two run with o it1 step
    rcases range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,stop1,start1⟩
    · cases same run
    rw [stop,n_] at lt
    have ⟨s,hs⟩ : ∃ s, old.val[it.start.val]? = some s := ⟨_,List.getElem?_eq_getElem lt⟩
    have now := rest it.start.val (Nat.le_refl _)
    rw [hs] at now
    -- One more section is done.
    have more {o3 : List MachoSection} {s1} (o3_ : o3 = o1.val.set it.start.val s1) (one : Turned (Retargeted H pieces.val d.val s 0) s s1) :
        o3.length = old.val.length ∧ (∀ (i : Nat) s, i < it1.start.val → old.val[i]? = some s → ∃ s1, o3[i]? = some s1 ∧ Turned (Retargeted H pieces.val d.val s 0) s s1) ∧
          ∀ i, it1.start.val ≤ i → o3[i]? = old.val[i]? := by
      subst o3_
      refine ⟨by simp [long],fun i t lt1 ht => ?_,fun i le => ?_⟩
      · by_cases e : it.start.val = i
        · subst e
          rw [hs] at ht; cases ht
          exact ⟨s1,List.getElem?_set_self (by omega),one⟩
        · rw [List.getElem?_set_ne e]
          exact first i t (by omega) ht
      · rw [List.getElem?_set_ne (by omega)]
        exact rest i (by omega)
    try dsimp only at run
    peel run with b e1
    have e1 := entry_vec e1
    rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
    · two run with a1 a2 e2
      obtain ⟨here,put_⟩ := opened_vec e2
      rw [now] at here; cases here
      two run with relocs v e3
      have relocs_ : relocs = s.relocs := by
        unfold core.mem.take at e3
        first
        | (peel e3 with z e4
           cases same e3; rfl)
        | (cases same e3; rfl)
      subst relocs_
      peel run with holder e4
      have e4 := entry_vec e4
      have o1_ := put_ { s with relocs := v }
      have inside : it.start.val < o1.val.length := by omega
      rw [o1_,List.getElem?_set_self inside] at e4
      cases e4
      two run with s3 back3 e5
      cases same e5
      two run with s4 back4 e6
      cases same e6
      two run with s5 s6 e7
      two run with ms2 back5 e8
      obtain ⟨here2,put2⟩ := opened_vec e8
      rw [o1_,List.getElem?_set_self inside] at here2
      cases here2
      cases same run
      have mine := good s (List.mem_of_getElem? hs)
      -- The sections as `retarget` sees them.
      have view : (a2 { s with relocs := v }).val.map (sectionOf d.val) = old.val.map (sectionOf d.val) := by
        apply List.ext_getElem?
        intro i
        rw [o1_,List.getElem?_map,List.getElem?_map]
        by_cases e : it.start.val = i
        · subst e
          rw [List.getElem?_set_self inside,hs]; rfl
        · rw [List.getElem?_set_ne e]
          by_cases lt : i < it.start.val
          · cases ht : old.val[i]? with
            | none =>
              have : o1.val[i]? = none := by
                rw [List.getElem?_eq_none_iff] at ht ⊢; omega
              rw [this]
            | some t =>
              obtain ⟨t1,ht1,w,rfl,_⟩ := first i t lt ht
              rw [ht1]; rfl
          · rw [rest i (by omega)]
      rw [deref_is,deref_is] at e7
      have every := retarget_ok is (old := (a2 { s with relocs := v }).slice) (pieces := pieces.slice) (sound.same view) (sections.trans view.symm) (holder := { s with relocs := v }) mine.inside mine.low e7
      refine ⟨⟨stop1.trans stop,more (s1 := { s with relocs := ⟨s6⟩ }) ?_ ⟨⟨s6⟩,rfl,every.long,fun i r r1 a b => every.each i r r1 a b⟩⟩,by omega⟩
      rw [put2,o1_,List.set_set]
    · cases same run
      have no : b = false := by simpa using no
      refine ⟨⟨stop1.trans stop,?_⟩,by omega⟩
      have none_ := plain_ _ s b hs e1 no
      refine more (s1 := s) ?_ ⟨s.relocs,rfl,rfl,fun i r r1 a b => ?_⟩
      · obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp now
        rw [← e]; exact (List.set_getElem_self lt).symm
      · rw [a] at b; cases b
        have none_ := none_ r (List.mem_of_getElem? a)
        exact ⟨rfl,rfl,fun _ => rfl,fun yes => by rw [none_] at yes; cases yes⟩

theorem Numbered.sound {old cuts pieces count} (at_ : Numbered old cuts old.length pieces count) : Sound old pieces := by
  have one {k : Nat} {s : MachoSection} {v} (hs : old[k]? = some s) (hv : pieces[k]? = some v) := at_.each k s v (List.getElem?_eq_some_iff.mp hs).1 hs hv
  refine ⟨at_.long,fun v m => ?_,fun k s v hs hv => ?_,fun k s v hs hv several => ?_,fun v m q mq => ?_⟩
  · obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,_,_,p⟩ := one (List.getElem?_eq_getElem (by rw [← at_.long]; exact lt)) (List.getElem?_eq_getElem lt)
    exact p.some_
  · obtain ⟨_,_,_,p⟩ := one hs hv
    exact p.follow
  · obtain ⟨_,_,_,p⟩ := one hs hv
    exact (p.several several).2
  · have : q.2.2.val ∈ (pieces.flatMap (·.val)).map (·.2.2.val) := List.mem_map_of_mem (List.mem_flatMap.mpr ⟨v,m,mq⟩)
    rw [at_.numbers,List.mem_range] at this
    have := at_.small
    omega

theorem Ordered.none {before after : List Std.U64} (h : Ordered before after) (empty : before = []) : after.length ≤ 1 := by
  subst empty
  match e : after with
  | [] => simp
  | [_] => simp
  | a :: b :: l =>
    have ha := h.from_ a (by simp)
    have hb := h.from_ b (by simp)
    have := (List.pairwise_cons.mp h.up).1 b (by simp)
    simp only [List.not_mem_nil,or_false] at ha hb
    subst ha hb
    exact absurd this (Nat.lt_irrefl _)

theorem every_pairs {α β : Type} {R : α → α → Prop} {S : β → β → Prop} {f : α → β} (join : ∀ a b, R a b → S (f a) (f b)) : ∀ {s t : List α}, t.length = s.length →
    (∀ (i : Nat) x y, s[i]? = some x → t[i]? = some y → R x y) → Pairs S (s.map f) (t.map f)
  | [], [], _, _ => .nil
  | a :: s, b :: t, long, each => .cons (join a b (each 0 a b rfl rfl)) (every_pairs join (by simpa using long) fun i x y hx hy => each (i+1) x y (by simpa using hx) (by simpa using hy))
  | [], _ :: _, long, _ => by simp at long
  | _ :: _, [], long, _ => by simp at long

theorem contents_size {d : List Std.U8} {s : MachoSection} (good : Orderly d s) : (MachoInput.contents d s).size ≤ s.size.val := by
  unfold MachoInput.contents
  cases e : s.extras.bind (·.rewritten) with
  | some w => have := (good.own w e).2; simp [LinkBytes.bytes]; omega
  | none =>
    dsimp only
    split
    · simp
    · simp [LinkBytes.bytes,Stub.field]

theorem whole_of {d : List Std.U8} {s : MachoSection} (good : Orderly d s) : PieceOf (sectionOf d s) (sectionOf d s) 0 s.size.val := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,Nat.dvd_refl _,fun no => absurd rfl no⟩
  show MachoInput.contents d s = if MachoLink.Read.zeroFilled s.flags.val then .empty else (MachoInput.contents d s).extract 0 s.size.val
  cases z : MachoLink.Read.zeroFilled s.flags.val with
  | true =>
    unfold MachoInput.contents
    cases e : s.extras.bind (·.rewritten) with
    | some w => rw [(good.own w e).1] at z; cases z
    | none => simp [z]
  | false =>
    have := contents_size good
    simp only [Bool.false_eq_true,ite_false]
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    symm
    apply Array.extract_eq_self_of_le
    exact this

omit [Calls σ] in
/-- **The statement from what the steps of `cut` give.** -/
theorem assembled {o : MachoObject} (ready : Sorted o) {cuts cuts1 cuts2 : List (alloc.vec.Vec Std.U64)} (less : Shrunk cuts cuts1) (safe : ∀ s ∈ o.sections.val, ∀ i, Safe (held o).arch s.relocs.val cuts1 i)
    (ordered : Every (fun _ a b => Ordered a.val b.val) cuts1 cuts2) {pieces : List (alloc.vec.Vec Cell)} {count : Nat} (numbered : Numbered o.sections.val cuts2 o.sections.val.length pieces count)
    {old1 : List MachoSection} (turned : ∀ (i : Nat) s, o.sections.val[i]? = some s → ∃ s1, old1[i]? = some s1 ∧ Turned (Retargeted (held o) pieces o.data.val s 0) s s1)
    {new : alloc.vec.Vec MachoSection} (count_ : new.val.length = count) (built : ∀ (k : Nat) s v, old1[k]? = some s → pieces[k]? = some v → Built o.data.val s v.val new.val)
    {places : alloc.vec.Vec InputSectionId} (placed : Every (Placed o.symbols.val old1 pieces) o.sym_sect.val places.val)
    (low : ∀ (k : Nat) (s : MachoSection) cs, o.sections.val[k]? = some s → cuts2[k]? = some cs → ∀ c ∈ cs.val, c.val ≤ s.size.val) :
    CutFrom (held o) (Allowed cuts) ⟨held { o with sections := new, sym_sect := places },plain pieces,places.val.map (UScalar.val ·)⟩ := by
  have sound := numbered.sound
  -- An entry of the plain lists comes from Bald's.
  have piece {k : Nat} {ps} (h : (plain pieces)[k]? = some ps) : ∃ v, pieces[k]? = some v ∧ ps = v.val.map cell := by
    unfold plain at h
    rw [List.getElem?_map] at h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨v,hv,rfl⟩
  have section_ {k : Nat} {t} (h : (held o).sections[k]? = some t) : ∃ s, o.sections.val[k]? = some s ∧ t = sectionOf o.data.val s := by
    have h : (o.sections.val.map (sectionOf o.data.val))[k]? = some t := h
    rw [List.getElem?_map] at h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨s,hs,rfl⟩
  have record {k : Nat} {rs} (h : (held o).records[k]? = some rs) : ∃ s, o.sections.val[k]? = some s ∧ rs = s.relocs.val.map recordOf := by
    have h : (o.sections.val.map fun s => s.relocs.val.map recordOf)[k]? = some rs := h
    rw [List.getElem?_map] at h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨s,hs,rfl⟩
  have here {k : Nat} {s} (hs : o.sections.val[k]? = some s) {v} (hv : pieces[k]? = some v) := numbered.each k s v (List.getElem?_eq_some_iff.mp hs).1 hs hv
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show (plain pieces).length = (o.sections.val.map _).length
    rw [plain,List.length_map,List.length_map,numbered.long]
  · show (plain pieces).flatten.map (·.2.2) = List.range (new.val.map _).length
    rw [List.length_map,count_,← numbered.numbers]
    unfold plain
    rw [← List.flatMap_def,List.map_flatMap,List.map_flatMap]
    congr 1
    funext v
    rw [List.map_map]; rfl
  · show (new.val.map _).length = (new.val.map _).length
    rw [List.length_map,List.length_map]
  · intro k t ps ht hp
    obtain ⟨s,hs,rfl⟩ := section_ ht
    obtain ⟨v,hv,rfl⟩ := piece hp
    exact ⟨by simpa using sound.full v (List.mem_of_getElem? hv),sound.follow k s v hs hv⟩
  · intro k ps hp q m nz
    obtain ⟨v,hv,rfl⟩ := piece hp
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,hs⟩ : ∃ s, o.sections.val[k]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← numbered.long]; exact (List.getElem?_eq_some_iff.mp hv).1)⟩
    obtain ⟨cs,_,hc,p⟩ := here hs hv
    have mem : x.1 ∈ cs.val := (p.cuts x mx).resolve_left fun e => nz (by show x.1.val = 0; rw [e]; rfl)
    have lt : k < cuts1.length := by rw [← ordered.long]; exact (List.getElem?_eq_some_iff.mp hc).1
    have h1 := List.getElem?_eq_getElem lt
    have mem := ((ordered.each k _ _ h1 hc).from_ _ mem).resolve_left fun e => nz (by show x.1.val = 0; rw [e]; rfl)
    rcases less.2 k _ h1 with e | e
    · exact ⟨_,e,x.1,mem,rfl⟩
    · rw [e] at mem; cases mem
  · intro k t ps ht hp q m
    obtain ⟨s,hs,rfl⟩ := section_ ht
    obtain ⟨v,hv,rfl⟩ := piece hp
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    obtain ⟨s1,hs1,w,rfl,_⟩ := turned k s hs
    have b := built k _ v hs1 hv
    show ∃ p, (new.val.map (sectionOf o.data.val))[x.2.2.val]? = some p ∧ _
    rw [List.getElem?_map]
    by_cases one : v.val.length = 1
    · obtain ⟨y,e⟩ := List.length_eq_one_iff.mp one
      rw [e,List.mem_singleton] at mx
      subst mx
      rw [b.whole x e]
      refine ⟨_,rfl,?_⟩
      have f := sound.follow k s v hs hv
      rw [e] at f
      obtain ⟨f1,_,f2⟩ := f
      have := whole_of (ready.sections s (List.mem_of_getElem? hs))
      show PieceOf (sectionOf o.data.val s) (sectionOf o.data.val s) x.1.val x.2.1.val
      rw [show x.1.val = 0 from f1,show x.2.1.val = s.size.val from f2]
      exact this
    · obtain ⟨p,hp,both,_⟩ := b.cut one x mx
      rw [hp]
      exact ⟨_,rfl,both⟩
  · intro k t rs ps ht hr hp
    obtain ⟨s,hs,rfl⟩ := section_ ht
    obtain ⟨s',hs',rfl⟩ := record hr
    rw [hs] at hs'; cases hs'
    obtain ⟨v,hv,rfl⟩ := piece hp
    obtain ⟨s1,hs1,w,rfl,every⟩ := turned k s hs
    have b := built k _ v hs1 hv
    refine ⟨w.val.map recordOf,every_pairs (fun _ _ h => h.2) every.long every.each,fun q m => ?_⟩
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    show (new.val.map fun s => s.relocs.val.map recordOf)[x.2.2.val]? = _
    rw [List.getElem?_map,List.length_map]
    by_cases one : v.val.length = 1
    · obtain ⟨y,e⟩ := List.length_eq_one_iff.mp one
      rw [ite_eq_left one]
      rw [e,List.mem_singleton] at mx
      subst mx
      rw [b.whole x e]; rfl
    · obtain ⟨p,hp,_,given⟩ := b.cut one x mx
      rw [ite_eq_right one,hp]
      show some (p.relocs.val.map recordOf) = _
      rw [given]; rfl
  · intro k rs hr before r after split named nz ps hp several
    obtain ⟨s,hs,rfl⟩ := record hr
    obtain ⟨v,hv,rfl⟩ := piece hp
    rw [List.length_map] at several
    have lt := (List.getElem?_eq_some_iff.mp hv).1
    rw [numbered.long] at lt
    obtain ⟨cs,_,hc,p⟩ := here (List.getElem?_eq_getElem lt) hv
    have two_ := (p.several several).1
    have lt1 : r.number-1 < cuts1.length := by rw [← ordered.long]; exact (List.getElem?_eq_some_iff.mp hc).1
    have h1 := List.getElem?_eq_getElem lt1
    have full : (cuts1[r.number-1]).val ≠ [] := fun e => by have := (ordered.each _ _ _ h1 hc).none e; omega
    -- The relocation at that place.
    have at_ : (s.relocs.val.map recordOf)[before.length]? = some r := by rw [split]; simp
    rw [List.getElem?_map] at at_
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp at_
    have clear := safe s (List.mem_of_getElem? hs) before.length x hx named nz _ h1 full
    have prior_ : prior s.relocs.val before.length = before.getLast? := by
      unfold prior
      rw [List.getLast?_eq_getElem?]
      split
      · rename_i e
        rw [List.length_eq_zero_iff.mp e]; rfl
      · rename_i no
        have := congrArg (·[before.length-1]?) split
        simp only [List.getElem?_map] at this
        rw [this,List.getElem?_append_left (by omega)]
    rwa [prior_] at clear
  · refine ⟨?_,fun i r n hr stab kind sect hn ps t hp ht => ?_⟩
    · show (places.val.map _).length = (o.symbols.val.map _).length
      rw [List.length_map,List.length_map,placed.long,ready.places]
    have hr : (o.symbols.val.map (rowOf _))[i]? = some r := hr
    rw [List.getElem?_map] at hr
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hr
    have hn : (places.val.map (UScalar.val ·))[i]? = some n := hn
    rw [List.getElem?_map] at hn
    obtain ⟨p',hp',rfl⟩ := Option.map_eq_some_iff.mp hn
    have lt : i < o.sym_sect.val.length := by rw [ready.places]; exact (List.getElem?_eq_some_iff.mp hy).1
    have h0 := List.getElem?_eq_getElem lt
    have stab : y.n_type.val &&& 0xe0 = 0 := by simpa [MachoLink.Read.Row.stab,rowOf] using stab
    have kind : y.n_type.val &&& 0xe = 0xe := kind
    have sect : y.n_sect.val ≠ 0 := sect
    have home := ready.homes i y _ hy h0 stab kind sect
    have number : UScalar.val o.sym_sect.val[i] = y.n_sect.val - 1 := by omega
    obtain ⟨v,hv,rfl⟩ := piece hp
    obtain ⟨s,hs,rfl⟩ := section_ ht
    have hv : pieces[y.n_sect.val-1]? = some v := hv
    have hs : o.sections.val[y.n_sect.val-1]? = some s := hs
    obtain ⟨s1,hs1,w,rfl,_⟩ := turned _ s hs
    rw [← number] at hv hs1
    exact placed.each i _ _ h0 hp' y hy stab kind v { s with relocs := w } hv hs1
  · intro k t ps ht hp zero
    obtain ⟨s,hs,rfl⟩ := section_ ht
    obtain ⟨v,hv,rfl⟩ := piece hp
    obtain ⟨cs,_,hc,p⟩ := here hs hv
    rw [List.length_map]
    refine Classical.byContradiction fun no => ?_
    have two := (p.several no).1
    have lt : k < cuts1.length := by rw [← ordered.long]; exact (List.getElem?_eq_some_iff.mp hc).1
    have up := List.pairwise_iff_getElem.mp (ordered.each k _ _ (List.getElem?_eq_getElem lt) hc).up 0 1 (by omega) (by omega) (by decide)
    have := low k s cs hs hc _ (List.getElem_mem (by omega : 1 < cs.val.length))
    have zero : s.size.val = 0 := zero
    omega

omit [Calls σ] in
/-- An object whose sections stay whole. -/
theorem uncut {o : MachoObject} (ready : Sorted o) (allowed) : ∃ x : Parts, x.held = held o ∧ x.home = o.sym_sect.val.map (UScalar.val ·) ∧ CutFrom (held o) allowed x := by
  let one (k : Nat) (s : MachoSection) : List MachoLink.Bald.Piece := [(0,s.size.val,k)]
  refine ⟨⟨held o,o.sections.val.mapIdx one,o.sym_sect.val.map (UScalar.val ·)⟩,rfl,rfl,?_⟩
  have section_ {k : Nat} {t} (h : (held o).sections[k]? = some t) : ∃ s, o.sections.val[k]? = some s ∧ t = sectionOf o.data.val s := by
    have h : (o.sections.val.map (sectionOf o.data.val))[k]? = some t := h
    rw [List.getElem?_map] at h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨s,hs,rfl⟩
  have piece {k : Nat} {ps} (h : (o.sections.val.mapIdx one)[k]? = some ps) : ∃ s, o.sections.val[k]? = some s ∧ ps = [(0,s.size.val,k)] := by
    rw [List.getElem?_mapIdx] at h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨s,hs,rfl⟩
  have numbers : ∀ (l : List MachoSection) (f : Nat → Nat), ((l.mapIdx fun i s => ([(0,s.size.val,f i)] : List MachoLink.Bald.Piece)).flatten.map (·.2.2)) = (List.range l.length).map f := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s l ih =>
      intro f
      rw [List.mapIdx_cons,List.flatten_cons,List.map_append,ih fun i => f (i+1),List.length_cons,List.range_succ_eq_map]
      simp [Function.comp_def]
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show (o.sections.val.mapIdx one).length = (o.sections.val.map _).length
    simp
  · show ((o.sections.val.mapIdx one).flatten.map (·.2.2)) = List.range (o.sections.val.map _).length
    exact (numbers _ fun i => i).trans (by simp)
  · show (o.sections.val.map _).length = (o.sections.val.map _).length
    simp
  · intro k t ps ht hp
    obtain ⟨s,hs,rfl⟩ := section_ ht
    obtain ⟨s1,hs1,rfl⟩ := piece hp
    rw [hs] at hs1; cases hs1
    exact ⟨by simp,rfl,Nat.zero_le _,rfl⟩
  · intro k ps hp q m nz
    obtain ⟨s1,_,rfl⟩ := piece hp
    rw [List.mem_singleton.mp m] at nz
    exact absurd rfl nz
  · intro k t ps ht hp q m
    obtain ⟨s,hs,rfl⟩ := section_ ht
    obtain ⟨s1,hs1,rfl⟩ := piece hp
    rw [hs] at hs1; cases hs1
    rw [List.mem_singleton.mp m]
    exact ⟨_,ht,whole_of (ready.sections s (List.mem_of_getElem? hs))⟩
  · intro k t rs ps ht hr hp
    obtain ⟨s1,hs1,rfl⟩ := piece hp
    refine ⟨rs,?_,fun q m => by rw [List.mem_singleton.mp m]; exact hr⟩
    have same_ : ∀ (l : List MachoLink.Reloc.Record), (∀ r ∈ l, Renamed (held o) (o.sections.val.mapIdx one) t r r) → Pairs (Renamed (held o) (o.sections.val.mapIdx one) t) l l := by
      intro l
      induction l with
      | nil => intro _; exact .nil
      | cons r l ih => intro all; exact .cons (all r (by simp)) (ih fun q m => all q (by simp [m]))
    refine same_ rs fun r _ => ⟨rfl,fun _ => rfl,fun _ nz ps t1 hp1 _ => ?_⟩
    obtain ⟨s2,_,rfl⟩ := piece hp1
    exact ⟨nz,⟨_,_,List.mem_singleton.mpr rfl⟩,.inl ⟨_,_,rfl⟩⟩
  · intro k rs _ before r after _ _ _ ps hp several
    obtain ⟨_,_,rfl⟩ := piece hp
    exact absurd rfl several
  · refine ⟨?_,fun i r n hr stab kind sect hn ps t hp ht => ?_⟩
    · show (o.sym_sect.val.map _).length = (o.symbols.val.map _).length
      rw [List.length_map,List.length_map,ready.places]
    have hr : (o.symbols.val.map (rowOf _))[i]? = some r := hr
    rw [List.getElem?_map] at hr
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hr
    have hn : (o.sym_sect.val.map (UScalar.val ·))[i]? = some n := hn
    rw [List.getElem?_map] at hn
    obtain ⟨p,hp0,rfl⟩ := Option.map_eq_some_iff.mp hn
    have stab : y.n_type.val &&& 0xe0 = 0 := by simpa [MachoLink.Read.Row.stab,rowOf] using stab
    have home := ready.homes i y _ hy hp0 stab kind sect
    obtain ⟨s,_,rfl⟩ := piece hp
    have number : UScalar.val p = y.n_sect.val - 1 := by omega
    exact ⟨0,s.size.val,by rw [number]; exact List.mem_singleton.mpr rfl,Nat.zero_le _,.inr (by rw [number]; rfl)⟩
  · intro k t ps _ hp _
    obtain ⟨_,_,rfl⟩ := piece hp
    rfl

omit [Calls σ] in
/-- **What `cut` gives, whatever the cuts are,** is a division of the object into pieces as the Lean linker could make it: the pieces follow each other, have the contents
and the relocations in their range, every relocation still means the same place, and every symbol goes to the piece that has its address. -/
theorem cut_ok {o o' : MachoObject} {old : alloc.vec.Vec MachoSection} {keep : Slice Bool} {cuts : alloc.vec.Vec (alloc.vec.Vec Std.U64)} (ready : MachoInput.Ready { o with sections := old })
    (fits : ∀ (k : Nat) (s : MachoSection) cs, old.val[k]? = some s → cuts.val[k]? = some cs → ∀ c ∈ cs.val, c.val ≤ s.size.val) (h : cut o old keep cuts = ok o') :
    ∃ x : Parts, x.held = held o' ∧ x.home = o'.sym_sect.val.map (UScalar.val ·) ∧ CutFrom (held { o with sections := old }) (Allowed cuts.val) x := by
  have ready := sorted ready
  unfold cut at h
  try dsimp only at h
  peel h with i1 e1
  two h with b i2 e2
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · cases same h; exact uncut ready _
  two h with s2 back1 e3
  cases same e3
  two h with flags s3 e4
  rw [deref_is] at e4
  obtain ⟨less,safe,_,plain_⟩ := protect_ok ready.arch e4
  peel h with i3 e5
  two h with b1 i4 e6
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · cases same h; exact uncut ready _
  two h with it into e7
  cases same e7
  two h with im back2 e8
  have ordered := order_all e8
  peel h with lim e9
  peel h with numbered e10
  cases numbered with
  | none => cases same h; exact uncut ready _
  | some p =>
    obtain ⟨pieces,count⟩ := p
    try dsimp only at h
    rcases tested e10 with ⟨short,e10⟩ | ⟨_,e10⟩
    case inr => cases same e10
    have short : o.data.val.length < 2^32 := by
      have short : o.data.val.length ≤ lim.val := short
      have : lim.val ≤ core.num.U32.MAX.val := by
        rw [← same e9,UScalar.cast_val_eq]
        exact Nat.mod_le _ _
      have top := core.num.U32.MAX.hBounds
      simp only [UScalarTy.numBits] at top
      omega
    rw [deref_is,deref_is] at e10
    have fine : ∀ (i : Nat) (s : MachoSection) (cs : alloc.vec.Vec Std.U64), old.val[i]? = some s → (back2 im).slice.val[i]? = some cs →
        cs.val.Pairwise (fun a b => a.val < b.val) ∧ cs.val.head? = some 0#u64 ∧ ∀ c ∈ cs.val, c.val ≤ s.size.val := by
      intro i s cs hs hc
      have lt : i < s3.val.length := by
        have := (List.getElem?_eq_some_iff.mp hc).1
        have long := ordered.long
        have long : _ = s3.val.length := long
        rw [← long]; exact this
      have o1 := ordered.each i _ cs (List.getElem?_eq_getElem lt) hc
      refine ⟨o1.up,o1.first,fun c m => ?_⟩
      rcases o1.from_ c m with rfl | m
      · simp
      · rcases less.2 i _ (List.getElem?_eq_getElem lt) with e | e
        · exact fits i s _ hs e c m
        · have m : c ∈ (s3.val[i]).val := m
          rw [e] at m; cases m
    have numbered := number_ok (old := old.slice) fine e10
    have sound := numbered.sound
    peel h with near e11
    two h with old1 near1 e12
    obtain ⟨long1,turned⟩ := turn_ok (H := held { o with sections := old }) ready.arch sound rfl ready.sections plain_ rfl e12
    have view : old1.val.map (sectionOf o.data.val) = old.val.map (sectionOf o.data.val) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map,List.getElem?_map]
      cases hs : old.val[i]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hs
        rw [List.getElem?_eq_none (by omega)]
      | some s =>
        obtain ⟨s1,hs1,w,rfl,_⟩ := turned i s hs
        rw [hs1]; rfl
    have sound1 := sound.same view
    peel h with new e13
    rw [deref_is] at e13
    have good1 : ∀ s ∈ old1.val, Orderly o.data.val s := by
      intro s1 m
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
      have hs := List.getElem?_eq_getElem (l := old.val) (i := i) (by omega)
      obtain ⟨s1,hs1,w,e,every⟩ := turned i _ hs
      rw [List.getElem?_eq_getElem lt] at hs1
      cases hs1
      have g := ready.sections _ (List.mem_of_getElem? hs)
      rw [e]
      refine ⟨g.inside,g.own,g.plain,fun r1 m1 => ?_,g.names,g.strings⟩
      obtain ⟨j,jt,rfl⟩ := List.mem_iff_getElem.mp m1
      have jt' : j < (old.val[i]'(by omega)).relocs.val.length := by rw [← every.long]; exact jt
      have := (every.each j _ _ (List.getElem?_eq_getElem jt') (List.getElem?_eq_getElem jt)).1
      rw [this]
      exact g.low _ (List.getElem_mem _)
    obtain ⟨count_,built⟩ := rebuild_ok short sound1 numbered.numbers good1 e13
    two h with s9 back3 e14
    cases same e14
    two h with s10 back4 e15
    cases same e15
    two h with n2 s11 e16
    cases same h
    rw [deref_is,deref_is,deref_is] at e16
    have placed := place_ok (old := old1.val) sound1 (fun k s v x hs hv hx => ?base) ready.places e16
    case base =>
      have f := sound1.follow k s v hs hv
      obtain ⟨t,l,e⟩ : ∃ t l, v.val = t :: l := by
        cases e : v.val with
        | nil => rw [e] at hx; cases hx
        | cons t l => exact ⟨t,l,rfl⟩
      rw [e] at hx f
      cases hx
      have zero : x.1.val = 0 := f.1
      by_cases one : v.val.length = 1
      · have : v.val = [x] := by
          rw [e] at one ⊢
          simp at one
          rw [one]
        exact ⟨s,(built k s v hs hv).whole x this,by omega⟩
      · obtain ⟨p,hp,both,_⟩ := (built k s v hs hv).cut one x (by rw [e]; simp)
        exact ⟨p,hp,both.address⟩
    exact ⟨_,rfl,rfl,assembled ready less safe ordered numbered turned count_ built (places := ⟨s11⟩) placed fun k s cs hs hc => (fine k s cs hs hc).2.2⟩
/-- **An object that Bald reads and cuts.** For every section that both keep, each piece has the Lean linker's fixups in its range. -/
theorem read_cut_ok (pods : MachoInput.Pods σ) {nm : Str} {d : Slice Std.U8} {o o' : MachoObject} {path : String} {f : MachoLink.ObjectFile} (read_ : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (LinkBytes.bytes d.val) = .ok f) (well : f.WellFormed) {none_ : alloc.vec.Vec MachoSection} {keep : Slice Bool} {cuts : alloc.vec.Vec (alloc.vec.Vec Std.U64)}
    (fits : ∀ (k : Nat) (s : MachoSection) cs, o.sections.val[k]? = some s → cuts.val[k]? = some cs → ∀ c ∈ cs.val, c.val ≤ s.size.val)
    (h : cut { o with sections := none_ } o.sections keep cuts = ok o') :
    ∃ x : Parts, x.held = held o' ∧ x.home = o'.sym_sect.val.map (UScalar.val ·) ∧ CutFrom (held o) (Allowed cuts.val) x ∧
      ∀ (k : Nat) p ps, f.sections[k]? = some p → ¬MachoLink.Bald.debug p → x.pieces[k]? = some ps → ∀ q ∈ ps, ∃ rs fs, (held o').records[q.2.2]? = some rs ∧
        MachoLink.Bald.joined (held o').arch (held o').target none (rs.map MachoLink.Bald.raw) = .ok fs ∧
        Pairs (MachoLink.Bald.SameFixup f p x.pieces q.1) fs (p.fixups.toList.filter fun y => q.1 ≤ y.offset && y.offset < q.2.1) := by
  obtain ⟨x,e,home,cut_⟩ := cut_ok (o := { o with sections := none_ }) (MachoInput.parse_ready pods read_ lean) fits h
  refine ⟨x,e,home,cut_,fun k p ps hp used hs q m => ?_⟩
  rw [← e]
  exact MachoLink.Bald.piece_fixups cut_ (MachoInput.parse_ok pods read_ lean) well hp used hs m

#print axioms cut_ok
#print axioms read_cut_ok

end MachoCut
