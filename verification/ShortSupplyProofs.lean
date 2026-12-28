import ShortSourceProofs
import ShortCommonProofs

/-! Both descriptions know the same names of the linker, and the sections of the link are those of the inputs. -/
namespace Short
open SystemLink (InputSymbol Owner Choosing Place Key letters Resolved Atom Contribution Options Fate ObjectFile)
open SystemLink.Meaning
open Relr

variable [Tag]
variable {c : Case} {x : Inputs} {ch : Choosing} {es : List SystemLink.Entered}

omit [Tag] in
theorem layout_purposes : ∀ pie : Bool, (∀ p ∈ purposes, vain pie p.1 = false → ((reserved pie).map (·.1)).contains p.1 = true) ∧
    ∀ m ∈ (reserved pie).map (·.1), ["__GNU_EH_FRAME_HDR","__rel_iplt_start","__rel_iplt_end","__tdata_start"].contains m = true ∨ vain pie m = false ∧ (purposes.find? (ascii ·.1 == ascii m)).isSome = true := by
  -- Compare the linker names directly, converting to character lists only in the specification.
  have lookup (m : String) : (purposes.find? (ascii ·.1 == ascii m)).isSome = true ↔ (purposes.find? (·.1 == m)).isSome = true := by
    simp only [List.find?_isSome,beq_iff_eq]
    exact exists_congr fun _ => and_congr_right fun _ => ⟨ascii_inj,congrArg ascii⟩
  simp only [lookup]
  decide +kernel

omit [Tag] in
theorem not_start (s : String) : (ascii "__start_").isPrefixOf (ascii ("__stop_"++s)) = false := by
  rw [Bool.eq_false_iff]
  intro yes
  obtain ⟨t,e⟩ := List.isPrefixOf_iff_prefix.mp yes
  rw [ascii_append] at e
  have := congrArg (·[4]?) e
  simp [ascii] at this

omit [Tag] in
theorem bound_given {pie : Bool} {p s n : String} (which : p = "__start_" ∨ p = "__stop_") (e : n = p++s) : vain pie n = false := by
  rw [Bool.eq_false_iff]
  intro yes
  unfold vain at yes
  simp only [Bool.and_eq_true,List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at yes
  have third : (ascii n)[2]? = some 115 := by
    rw [e,ascii_append]
    rcases which with rfl | rfl <;> simp [ascii]
  rcases yes.2 with rfl | rfl <;> simp [ascii] at third

omit [Tag] in
/-- The purpose of a name around the sections `s`. -/
theorem purpose_bound {n s : String} {o : Object} {t : Section} (mo : o ∈ x) (mt : t ∈ o.sections) (loaded : t.loaded = true) (name : t.name = ascii s)
    (which : n = "__start_"++s ∨ n = "__stop_"++s) : (purpose x (ascii n)).isSome = true := by
  unfold purpose
  cases found : purposes.find? (ascii ·.1 == ascii n) with
  | some p => rfl
  | none =>
    have there : ((x.any fun o => o.sections.any fun t => t.name == ascii s && t.loaded) = true) :=
      Array.any_eq_true'.mpr ⟨o,mo,Array.any_eq_true'.mpr ⟨t,mt,by rw [name,loaded]; simp⟩⟩
    dsimp only
    rcases which with rfl | rfl
    · rw [ite_eq_left (by rw [ascii_append]; exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)),Option.bind_some]
      dsimp only
      rw [ascii_append,List.drop_left,there]
      rfl
    · rw [ite_eq_right (by rw [not_start]; simp),ite_eq_left (by rw [ascii_append]; exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)),Option.bind_some]
      dsimp only
      rw [ascii_append,List.drop_left,there]
      rfl

/-- **Both know the same names of the linker**, if the inputs use none of the others. -/
theorem supplied_names (like : Like x es) {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} (h : ch.History base needs es) (script : base.offers = #[])
    (numbered : Numbered ch) {o : Options} {sections : Std.HashSet String} (titled : c.titled = true) (size : ch.files.size = x.size)
    (same : ∀ f < x.size, SameObject x[f]! ch.files[f]!) (small : x.size ≤ c.link.source.files.size) (files : ∀ f < x.size, c.link.source.files[f]! = ch.files[f]!)
    (titles : ∀ s : String, sections.contains s = true ↔ ∃ f < ch.files.size, ∃ d ∈ ch.files[f]!.sections, d.alloc = true ∧ Resolved.identifier d.name = true ∧ d.name = s) :
    ∀ f < x.size, ∀ i < x[f]!.symbols.size, x[f]!.symbols[i]!.bind ≠ 0 → ∀ n : String, letters n = x[f]!.symbols[i]!.name → Supplied x o ch sections n := by
  -- What the checker says about a symbol.
  have tested : ∀ f < x.size, ∀ i < x[f]!.symbols.size, x[f]!.symbols[i]!.bind ≠ 0 → ∀ n : String, letters n = x[f]!.symbols[i]!.name →
      (x[f]!.symbols[i]!.place ≠ 0 → Resolved.assignedNames.contains n = false) ∧ ["__GNU_EH_FRAME_HDR","__rel_iplt_start","__rel_iplt_end","__tdata_start"].contains n = false ∧
      ∀ s, SystemLink.Live.Graph.bounds n = some s → c.titles.contains s = true → Resolved.identifier s = true := by
    intro f hf i hi bind n spelt
    have at_ : x[f]!.symbols[i]? = some x[f]!.symbols[i]! := by rw [getElem!_pos x[f]!.symbols i hi]; exact Array.getElem?_eq_getElem hi
    have ne : i ≠ 0 := by rintro rfl; exact bind ((same f hf).first _ at_).1
    obtain ⟨name,binding,_,_,place⟩ := (same f hf).symbols i _ at_ ne
    rw [← files f hf] at name binding place
    have lt : f < c.link.source.files.size := Nat.lt_of_lt_of_le hf small
    have li : i < c.link.source.files[f]!.symbols.size := by rw [files f hf,(same f hf).count]; exact hi
    have mine := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp titled c.link.source.files[f]! (by rw [getElem!_pos _ f lt]; exact Array.getElem_mem lt))
      c.link.source.files[f]!.symbols[i]! (by rw [getElem!_pos c.link.source.files[f]!.symbols i li]; exact Array.getElem_mem li)
    have called : c.link.source.files[f]!.symbols[i]!.name = n := letters_eq.mp (name.trans spelt.symm)
    rw [called] at mine
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at mine
    obtain ⟨⟨a,b⟩,d⟩ := mine.2.resolve_left (by rw [binding]; exact bind)
    refine ⟨fun some_ => ?_,by simpa using b,fun s bound there => ?_⟩
    · have : c.link.source.files[f]!.symbols[i]!.location ≠ .undefined := by
        rcases place with ⟨_,z,_⟩ | ⟨l,_⟩ | ⟨l,_⟩ | ⟨l,_⟩
        · exact absurd z some_
        · rw [l]; simp
        · rw [l]; simp
        · rw [l]; simp
      rw [Bool.not_eq_true',Bool.and_eq_false_iff] at a
      exact a.resolve_left (by simpa using this)
    · rw [bound,Option.all_some,there] at d
      simpa using d
  intro f hf i hi bind n spelt
  obtain ⟨_,other,bounds⟩ := tested f hf i hi bind n spelt
  refine ⟨?_,?_,fun l s own => ?_⟩
  · intro _
    unfold allotted
    rw [show letters n = ascii n from rfl]
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · intro ⟨some_,fine⟩
      obtain ⟨p,is⟩ := Option.isSome_iff_exists.mp some_
      unfold purpose at is
      cases found : purposes.find? (ascii ·.1 == ascii n) with
      | some q =>
        have named : q.1 = n := ascii_inj (by simpa using List.find?_some found)
        exact .inl (.inl (named ▸ (layout_purposes _).1 q (List.mem_of_find?_eq_some found) (by rw [named]; exact fine)))
      | none =>
        rw [found] at is
        dsimp only at is
        -- A loaded section of the inputs has the name.
        have listed : ∀ {s : String}, (x.any fun o => o.sections.any fun t => t.name == ascii s && t.loaded) = true → SystemLink.Live.Graph.bounds n = some s →
            sections.contains s = true := by
          intro s there bound
          obtain ⟨o,mo,there⟩ := Array.any_eq_true'.mp there
          obtain ⟨t,mt,there⟩ := Array.any_eq_true'.mp there
          simp only [Bool.and_eq_true,beq_iff_eq] at there
          obtain ⟨p,lp,rfl⟩ := Array.getElem_of_mem mo
          obtain ⟨m,lm,rfl⟩ := Array.getElem_of_mem mt
          have ob := same p lp
          rw [getElem!_pos x p lp] at ob
          have row := ob.sections.2 m _ (Array.getElem?_eq_getElem lm)
          have lm' : m < ch.files[p]!.sections.size := by rw [ob.sections.1]; exact lm
          have md : ch.files[p]!.sections[m]! ∈ ch.files[p]!.sections := by rw [getElem!_pos ch.files[p]!.sections m lm']; exact Array.getElem_mem lm'
          have name : ch.files[p]!.sections[m]!.name = s := ascii_inj (row.name.trans there.1)
          have alloc := row.loaded.trans there.2
          refine (titles s).mpr ⟨p,by rw [size]; exact lp,_,md,alloc,?_,name⟩
          rw [name]
          refine bounds s bound ?_
          unfold Case.titles
          rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
          refine List.mem_flatMap.mpr ⟨c.link.source.files[p]!,?_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (by rw [files p lp]; exact md),alloc⟩,name⟩⟩
          rw [getElem!_pos c.link.source.files p (Nat.lt_of_lt_of_le lp small)]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
        by_cases one : (ascii "__start_").isPrefixOf (ascii n) = true
        · obtain ⟨s,rfl⟩ := split_name one
          rw [ite_eq_left one,Option.bind_some] at is
          dsimp only at is
          rw [ascii_append,List.drop_left] at is
          split at is
          · rename_i there
            obtain ⟨t,e,text⟩ := dropped_start s
            refine .inl (.inr ?_)
            rw [e,Option.any_some,text]
            exact listed there (bounds_start s)
          · cases is
        · rw [ite_eq_right one] at is
          by_cases two : (ascii "__stop_").isPrefixOf (ascii n) = true
          · obtain ⟨s,rfl⟩ := split_name two
            rw [ite_eq_left two,Option.bind_some] at is
            dsimp only at is
            rw [ascii_append,List.drop_left] at is
            split at is
            · rename_i there
              obtain ⟨t,e,text⟩ := dropped_stop s
              refine .inr ?_
              rw [e,Option.any_some,text]
              exact listed there (bounds_stop s)
            · cases is
          · rw [ite_eq_right two] at is
            cases is
    · have back : ∀ {p s : String}, (p = "__start_" ∨ p = "__stop_") → n = p++s → sections.contains s = true → (purpose x (ascii n)).isSome = true := by
        intro p s which e there
        obtain ⟨q,lq,d,md,alloc,_,name⟩ := (titles s).mp there
        rw [size] at lq
        obtain ⟨m,lm,rfl⟩ := Array.getElem_of_mem md
        have ob := same q lq
        have lm' : m < x[q]!.sections.size := by rw [← ob.sections.1]; exact lm
        have row := ob.sections.2 m _ (Array.getElem?_eq_getElem lm')
        rw [getElem!_pos ch.files[q]!.sections m lm] at row
        refine purpose_bound (o := x[q]!) (by rw [getElem!_pos x q lq]; exact Array.getElem_mem lq) (Array.getElem_mem lm') (row.loaded.symm.trans alloc)
          (row.name.symm.trans (by rw [name]; rfl)) ?_
        rcases which with rfl | rfl
        · exact .inl e
        · exact .inr e
      rintro ((layout | start) | stop)
      · rcases (layout_purposes _).2 n (List.contains_iff_mem.mp layout) with no | ⟨fine,yes⟩
        · rw [no] at other; cases other
        · obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp yes
          unfold purpose
          rw [found]
          exact ⟨rfl,fine⟩
      · obtain ⟨t,e,there⟩ := any_some start
        have e := String.eq_append_of_dropPrefix?_string_eq_some e
        exact ⟨back (.inl rfl) e there,bound_given (.inl rfl) e⟩
      · obtain ⟨t,e,there⟩ := any_some stop
        have e := String.eq_append_of_dropPrefix?_string_eq_some e
        exact ⟨back (.inr rfl) e there,bound_given (.inr rfl) e⟩
  · by_cases undefined : (ch.owner n).1 = .undefined
    · exact .inl undefined
    · right
      have won := owner_same like h script numbered n
      have from_wins : ∀ {p j : Nat}, Wins x p j → x[p]!.symbols[j]!.name = letters n → Resolved.assignedNames.contains n = false := by
        intro p j wins called
        have solid := wins.2.2.1
        have nothing : x[p]!.symbols[j]!.same = none := by
          have at_ : x[p]!.symbols[j]? = some x[p]!.symbols[j]! := by rw [getElem!_pos x[p]!.symbols j wins.2.1]; exact Array.getElem?_eq_getElem wins.2.1
          by_cases z : j = 0
          · subst z; exact ((same p wins.1).first _ at_).2.1
          · exact ((same p wins.1).symbols j _ at_ z).2.2.2.1
        unfold strength at solid
        rw [nothing] at solid
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at solid
        split at solid
        · exact absurd rfl solid
        · rename_i no
          exact (tested p wins.1 j wins.2.1 (fun z => no (.inl z)) n called.symm).1 fun z => no (.inr z)
      cases own : ch.owner n with
      | mk o weak =>
        rw [own] at won undefined
        cases o with
        | undefined => exact absurd rfl undefined
        | shared | layout => exact won.elim
        | regular p j => exact from_wins won.1 won.2.1
        | common a b =>
          obtain ⟨p,j,wins,called,_⟩ := won
          exact from_wins wins called
  · have won := owner_same like h script numbered n
    revert won own
    cases ch.owner n with
    | mk o weak => intro own won; cases own; exact won

/-! ## The program with more sections -/

open SystemLink.Live (candidate at')

omit [Tag] in
/-- **Each section that the file can have is one of the inputs.** -/
theorem taken_grown {p : Selection} {extra : List SystemLink.Meaning.Section} (ok : p.allows extra = true)
    (index : ∀ f n, candidate p.link.source f n = true → (at' p.link.source f n).index = n)
    (atoms : ∀ a ∈ p.atoms, Taken p.link.source a ∨ SystemLink.Frames.named a.data = true ∧ candidate p.link.source a.file a.data.index = true ∧
      SystemLink.Frames.named (at' p.link.source a.file a.data.index) = true) :
    ∀ a ∈ (p.grown extra).atoms, Taken p.link.source a := by
  -- A section as the inputs have it.
  have plain : ∀ f n, candidate p.link.source f n = true → SystemLink.backwards (at' p.link.source f n) = false → Taken p.link.source ⟨f,at' p.link.source f n⟩ := by
    intro f n there back
    have ix := index f n there
    have e : p.link.source.files[f]!.sections[(at' p.link.source f n).index]! = at' p.link.source f n := by rw [ix]
    constructor
    · dsimp only; rw [ix]; exact SystemLink.Live.candidate_place there
    · dsimp only; rw [ix]; exact there
    · dsimp only; rw [e]; exact ⟨rfl,rfl,rfl,rfl⟩
    · dsimp only; rw [e]; exact .inl ⟨rfl,back⟩
  intro a mem
  rcases Array.mem_append.mp mem with mem | mem
  · obtain ⟨b,mb,rfl⟩ := Array.mem_map.mp mem
    rcases atoms b mb with t | ⟨named,there,whole⟩
    · split
      · rename_i named
        have forward := named_forward named
        have same : b.data = p.link.source.files[b.file]!.sections[b.data.index]! ∨ SystemLink.Frames.named p.link.source.files[b.file]!.sections[b.data.index]! = true := by
          right
          unfold SystemLink.Frames.named at named ⊢
          rw [← t.same.1]
          exact named
        have n2 : SystemLink.Frames.named p.link.source.files[b.file]!.sections[b.data.index]! = true := by
          rcases same with e | e
          · rw [← e]; exact named
          · exact e
        exact plain _ _ t.candidate (named_forward n2)
      · exact t
    · rw [ite_eq_left named]
      exact plain _ _ there (named_forward whole)
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
    rcases List.mem_append.mp ms with ms | ms
    · obtain ⟨f,_,ms⟩ := List.mem_flatMap.mp ms
      obtain ⟨n,_,ms⟩ := List.mem_filterMap.mp ms
      split at ms
      · rename_i yes
        cases ms
        simp only [Bool.and_eq_true] at yes
        exact plain f n yes.1.2 (named_forward yes.1.1)
      · cases ms
    · obtain ⟨_,d,spare⟩ := Selection.allows_spare ok ms
      obtain ⟨file,hf,hd⟩ := spare.read
      have e : at' p.link.source s.1 s.2 = d := by
        have file_ : p.link.source.files[s.1]! = file := by rw [getElem!_def,hf]
        unfold SystemLink.Live.at'
        rw [file_,getElem!_def,hd]
      exact plain s.1 s.2 spare.loaded (by rw [e]; exact backwards_implicit spare.quiet)

end Short
