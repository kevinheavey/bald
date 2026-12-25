import JoinedUses
import ParLaws
/-! Bald reads the files on several threads, and still gathers every use of an undefined name. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_diagnose.bald_undefined_collect
open bald_par (each)
open bald_input_types (GlobalId ObjectFile)
open bald_undefined_references (Locations)
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem ok_same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem ok_split {α β : Type} {m : Result α} {f : α → Result β} {y} (h : m >>= f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The `/DISCARD/` rules that can drop relocations. -/
def droppable (inputs : Inputs (σ := σ)) : Result (Option bald_script_sections.Sections) :=
  core.option.Option.filter collect.closure.Insts.CoreOpsFunctionFnOnceTupleShared4Shared3SectionsBool inputs.script ()

/-- What each file uses, in the order of the files. -/
def Read (inputs : Inputs (σ := σ)) (has : Bool) (noload : Option bald_script_sections.Sections) (files : alloc.vec.Vec Uses) : Prop :=
  files.val.length = inputs.files.val.length ∧
  ∀ (k : Nat) of, inputs.files.val[k]? = some of → ∃ out, files.val[k]? = some out ∧ file_references inputs (has,noload) (numbered k) of = ok out

private theorem each_get {α β : Type} (f : α → Result β) : ∀ {xs ys}, each f xs = ok ys → ys.length = xs.length ∧ ∀ (k : Nat) x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f x = ok y
  | [],ys,h => by obtain rfl : [] = ys := by simpa [each] using h
                  simp
  | x :: xs,ys,h => by
    unfold each at h
    obtain ⟨y,head,h⟩ := ok_split h
    obtain ⟨ys',tail,h⟩ := ok_split h
    obtain rfl := ok_same h
    obtain ⟨len,all⟩ := each_get f tail
    refine ⟨by simp [len],fun k z get => ?_⟩
    cases k with
    | zero => obtain rfl : x = z := by simpa using get
              exact ⟨y,rfl,head⟩
    | succ k => exact all k z get

/-- `collect` reads each file once, and puts the results together in the order of the files. -/
theorem collect_exact {par : bald_par.Par} {inputs : Inputs (σ := σ)} {found} (ran : collect par inputs = ok found) :
    ∃ has noload files, droppable inputs = ok noload ∧ Read inputs has noload files ∧ join files inputs.ld_lld = ok found := by
  unfold collect at ran
  obtain ⟨i,_,ran⟩ := ok_split ran
  obtain ⟨⟨has,_⟩,_,ran⟩ := ok_split ran
  obtain ⟨noload,drop,ran⟩ := ok_split ran
  obtain ⟨ys,number,items,places⟩ := ParLaws.numbered_ok inputs.files.val 0 (by have := inputs.files.property; scalar_tac)
  obtain ⟨i1,start,ran⟩ := ok_split ran
  obtain ⟨e,enum,ran⟩ := ok_split ran
  obtain ⟨m,mapped,ran⟩ := ok_split ran
  obtain ⟨files,made,last⟩ := ok_split ran
  obtain rfl := ok_same (show ok ⟨par,inputs.files⟩ = ok i1 from start)
  obtain rfl := ok_same (show ok ⟨⟨par,inputs.files⟩⟩ = ok e from enum)
  obtain rfl := ok_same (show ok ⟨⟨⟨par,inputs.files⟩⟩,(inputs,has,noload)⟩ = ok m from mapped)
  have all := each_get _ (ParLaws.collect_map (ParLaws.gives_enumerate (ParLaws.gives_iter par inputs.files) number) _ _ made)
  refine ⟨has,noload,files,drop,⟨by rw [all.1,← items,List.length_map],fun k of get => ?_⟩,last⟩
  rw [← items,List.getElem?_map,Option.map_eq_some_iff] at get
  obtain ⟨⟨n,of'⟩,at_,rfl⟩ := get
  obtain ⟨out,here,run⟩ := all.2 k _ at_
  refine ⟨out,here,?_⟩
  have is : n.val = k := by
    have := congrArg (·[k]?) places
    simp only [List.getElem?_map,at_,Option.map_some] at this
    have small := (List.getElem?_eq_some_iff.mp this.symm).1
    rw [List.getElem?_range' (by simpa using small)] at this
    simpa using this
  rw [← numbered_val is]
  exact run

theorem in_joined {g sec offset} : ∀ {n k : Nat} {fs : List Uses} {f}, fs[k]? = some f → (g,sec,offset) ∈ f.1.val → (g,numbered (n+k),sec,offset) ∈ joined n fs
  | n,0,f :: fs,_,get,mem => by
    obtain rfl := Option.some.inj get
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
  | n,k+1,f :: fs,_,get,mem => by
    have := in_joined (n := n+1) (k := k) (fs := fs) (by simpa using get) mem
    rw [show n+1+k = n+(k+1) by omega] at this
    exact List.mem_append_right _ this
  | _,_,[],_,get,_ => by simp at get

theorem small {u} : ∀ {n : Nat} {fs : List Uses}, n + fs.length ≤ Std.Usize.max → u ∈ joined n fs → u.2.1.val < n + fs.length
  | _,[],_,mem => by cases mem
  | n,f :: fs,room,mem => by
    simp only [List.length_cons] at room ⊢
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      have : (numbered n).val = n := by
        change (BitVec.ofNat _ n).toNat = n
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := UScalar.hmax (numbered n); scalar_tac)
      dsimp only
      omega
    · have := small (n := n+1) (fs := fs) (by omega) mem
      omega

theorem indexed {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) : Slice.index_usize v i = ok x := by
  unfold Slice.index_usize
  change (match v.val[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x) = _
  rw [h]

private theorem looked {s : Slice GlobalId} {candidate : Slice Bool} {out rest} : ∀ (xs : List GlobalId) (i : Nat), s.val.drop i = xs →
    core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorSliceIter GlobalId) names_candidate.closure.Insts.CoreOpsFunctionFnMutTupleShared3GlobalIdBool ⟨s,i⟩ candidate = ok (out,rest) →
    (∃ g ∈ xs, candidate.val[(show Std.U32 from g).val]? = some true) → out.isSome = true
  | [],_,_,_,⟨_,mem,_⟩ => by cases mem
  | x :: xs,i,left,ran,⟨g,mem,is⟩ => by
    obtain ⟨next,left,_⟩ := LoopRounds.item s i x xs left
    unfold core.iter.traits.iterator.Iterator.find.default at ran
    rw [loop.eq_1] at ran
    obtain ⟨r,round,ran⟩ := ok_split ran
    dsimp only at round
    rw [next] at round
    simp only [uncurry,bind_ok,bind_tc_ok] at round
    obtain ⟨⟨b,c⟩,called,round⟩ := ok_split round
    obtain ⟨j,number,called⟩ := ok_split called
    obtain rfl := ok_same number
    obtain ⟨b',at_,called⟩ := ok_split called
    obtain ⟨rfl,rfl⟩ : b' = b ∧ candidate = c := by simpa using ok_same called
    cases b' with
    | true =>
      cases ok_same round
      obtain ⟨rfl,_⟩ : some x = out ∧ _ := by simpa using ok_same ran
      rfl
    | false =>
      cases ok_same round
      refine looked xs (i+1) left ran ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · have := ok_same (at_.symm.trans (indexed (x := true) (by simpa using is)))
        cases this
      · exact ⟨g,mem,is⟩

/-- A file with a candidate among its names is searched. -/
theorem searched {file_globals : Slice (Slice GlobalId)} {candidate : Slice Bool} {file : Std.Usize} {b} (ran : names_candidate file_globals candidate file = ok b)
    {gs} (names : file_globals.val[file.val]? = some gs) {g} (mem : g ∈ gs.val) (is : candidate.val[(show Std.U32 from g).val]? = some true) : b = true := by
  unfold names_candidate at ran
  obtain ⟨s,row,ran⟩ := ok_split ran
  obtain rfl : gs = s := by
    exact ok_same ((indexed names).symm.trans row)
  obtain ⟨i,start,ran⟩ := ok_split ran
  obtain rfl := ok_same start
  obtain ⟨⟨b1,i1⟩,any,ran⟩ := ok_split ran
  obtain rfl : b1 = b := ok_same ran
  obtain ⟨⟨o,i2⟩,find,any⟩ := ok_split any
  have := looked gs.val 0 rfl find ⟨g,mem,is⟩
  have e := ok_same any
  simp only [Prod.mk.injEq] at e
  rw [← e.1]; exact this

/-- A relocation of a file names a global. -/
structure Names (file_globals : Slice (Slice GlobalId)) (k : Nat) (of : ObjectFile (σ := σ)) (r : bald_elf_abi.Rela) (g : GlobalId) where
  symbol : Std.U32
  is_symbol : bald_elf_abi.Rela.sym r = ok symbol
  not_local : of.first_global.val ≤ symbol.val
  globals : Slice GlobalId
  is_globals : file_globals.val[k]? = some globals
  is_global : globals.val[symbol.val - of.first_global.val]? = some g

private theorem candidate_is {inputs : Inputs (σ := σ)} (gnu : inputs.ld_lld = false) {file : Std.Usize} {of} {r g} (names : Names inputs.file_globals file.val of r g)
    (is : inputs.candidate.val[(show Std.U32 from g).val]? = some true) : candidate_of inputs file of r = ok (some g) := by
  obtain ⟨sym,is_symbol,not_local,gs,is_globals,is_global⟩ := names
  have wide : (UScalar.cast .Usize sym).val = sym.val := by simp
  obtain ⟨n,sub,sub',vn⟩ := Straight.minusSize (UScalar.cast .Usize sym) of.first_global (by rw [wide]; exact not_local)
  have row : global_of inputs.file_globals file n = ok (some g) := by
    have a : Slice.index_usize inputs.file_globals file = ok gs := indexed is_globals
    have b : gs.val[n.val]? = some g := by rw [vn,wide]; exact is_global
    simp [global_of,a,core.slice.Slice.get,core.slice.index.Usize.get,b,core.option.Option.copied]
  have c : Slice.index_usize inputs.candidate (UScalar.cast .Usize (show Std.U32 from g)) = ok true := indexed (by simpa using is)
  unfold candidate_of
  simp only [is_symbol,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok]
  rw [ite_eq_right (by rw [UScalar.lt_equiv,wide]; omega)]
  simp [gnu,sub,sub',lift,row,core.option.Try.branch,bald_input_types.GlobalId.index]
  rw [show Slice.index_usize inputs.candidate (UScalar.cast .Usize g) = ok true from c]
  simp

/-- **No use of an undefined name is lost.** When a relocation in a section that the link keeps names a candidate, `collect` returns a file and a place for that name, in GNU mode.
`room` says that all uses fit in memory. -/
theorem use_collected {par : bald_par.Par} {inputs : Inputs (σ := σ)} {first dead all} (gnu : inputs.ld_lld = false) (ran : collect par inputs = ok (first,dead,all))
    (room : ∀ files, (∃ has noload, Read inputs has noload files) → (joined 0 files.val).length ≤ Std.Usize.max)
    {k : Nat} {of} (is_file : inputs.files.val[k]? = some of)
    (readable : ∀ sec table, bald_input_types.ObjectFile.relas_for of sec = ok (.Ok table) → ∃ rs, Reads of sec rs)
    {sec : Std.Usize} (inside : sec.val < of.sections.val.length) (placed : ∀ noload, droppable inputs = ok noload → Placed inputs noload (numbered k) of sec) {rs} (reads : Reads of sec rs)
    {r g} (mem : r ∈ rs) (names : Names inputs.file_globals k of r g) (is : inputs.candidate.val[(show Std.U32 from g).val]? = some true) :
    ∃ file l, look first g = some file ∧ file.val < inputs.files.val.length ∧ look all g = some l ∧ l.sites.val ≠ [] := by
  obtain ⟨has,noload,files,drop,read,run⟩ := collect_exact ran
  obtain ⟨f',d',a',run',lists,_⟩ := join_exact files inputs.ld_lld (room files ⟨has,noload,read⟩)
  obtain ⟨rfl,rfl,rfl⟩ : f' = first ∧ d' = dead ∧ a' = all := by
    have := ok_same (run'.symm.trans run); simpa using this
  obtain ⟨len,read⟩ := read
  obtain ⟨out,here,read⟩ := read k of is_file
  have inside_k := (List.getElem?_eq_some_iff.mp is_file).1
  have fits := inputs.files.property
  have nk : (numbered k).val = k := by
    change (BitVec.ofNat _ k).toNat = k
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := UScalar.hmax (numbered k); scalar_tac)
  have search : names_candidate inputs.file_globals inputs.candidate (numbered k) = ok true := by
    have ran := read
    unfold file_references at ran
    obtain ⟨b,look_,_⟩ := ok_split ran
    rw [look_,searched look_ (by rw [nk]; exact names.is_globals) (List.mem_of_getElem? names.is_global) is]
  have use := uses_found gnu readable read search inside (placed noload drop) reads mem (candidate_is gnu (by rw [nk]; exact names) is)
  have use := in_joined (n := 0) here use
  obtain ⟨some_,l,is_l,places⟩ := used_found (by split <;> omega) lists use
  obtain ⟨file,is_file'⟩ := Option.isSome_iff_exists.mp some_
  refine ⟨file,l,is_file',?_,is_l,places⟩
  rw [lists.first] at is_file'
  obtain ⟨site,head,rfl⟩ := Option.map_eq_some_iff.mp is_file'
  have mem := List.mem_of_mem_head? head
  simp only [sites,List.mem_map,List.mem_filter] at mem
  obtain ⟨u,⟨mem,_⟩,rfl⟩ := mem
  have := small (n := 0) (by rw [len]; scalar_tac) mem
  simpa [len] using this

#print axioms collect_exact
#print axioms use_collected
end bald_undefined_diagnose.bald_undefined_collect
