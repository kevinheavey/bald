import MachoCommandSegments
import MachoLinkCommands

/-! All load commands that Bald writes, as the numbers of `Commands`. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoLink.Loads (fields Load Commands Wanted)
open MachoOctets (octets step)
open MachoWriteAt (word32 word64)
open MachoSegmentWords (wide is_wide)
open MachoCommandPuts MachoCommandSegments
open bald_macho_commands
namespace MachoCommandWriter
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The place of a table, or none if it is empty. -/
def place (offset size : Std.U32) : Nat := if size.val = 0 then 0 else offset.val

theorem present_is (offset size : Std.U32) : ∃ r, present offset size = ok r ∧ r.val = place offset size := by
  unfold present place
  by_cases h : size.val = 0
  · exact ⟨0#u32,by simp [h],by simp [h]⟩
  · refine ⟨offset,?_,by simp [h]⟩
    rw [ite_eq_left (show size > 0#u32 by change 0 < size.val; omega)]

/-- A command with the place of one table. -/
theorem table_did {K : Type} {z out off d} (h : On z out off d) {inst : LinkeditCommand K} {code : Std.U32} (code_ : inst.COMMAND = ok code) {p : Payload K} {out' off'}
    (run : Payload.write_command inst p out off = ok (out',off')) :
    On z out' off' (d ++ (Load.table code.val (if code.val = 0x29 ∨ code.val = 0x1d then p.offset.val else place p.offset p.size) p.size.val).bytes) := by
  unfold Payload.write_command at run
  rw [code_] at run
  simp only [bind_ok] at run
  obtain ⟨n,n_,run⟩ := step run
  have n_ : n.val = if code.val = 0x29 ∨ code.val = 0x1d then p.offset.val else place p.offset p.size := by
    revert n_
    split
    · intro e; rw [← got e,ite_eq_left (.inl rfl)]
    · intro e; rw [← got e,ite_eq_left (.inr rfl)]
    · rename_i a b
      intro e
      obtain ⟨r,is,r_⟩ := present_is p.offset p.size
      have : ¬ (code.val = 0x29 ∨ code.val = 0x1d) := by
        rintro (e | e)
        · exact a (UScalar.eq_of_val_eq e)
        · exact b (UScalar.eq_of_val_eq e)
      rw [is] at e
      rw [← got e,r_,ite_eq_right this]
  simp only [lift,bind_ok] at run
  refine (words_did h run).as ?_
  simp [words,Load.bytes,n_,Array.to_slice,bald_macho_core.LINKEDIT_DATA_CMD_SIZE]

/-! ## The tables for dyld and the symbol table -/

def fixupsOf (h : CommandHeader) (l : CommandLinkedit) : Sum ((Nat × Nat) × (Nat × Nat)) (List (Nat × Nat)) :=
  let at_ {K : Type} (p : Payload K) := (place p.offset p.size,p.size.val)
  if h.chained then .inl (at_ l.chained,at_ l.export) else .inr [at_ l.rebase,at_ l.bind,at_ l.weak_bind,(0,0),at_ l.export]

/-- The mode of an image that dyld loads. -/
def Loaded (m : bald_macho_core.OutputMode) : Prop := m ≠ .StaticExecutable

theorem dyld_did {z out off d} (h : On z out off d) {header : CommandHeader} (loaded : Loaded header.mode) {l : CommandLinkedit} {out' off'}
    (run : write_dyld_commands out off header l = ok (out',off')) {c : Commands} (c_ : c.fixups = fixupsOf header l) :
    On z out' off' (d ++ MachoLink.Loads.bytes c.fixupLoads) := by
  unfold write_dyld_commands at run
  have dyld : bald_macho_core.OutputMode.has_dyld header.mode = ok true := by
    revert loaded; cases header.mode <;> simp [Loaded,bald_macho_core.OutputMode.has_dyld]
  rw [dyld] at run
  simp only [bind_ok,ite_true] at run
  unfold Commands.fixupLoads
  rw [c_]
  unfold fixupsOf
  split at run
  · rename_i chained
    obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
    refine (table_did (inst := Export.Insts.Bald_macho_commandsLinkeditCommand)
      (table_did (inst := Chained.Insts.Bald_macho_commandsLinkeditCommand) h (code := bald_macho_types.LC_DYLD_CHAINED_FIXUPS)
        (by simp [Chained.Insts.Bald_macho_commandsLinkeditCommand,Chained.Insts.Bald_macho_commandsLinkeditCommand.COMMAND]) p1)
      (code := bald_macho_types.LC_DYLD_EXPORTS_TRIE)
      (by simp [Export.Insts.Bald_macho_commandsLinkeditCommand,Export.Insts.Bald_macho_commandsLinkeditCommand.COMMAND]) run).as ?_
    simp [chained,MachoLink.Loads.bytes,bald_macho_types.LC_DYLD_CHAINED_FIXUPS,bald_macho_types.LC_DYLD_EXPORTS_TRIE,bald_macho_types.LC_REQ_DYLD]
  · rename_i chained
    obtain ⟨a,a1,a2⟩ := present_is l.rebase.offset l.rebase.size
    obtain ⟨b,b1,b2⟩ := present_is l.bind.offset l.bind.size
    obtain ⟨c,c1,c2⟩ := present_is l.weak_bind.offset l.weak_bind.size
    obtain ⟨e,e1,e2⟩ := present_is l.export.offset l.export.size
    simp only [a1,b1,c1,e1,lift,bind_ok] at run
    refine (words_did h run).as ?_
    simp [chained,MachoLink.Loads.bytes,words,Load.bytes,Array.to_slice,a2,b2,c2,e2,bald_macho_types.LC_DYLD_INFO_ONLY,bald_macho_types.LC_REQ_DYLD,bald_macho_core.DYLD_INFO_CMD_SIZE]

/-- The first and the number of local symbols, definitions, imports and indirect symbols. -/
def kindsOf (l : CommandLinkedit) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  ((0,l.nlocal.val),(l.nlocal.val,l.ndef.val),(l.nlocal.val+l.ndef.val,l.nundef.val),(place l.indirect_off l.nindirect,l.nindirect.val))

theorem symbols_did {z out off d} (h : On z out off d) {l : CommandLinkedit} (few : l.nlocal.val+l.ndef.val < 2^32) {out' off'}
    (run : write_symbol_commands out off l false = ok (out',off')) :
    On z out' off' (d ++ MachoLink.Loads.bytes [.symbols l.symoff.val l.nsyms.val l.stroff.val l.strsize.val,
      .kinds (kindsOf l).1 (kindsOf l).2.1 (kindsOf l).2.2.1 (kindsOf l).2.2.2]) := by
  unfold write_symbol_commands at run
  obtain ⟨n,add,wadd,n_⟩ := Straight.plus32 l.nlocal l.ndef (by scalar_tac)
  obtain ⟨i,i1,i2⟩ := present_is l.indirect_off l.nindirect
  simp only [lift,bind_ok,add,wadd,i1,Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
  refine (words_did (words_did h p1) run).as ?_
  simp [MachoLink.Loads.bytes,words,Load.bytes,Array.to_slice,kindsOf,n_,i2,bald_macho_types.LC_SYMTAB,bald_macho_core.SYMTAB_CMD_SIZE,
    bald_macho_types.LC_DYSYMTAB,bald_macho_core.DYSYMTAB_CMD_SIZE,fields]

/-! ## Names and libraries -/

def isDylib (m : bald_macho_core.OutputMode) : Bool := m matches .Dylib

theorem unwrapped {α : Type} (o : Option α) (default : α) : core.option.Option.unwrap_or o default = o.getD default := by cases o <;> rfl

/-- The name and the versions of a dylib. -/
def installOf (h : CommandHeader) : Option (List UInt8 × Nat × Nat) :=
  if isDylib h.mode then some (octets h.install_name.val,(h.current_version.getD 0#u32).val,(h.compatibility_version.getD 0#u32).val) else none

theorem identity_did {z out off d} (h : On z out off d) {header : CommandHeader} {out' off'}
    (run : write_dylib_identity out off header = ok (.Ok (),out',off')) :
    On z out' off' (d ++ MachoLink.Loads.bytes ((installOf header).toList.map fun x => .install x.1 x.2.1 x.2.2)) := by
  unfold write_dylib_identity at run
  obtain ⟨b,b_,run⟩ := step run
  unfold installOf
  have b_ : b = isDylib header.mode := by revert b_; cases header.mode <;> intro e <;> exact (got e).symm
  subst b_
  cases m : isDylib header.mode with
  | true =>
    simp only [m,ite_true] at run ⊢
    have run := (Straight.pass (x := (header.install_name : Slice Std.U8)) rfl _).symm.trans run
    obtain ⟨r,size,run⟩ := step run
    cases r with
    | Err e => simp only [stops,fails,bind_ok] at run; simp at run
    | Ok n =>
      obtain ⟨n_,_⟩ := sized size
      obtain ⟨e,f,sub1,wsub1,sub2,wsub2,f_⟩ := rest_size (head := 24#usize) (n := n) (len := Slice.len header.install_name) n_
      simp only [goes,lift,bind_ok,sub1,wsub1,sub2,wsub2,uncurry] at run
      obtain ⟨⟨o1,f1⟩,first,run⟩ := step run
      obtain ⟨⟨o2,f2⟩,then_,run⟩ := step run
      obtain ⟨⟨o3,f3⟩,last,run⟩ := step run
      obtain ⟨-,rfl,rfl⟩ : True ∧ o3 = out' ∧ f3 = off' := by simpa using run
      refine (padded_did h first then_ last (code := 0xd)
        (rest := [(4,1),(4,(header.current_version.getD 0#u32).val),(4,(header.compatibility_version.getD 0#u32).val)]) ?_ ?_).as ?_
      · simpa [words,MachoLink.Loads.widths,Array.to_slice,bald_macho_types.LC_ID_DYLIB,unwrapped] using n_
      · simpa [MachoLink.Loads.widths] using f_
      · simp [MachoLink.Loads.bytes,Load.bytes]
  | false =>
    rw [m] at run
    obtain ⟨rfl,rfl⟩ : out = out' ∧ off = off' := by simpa using run
    simpa [MachoLink.Loads.bytes] using h

/-- How a use of a library loads it. -/
def loadingOf (u : bald_macho_core.DylibUse) : MachoLink.Loading :=
  if u.reexport then .reexport else if u.upward then .upward else if u.weak then .weak else .regular

theorem code_of (u : bald_macho_core.DylibUse) : codeOf u = MachoLink.Loads.loadingCode (loadingOf u) := by
  unfold codeOf loadingOf
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

def unused : bald_macho_core.DylibUse := ⟨false,false,false,false,false,false,none⟩

/-- A library in Bald's lists, by its place there. -/
def wantedOf (h : CommandHeader) (x : String × Nat) : Wanted where
  loading := loadingOf ((h.dylib_uses.val[x.2]?).getD unused)
  «name» := text x.1
  current := ((h.dylib_versions.val[x.2]?).getD (0x10000#u32,0x10000#u32)).2.val
  compatibility := ((h.dylib_versions.val[x.2]?).getD (0x10000#u32,0x10000#u32)).1.val

/-- The libraries to load. -/
def librariesOf (h : CommandHeader) : List Wanted := h.dylib_names.val.zipIdx.map (wantedOf h)

/-- The names are short enough for a command. -/
structure Names (h : CommandHeader) : Prop where
  libraries : ∀ s ∈ h.dylib_names.val, (text s).length + 40 < 2^32
  runpaths : ∀ r ∈ h.rpaths.val, r.val.length + 40 < 2^32

theorem numbered {α : Type} (l : Slice α) (n x) (h : l.val.zipIdx[n]? = some x) (count : Std.Usize) (c : count.val = n) :
    ∃ m : Std.Usize, m.val = n+1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨l,n⟩,count⟩ =
      ok (some (count,x.1),⟨⟨l,n+1⟩,m⟩) ∧ x.2 = n := by
  have top : l.val.length ≤ Std.Usize.max := l.property
  rw [List.getElem?_zipIdx] at h
  obtain ⟨y,y_,rfl⟩ := Option.map_eq_some_iff.mp h
  have inside : n < l.val.length := (List.getElem?_eq_some_iff.mp y_).1
  obtain ⟨m,add,wadd,m_⟩ := Straight.plusSize count 1#usize (by change count.val+1 ≤ _; omega)
  have m_ : m.val = count.val+1 := m_
  obtain ⟨next,_,_⟩ := LoopRounds.item l n y _ (by rw [List.drop_eq_getElem?_toList_append,y_]; rfl)
  refine ⟨m,by omega,?_,by simp⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp [next,add]

/-- The iterator over `l` before item `n`, which counts along. -/
def before {α : Type} (l : Slice α) (n : Nat) : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α) :=
  ⟨⟨l,n⟩,if h : n < 2^UScalarTy.Usize.numBits then UScalar.ofNatCore n h else 0#usize⟩

theorem before_count {α : Type} (l : Slice α) (n : Nat) (h : n ≤ l.val.length) : (before l n).count.val = n := by
  have top : l.val.length ≤ Std.Usize.max := l.property
  have : n < 2^UScalarTy.Usize.numBits := by scalar_tac
  simp only [before,this,_root_.dite_true]; rfl

theorem before_next {α : Type} {l : Slice α} {n x} (h : l.val.zipIdx[n]? = some x) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) (before l n) =
      ok (some ((before l n).count,x.1),before l (n+1)) ∧ (before l n).count.val = x.2 := by
  have inside : n < l.val.length := by have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  have c := before_count l n (by omega)
  obtain ⟨m,m_,next,x_⟩ := numbered l n x h (before l n).count c
  refine ⟨next.trans ?_,by rw [c,x_]⟩
  have : m = (before l (n+1)).count := UScalar.eq_of_val_eq (by rw [m_,before_count _ _ (by omega)])
  rw [this]; rfl

theorem before_end {α : Type} (l : Slice α) : ∃ i, core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) (before l l.val.length) =
    ok (none,i) := by
  refine ⟨before l l.val.length,?_⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  have : core.slice.iter.IteratorSliceIter.next (before l l.val.length).iter = ok (none,(before l l.val.length).iter) := LoopRounds.noItem _ _ (by simp [before])
  simp [this]

/-- The use and the versions of a library, by its place. -/
theorem looked {α : Type} (l : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) l i = ok (l.val[i.val]?) := by
  simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]

theorem libraries_did {z out off d} (h : On z out off d) {header : CommandHeader} (n : Names header)
    {out' off'} (run : write_dependencies_loop0 (before (alloc.vec.Vec.deref header.dylib_names) 0) out off header.dylib_uses header.dylib_versions = ok (out',off')) :
    On z out' off' (d ++ MachoLink.Loads.bytes ((librariesOf header).map fun y => .library y.loading y.name y.current y.compatibility)) := by
  unfold write_dependencies_loop0 at run
  unfold MachoLink.Loads.bytes librariesOf
  rw [List.map_map,List.flatMap_map]
  have names : (alloc.vec.Vec.deref header.dylib_names).val = header.dylib_names.val := by simp [alloc.vec.Vec.deref]
  have open_ : ∀ {n x o f} {r : ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter String) × Slice Std.U8 × Std.Usize) (Slice Std.U8 × Std.Usize)},
      header.dylib_names.val.zipIdx[n]? = some x →
      write_dependencies_loop0.body header.dylib_uses header.dylib_versions (before (alloc.vec.Vec.deref header.dylib_names) n) o f = ok r →
      ∃ t o1 f1, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x.1 = ok t ∧ bald_macho_core.put_load_dylib_kind o f t
        ((header.dylib_uses.val[x.2]?).getD unused) ((header.dylib_versions.val[x.2]?).getD (65536#u32,65536#u32)) = ok (o1,f1) ∧
        r = .cont (before (alloc.vec.Vec.deref header.dylib_names) (n+1),o1,f1) := by
    intro n x o f r here body
    obtain ⟨next,count⟩ := before_next (l := alloc.vec.Vec.deref header.dylib_names) (n := n) (x := x) (by rw [names]; exact here)
    unfold write_dependencies_loop0.body at body
    simp only [next,bind_ok,uncurry] at body
    obtain ⟨t,t_,body⟩ := step body
    obtain ⟨a,a_,body⟩ := step body
    rw [looked] at a_
    obtain ⟨b,b_,body⟩ := step body
    obtain ⟨c,c_,body⟩ := step body
    obtain ⟨e,e_,body⟩ := step body
    rw [looked] at e_
    obtain ⟨g,g_,body⟩ := step body
    simp only [lift,bind_ok] at body
    obtain ⟨⟨o1,f1⟩,put_,body⟩ := step body
    refine ⟨t,o1,f1,t_,?_,by simpa using body.symm⟩
    have uses : (alloc.vec.Vec.deref header.dylib_uses).val = header.dylib_uses.val := by simp [alloc.vec.Vec.deref]
    have versions : (alloc.vec.Vec.deref header.dylib_versions).val = header.dylib_versions.val := by simp [alloc.vec.Vec.deref]
    rw [uses,count] at a_
    rw [versions,count] at e_
    have b_ := got b_
    have g_ := got g_
    subst b_ g_
    rw [← got a_] at c_
    have c_ : c = (header.dylib_uses.val[x.2]?).getD unused := by
      revert c_
      cases header.dylib_uses.val[x.2]? with
      | some u => intro e; exact (got e).symm
      | none =>
        intro e
        have : bald_macho_core.DylibUse.Insts.CoreDefaultDefault.default = ok unused := by
          simp [bald_macho_core.DylibUse.Insts.CoreDefaultDefault.default,unused,core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default]
        exact got (e.symm.trans this)
    rw [← c_]
    rw [unwrapped,← got e_] at put_
    exact put_
  refine each (l := header.dylib_names.val.zipIdx) (it := before (alloc.vec.Vec.deref header.dylib_names))
    (good := fun (r : Slice Std.U8 × Std.Usize) o f => r = (o,f)) ?_ ?_ ?_ ?_ h run rfl
  · rintro m x o f e y here k body
    obtain ⟨t,o1,f1,t_,put_,y_⟩ := open_ here body
    obtain rfl : (_,o1,f1) = y := by simpa using y_.symm
    have title := deref_bytes t_
    have inside : x.1 ∈ header.dylib_names.val := by
      rw [List.getElem?_zipIdx] at here
      obtain ⟨y,y_,rfl⟩ := Option.map_eq_some_iff.mp here
      exact List.mem_of_getElem? y_
    have small := n.libraries _ inside
    have size := congrArg List.length title
    simp only [octets,List.length_map] at size
    refine ⟨rfl,(library_did k put_ (by omega)).as ?_⟩
    rw [title,code_of]
    rfl
  · rintro m x o f r o' f' here body rfl
    obtain ⟨_,_,_,_,_,bad⟩ := open_ here body
    cases bad
  · intro o f y body
    obtain ⟨i,stop⟩ := before_end (alloc.vec.Vec.deref header.dylib_names)
    rw [names] at stop
    rw [List.length_zipIdx] at body
    dsimp only at body
    unfold write_dependencies_loop0.body at body
    simp only [stop,bind_ok,uncurry] at body
    simp at body
  · rintro o f r o' f' body rfl
    obtain ⟨i,stop⟩ := before_end (alloc.vec.Vec.deref header.dylib_names)
    rw [names] at stop
    rw [List.length_zipIdx] at body
    dsimp only at body
    unfold write_dependencies_loop0.body at body
    simp only [stop,bind_ok,uncurry] at body
    obtain ⟨rfl,rfl⟩ : o = o' ∧ f = f' := by simpa using body
    exact ⟨rfl,rfl⟩

theorem runpaths_did {z out off d} (h : On z out off d) {header : CommandHeader} (n : Names header)
    {out' off'} (run : write_dependencies_loop1 ⟨header.rpaths,0⟩ out off = ok (out',off')) :
    On z out' off' (d ++ MachoLink.Loads.bytes (header.rpaths.val.map fun r => .runpath (octets r.val))) := by
  unfold write_dependencies_loop1 at run
  unfold MachoLink.Loads.bytes
  rw [List.flatMap_map]
  refine each (l := header.rpaths.val) (it := fun n => (⟨header.rpaths,n⟩ : core.slice.iter.Iter (alloc.vec.Vec Std.U8)))
    (good := fun (r : Slice Std.U8 × Std.Usize) o f => r = (o,f)) ?_ ?_ ?_ ?_ h run rfl
  · rintro m x o f e ⟨i,o',f'⟩ here k body
    obtain ⟨next,_,_⟩ := LoopRounds.item header.rpaths m x _ (by rw [List.drop_eq_getElem?_toList_append,here]; rfl)
    dsimp only at body
    unfold write_dependencies_loop1.body at body
    simp only [next,bind_ok,uncurry] at body
    obtain ⟨⟨o1,f1⟩,put_,body⟩ := step body
    obtain ⟨rfl,rfl,rfl⟩ : (⟨header.rpaths,m+1⟩ : core.slice.iter.Iter (alloc.vec.Vec Std.U8)) = i ∧ o1 = o' ∧ f1 = f' := by simpa using body
    have small := n.runpaths _ (List.mem_of_getElem? here)
    have same : (alloc.vec.Vec.deref x).val = x.val := by simp [alloc.vec.Vec.deref]
    refine ⟨rfl,(runpath_did k put_ (by rw [same]; exact small)).as ?_⟩
    rw [same]; rfl
  · rintro m x o f r o' f' here body rfl
    obtain ⟨next,_,_⟩ := LoopRounds.item header.rpaths m x _ (by rw [List.drop_eq_getElem?_toList_append,here]; rfl)
    dsimp only at body
    unfold write_dependencies_loop1.body at body
    simp only [next,bind_ok,uncurry] at body
    obtain ⟨⟨_,_⟩,_,body⟩ := step body
    simp at body
  · intro o f y body
    dsimp only at body
    unfold write_dependencies_loop1.body at body
    rw [LoopRounds.noItem _ _ (by simp)] at body
    simp at body
  · rintro o f r o' f' body rfl
    dsimp only at body
    unfold write_dependencies_loop1.body at body
    rw [LoopRounds.noItem _ _ (by simp)] at body
    obtain ⟨rfl,rfl⟩ : o = o' ∧ f = f' := by simpa using body
    exact ⟨rfl,rfl⟩

/-- Libraries and run paths, as `Commands` has them. -/
theorem dependencies_did {z out off d} (h : On z out off d) {header : CommandHeader} (n : Names header) {c : Commands}
    (libraries : c.libraries = librariesOf header) (runpaths : c.runpaths = header.rpaths.val.map fun r => octets r.val) {out' off'}
    (run : write_dependencies out off header = ok (out',off')) : On z out' off' (d ++ MachoLink.Loads.bytes c.libraryLoads) := by
  unfold write_dependencies at run
  have run := (Straight.pass (x := (⟨alloc.vec.Vec.deref header.dylib_names,0⟩ : core.slice.iter.Iter String)) rfl _).symm.trans run
  have start : (⟨⟨alloc.vec.Vec.deref header.dylib_names,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter String)) =
      before (alloc.vec.Vec.deref header.dylib_names) 0 := by
    unfold before
    congr 1
    exact UScalar.eq_of_val_eq (before_count (alloc.vec.Vec.deref header.dylib_names) 0 (Nat.zero_le _)).symm
  have run := (Straight.pass (x := (⟨⟨alloc.vec.Vec.deref header.dylib_names,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter String)))
    rfl _).symm.trans run
  rw [start] at run
  obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
  have run := (Straight.pass (x := (⟨header.rpaths,0⟩ : core.slice.iter.Iter (alloc.vec.Vec Std.U8))) rfl _).symm.trans run
  refine (runpaths_did (libraries_did h n p1) n run).as ?_
  simp [Commands.libraryLoads,libraries,runpaths,MachoLink.Loads.bytes,Function.comp_def]

/-! ## The platform, the entry point and the rest -/

/-- The platform by its device, if the system is so old that LC_VERSION_MIN_* names it. -/
def oldDevice (platform minimum : Nat) (arm : Bool) : Option Nat :=
  match [(1,(1,0xa0e00)),(2,(2,0xc0000)),(3,(3,0xc0000)),(4,(4,0x50000)),(7,(2,0xd0000)),(8,(3,0xd0000)),(9,(4,0x60000))].lookup platform with
  | some (device,first) => if minimum < first ∧ (arm = true → platform = 2 ∨ platform = 3) then some device else none
  | none => none

theorem old_of {p m device first : Nat} (look : [(1,(1,0xa0e00)),(2,(2,0xc0000)),(3,(3,0xc0000)),(4,(4,0x50000)),(7,(2,0xd0000)),(8,(3,0xd0000)),
    (9,(4,0x60000))].lookup p = some (device,first)) : oldDevice p m false = if m < first then some device else none := by
  simp [oldDevice,look]

theorem intel_device (p m : Std.U32) : ∃ r, bald_macho_types.version_min_command p m false = ok r ∧
    r.map (·.val) = (oldDevice p.val m.val false).map MachoLink.Loads.oldCode := by
  have pick (c : Bool) (x : Std.U32) : core.bool.Bool.then_some c x = ok (if c then some x else none) := rfl
  unfold bald_macho_types.version_min_command
  simp only [Bool.false_eq_true,ite_false]
  split
  all_goals first
    | (rename_i n1 n2 n3 n4 n7 n8 n9
       have no (k : Nat) (x : Std.U32) (e : x.val = k) (ne : p ≠ x) : p.val ≠ k := fun h => ne (UScalar.eq_of_val_eq (h.trans e.symm))
       refine ⟨none,rfl,?_⟩
       have q1 := no 1 _ rfl n1
       have q2 := no 2 _ rfl n2
       have q3 := no 3 _ rfl n3
       have q4 := no 4 _ rfl n4
       have q7 := no 7 _ rfl n7
       have q8 := no 8 _ rfl n8
       have q9 := no 9 _ rfl n9
       simp [oldDevice,List.lookup,beq_eq_false_iff_ne.mpr q1,beq_eq_false_iff_ne.mpr q2,beq_eq_false_iff_ne.mpr q3,beq_eq_false_iff_ne.mpr q4,
         beq_eq_false_iff_ne.mpr q7,beq_eq_false_iff_ne.mpr q8,beq_eq_false_iff_ne.mpr q9])
    | (rw [pick,old_of (by rfl)]
       refine ⟨_,rfl,?_⟩
       split <;> rename_i c
       · have c := of_decide_eq_true c
         rw [ite_eq_left (by scalar_tac)]
         rfl
       · have c := of_decide_eq_false (Bool.eq_false_iff.mpr c)
         rw [ite_eq_right (by scalar_tac)]
         rfl)

theorem device_is (p m : Std.U32) (arm : Bool) : ∃ r, bald_macho_types.version_min_command p m arm = ok r ∧
    r.map (·.val) = (oldDevice p.val m.val arm).map MachoLink.Loads.oldCode := by
  cases arm with
  | false => exact intel_device p m
  | true =>
    by_cases h : p.val = 2 ∨ p.val = 3
    · obtain ⟨r,r_,is⟩ := intel_device p m
      have phones : oldDevice p.val m.val true = oldDevice p.val m.val false := by unfold oldDevice; simp [h]
      refine ⟨r,?_,by rw [phones]; exact is⟩
      rw [← r_]
      rcases h with h | h
      · obtain rfl : p = 2#u32 := UScalar.eq_of_val_eq h
        unfold bald_macho_types.version_min_command
        simp only [ite_true,Bool.false_eq_true,ite_false]
        exact (Straight.pass (x := true) rfl _).trans rfl
      · obtain rfl : p = 3#u32 := UScalar.eq_of_val_eq h
        unfold bald_macho_types.version_min_command
        simp only [ite_true,Bool.false_eq_true,ite_false]
        exact (Straight.pass (x := true) rfl _).trans rfl
    · refine ⟨none,?_,?_⟩
      · unfold bald_macho_types.version_min_command
        simp only [ite_true]
        split
        · exact absurd (.inl rfl) h
        · exact absurd (.inr rfl) h
        · simp only [bind_ok,Bool.false_eq_true,ite_false]
      · unfold oldDevice
        simp only [h,forall_const,and_false,ite_false]
        split <;> rfl

/-- The platform: LC_VERSION_MIN_* for old systems, and otherwise LC_BUILD_VERSION. -/
def versionOf (h : CommandHeader) : Load :=
  match oldDevice h.platform_version.1.val h.platform_version.2.1.val (h.arch matches .Arm64) with
  | some device => .old device h.platform_version.2.1.val h.platform_version.2.2.val
  | none => .platform h.platform_version.1.val h.platform_version.2.1.val h.platform_version.2.2.val

theorem version_did {z out off d} (h : On z out off d) {header : CommandHeader} (single : header.options.platform_variant = none) {out' off'}
    (run : write_version out off header header.platform_version = ok (out',off')) : On z out' off' (d ++ (versionOf header).bytes) := by
  unfold write_version at run
  unfold versionOf
  generalize header.platform_version = v at *
  obtain ⟨p,m,s⟩ := v
  have arm : bald_macho_core.Arch.Insts.CoreCmpPartialEqArch.eq header.arch .Arm64 = ok (header.arch matches .Arm64) := by
    cases header.arch <;> simp [bald_macho_core.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,
      bald_macho_core.Arch.read_discriminant]
  obtain ⟨r,r_,is⟩ := device_is p m (header.arch matches .Arm64)
  simp only [uncurry,single,core.option.Option.is_none,Option.isNone_none,ite_true,arm,bind_ok,r_] at run
  dsimp only
  cases r with
  | none =>
    simp only [lift,bind_ok] at run
    cases q : oldDevice p.val m.val (header.arch matches .Arm64) with
    | some _ => rw [q] at is; simp at is
    | none =>
      refine (words_did h run).as ?_
      simp [Load.bytes,words,Array.to_slice,bald_macho_types.LC_BUILD_VERSION,bald_macho_core.BUILD_VERSION_CMD_SIZE]
  | some c =>
    simp only [lift,bind_ok] at run
    cases q : oldDevice p.val m.val (header.arch matches .Arm64) with
    | none => rw [q] at is; simp at is
    | some device =>
      rw [q] at is
      refine (words_did h run).as ?_
      have is : c.val = MachoLink.Loads.oldCode device := by simpa using is
      simp [Load.bytes,words,Array.to_slice,bald_macho_types.VERSION_MIN_CMD_SIZE,is]

theorem uuid_did {z out off d} (h : On z out off d) {header : CommandHeader} (single : header.options.platform_variant = none) (o1 : header.options.no_uuid = false)
    (o2 : header.options.no_version_command = false) (o3 : header.options.no_source_version = false) {out' off'}
    {at_} (run : write_uuid_and_versions out off header = ok (at_,out',off')) :
    (∃ p, at_ = some p ∧ p.val = d.length+8) ∧ On z out' off' (d ++ MachoLink.Loads.bytes [.uuid (List.replicate 16 0),versionOf header,.source header.options.source_version.val]) := by
  unfold write_uuid_and_versions at run
  simp only [o1,o2,o3,single,Bool.false_eq_true,ite_false,lift,bind_ok,uncurry] at run
  obtain ⟨⟨a1,b1,said⟩,q0,run⟩ := step run
  obtain ⟨⟨a2,b2⟩,q2,q0⟩ := step q0
  obtain ⟨⟨a0,b0⟩,q1,q0⟩ := step q0
  obtain ⟨rfl,rfl,rfl⟩ : a0 = a1 ∧ b0 = b1 ∧ some b2 = said := by simpa using q0
  obtain ⟨⟨a3,b3⟩,q3,run⟩ := step run
  obtain ⟨⟨a4,b4⟩,q4,q3⟩ := step q3
  obtain ⟨rfl,rfl⟩ : a4 = a3 ∧ b4 = b3 := by simpa using q3
  obtain ⟨⟨a5,b5⟩,q5,run⟩ := step run
  obtain ⟨⟨a6,b6⟩,q6,run⟩ := step run
  obtain ⟨rfl,rfl,rfl⟩ : some b2 = at_ ∧ a6 = out' ∧ b6 = off' := by simpa using run
  have two := words_did h q2
  refine ⟨⟨b2,rfl,?_⟩,?_⟩
  · rw [two.cursor,List.length_append]
    simp [words,Array.to_slice,MachoLink.Loads.fields_length,MachoLink.Loads.widths]
  have last := put_did (words_did (version_did (put_did two q1) single q4) q5) q6
  rw [zeros_are,word64] at last
  refine last.as ?_
  simp [MachoLink.Loads.bytes,Load.bytes,words,Array.to_slice,fields,bald_macho_types.LC_UUID,bald_macho_types.UUID_CMD_SIZE,
    bald_macho_types.LC_SOURCE_VERSION,bald_macho_core.SOURCE_VERSION_CMD_SIZE]

/-- Where a program starts, from its header, and the size of its stack. -/
def mainOf (h : CommandHeader) (s : CommandSegments) : Option (Nat × Nat) :=
  if isProgram h.mode then some (s.entry_addr.val-s.base.val,h.options.stack_size.val) else none

theorem program_did {z out off d} (h : On z out off d) {header : CommandHeader} {s : CommandSegments} (n : Names header) {c : Commands}
    (libraries : c.libraries = librariesOf header) (runpaths : c.runpaths = header.rpaths.val.map fun r => octets r.val) {out' off'}
    (run : write_dynamic_executable_commands out off header s = ok (.Ok (),out',off')) :
    s.base.val ≤ s.entry_addr.val ∧ On z out' off' (d ++ MachoLink.Loads.bytes ([.loader "/usr/lib/dyld".toUTF8.data.toList,
      .main (s.entry_addr.val-s.base.val) header.options.stack_size.val] ++ c.libraryLoads)) := by
  unfold write_dynamic_executable_commands at run
  simp only [lift,bind_ok] at run
  past run with p1 o1 f1
  have h1 := name_did h p1
  obtain ⟨e,e_,low⟩ : ∃ e, U64.checked_sub s.entry_addr s.base = some e ∧ s.base.val ≤ s.entry_addr.val ∧ e.val = s.entry_addr.val-s.base.val := by
    have spec := Std.U64.checked_sub_bv_spec s.entry_addr s.base
    cases q : U64.checked_sub s.entry_addr s.base with
    | none => rw [q] at run; simp at run
    | some e => rw [q] at spec; exact ⟨e,rfl,by omega,by omega⟩
  simp only [e_,lift,bind_ok] at run
  obtain ⟨⟨o2,f2⟩,p2,run⟩ := step run
  obtain ⟨⟨o3,f3⟩,p3,run⟩ := step run
  obtain ⟨⟨o4,f4⟩,p4,run⟩ := step run
  obtain ⟨⟨o5,f5⟩,p5,run⟩ := step run
  obtain ⟨-,rfl,rfl⟩ : True ∧ o5 = out' ∧ f5 = off' := by simpa using run
  have last := dependencies_did (put_did (put_did (words_did h1 p2) p3) p4) n libraries runpaths p5
  rw [word64,word64,low.2] at last
  refine ⟨low.1,last.as ?_⟩
  have title : octets (Array.to_slice (Array.make 13#usize [47#u8, 117#u8, 115#u8, 114#u8, 47#u8, 108#u8, 105#u8, 98#u8, 47#u8, 100#u8, 121#u8,
      108#u8, 100#u8])).val = "/usr/lib/dyld".toByteArray.data.toList := by simp [Array.to_slice]; decide
  rw [title]
  simp [MachoLink.Loads.bytes,Load.bytes,words,Array.to_slice,fields,bald_macho_types.LC_LOAD_DYLINKER,bald_macho_types.LC_MAIN,
    bald_macho_types.LC_REQ_DYLD,bald_macho_core.MAIN_CMD_SIZE]

#print axioms present_is
#print axioms table_did
#print axioms dyld_did
#print axioms symbols_did
#print axioms identity_did
#print axioms libraries_did
#print axioms dependencies_did
#print axioms version_did
#print axioms uuid_did
#print axioms program_did

end MachoCommandWriter
