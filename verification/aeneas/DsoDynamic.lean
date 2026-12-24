import DsoKeys
import DsoSymtab

/-! `.dynamic`: the name of a library, the libraries that it needs, and where to look for these. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open bald_dso_definitions (pushed)
open bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The parts of a text between its colons. -/
def parts : List Std.U8 → List Std.U8 → List (List Std.U8)
  | now, [] => [now]
  | now, b :: rest => if b = 58#u8 then now :: parts [] rest else parts (now ++ [b]) rest

/-- What the entries read so far say. -/
structure Says where
  pie : Bool
  soname : Option (List Std.U8)
  needed : List (List Std.U8)
  runpath : List (List Std.U8)
  rpath : List (List Std.U8)
  refs : List (List Std.U8 × DsoRefKind)

def DynamicEntries.says (d : DynamicEntries) : Says :=
  ⟨d.is_pie,d.soname.map (·.val),d.needed.val.map (·.val),d.runpath.val.map (·.val),d.rpath.val.map (·.val),d.refs.val.map fun r => (r.«name».val,r.kind)⟩

/-- What one more entry adds. The last DT_SONAME counts, and only LLD takes an empty one. -/
def Says.with (s : Says) (lld : Bool) (strings : List Std.U8) (tag : Int) (value : Nat) : Says :=
  let text := spelled strings value
  if tag = 0x6ffffffb then { s with pie := s.pie || value.testBit 27 }
  else if tag = 14 then if text = [] ∧ lld = false then s else { s with soname := some text }
  else if tag = 1 then if text = [] then s else { s with needed := s.needed ++ [text], refs := s.refs ++ [(text,.Needed)] }
  else if tag = 29 then { s with runpath := s.runpath ++ parts [] text }
  else if tag = 15 then { s with rpath := s.rpath ++ parts [] text }
  else s

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem put_folders_ok {list list' : alloc.vec.Vec (Slice Std.U8)} {text : Slice Std.U8} (run : put_folders list text = ok list') :
    list'.val.map (·.val) = list.val.map (·.val) ++ parts [] text.val := by
  unfold put_folders at run
  peel run with r looped
  obtain ⟨list1,start⟩ := r
  unfold put_folders_loop at looped
  have all := loop_ok (fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec (Slice Std.U8) × Std.Usize =>
      x.1.end.val = text.val.length ∧ x.2.2.val ≤ x.1.start.val ∧ x.1.start.val ≤ text.val.length ∧
      x.2.1.val.map (·.val) ++ parts ((text.val.take x.1.start.val).drop x.2.2.val) (text.val.drop x.1.start.val) =
        list.val.map (·.val) ++ parts [] text.val)
    (fun x => x.1.end.val - x.1.start.val)
    (fun u => u.2.val ≤ text.val.length ∧ u.1.val.map (·.val) ++ [text.val.drop u.2.val] = list.val.map (·.val) ++ parts [] text.val)
    ?_ ?_ _ _ ⟨by simp,Nat.le_refl _,Nat.zero_le _,by simp⟩ looped
  · obtain ⟨inside,all⟩ := all
    peel run with s cut
    rw [pushed run,← all,List.map_append]
    simp only [List.map_cons,List.map_nil,(from_ok cut).2]
  · rintro ⟨⟨a,z⟩,l,st⟩ y ⟨ends,low,high,eq⟩ step
    dsimp only at ends low high eq
    unfold put_folders_loop.body at step
    by_cases more : a.val < z.val
    · obtain ⟨n,isN,go⟩ := LoopRounds.number a z more
      peel step with r next
      cases same (go.symm.trans next)
      peel step with b read
      have here : a.val < text.val.length := by omega
      obtain ⟨b',at_,isB⟩ := Straight.result (Slice.index_usize_spec text a here)
      obtain rfl := same (at_.symm.trans read)
      have split : text.val.drop a.val = b' :: text.val.drop (a.val+1) := by rw [List.drop_eq_getElem_cons here,← isB]
      have take : text.val.take (a.val+1) = text.val.take a.val ++ [b'] := by rw [List.take_succ_eq_append_getElem here,← isB]
      rw [split,parts] at eq
      rcases tested step with ⟨colon,step⟩ | ⟨no,step⟩
      · peel step with s cut
        peel step with l1 push
        peel step with st1 add
        cases same step
        have st_ : st1.val = a.val + 1 := by sum add under (Slice.len text)
        rw [ite_eq_left colon] at eq
        refine ⟨⟨ends,by dsimp only; omega,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
        dsimp only
        rw [← eq,pushed push,isN,st_,List.map_append,List.append_assoc]
        congr 1
        rw [show (text.val.take (a.val+1)).drop (a.val+1) = [] by rw [List.drop_eq_nil_iff,List.length_take]; omega]
        have := (cut_ok cut).2.2
        simp only [List.map_cons,List.map_nil,List.singleton_append,this]
        congr 1
        simp only [Stub.field,List.drop_take]
      · cases same step
        rw [ite_eq_right no] at eq
        refine ⟨⟨ends,by dsimp only; omega,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
        dsimp only
        rw [← eq,isN,take,List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    · peel step with r next
      cases same ((LoopRounds.noNumber a z more).symm.trans next)
      cases same step
  · rintro ⟨⟨a,z⟩,l,st⟩ y ⟨ends,low,high,eq⟩ step
    dsimp only at ends low high eq
    unfold put_folders_loop.body at step
    by_cases more : a.val < z.val
    · obtain ⟨n,isN,go⟩ := LoopRounds.number a z more
      peel step with r next
      cases same (go.symm.trans next)
      peel step with b read
      rcases tested step with ⟨colon,step⟩ | ⟨no,step⟩
      · peel step with s cut
        peel step with l1 push
        peel step with st1 add
        cases same step
      · cases same step
    · peel step with r next
      cases same ((LoopRounds.noNumber a z more).symm.trans next)
      cases same step
      have full : a.val = text.val.length := by omega
      rw [full,List.take_length,List.drop_length,parts] at eq
      exact ⟨by dsimp only; omega,eq⟩

theorem copied {v : Slice Std.U8} {w : alloc.vec.Vec Std.U8} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 v = ok w) : w.val = v.val := by
  obtain ⟨w',run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 v (fun _ _ => rfl))
  rw [same (h.symm.trans run)]
  have is : w'.slice = v := by simpa using is.symm
  exact congrArg Slice.val is

theorem empty_iff {v : Slice Std.U8} {b : Bool} (h : core.slice.Slice.is_empty v = ok b) : b = true ↔ v.val = [] := by
  unfold core.slice.Slice.is_empty at h
  rw [← same h]; simp

theorem entry_ok (host : Host σ) {d d' : DynamicEntries} {nm : Str} {strtab : Slice Std.U8} {x : bald_elf_abi.Dyn} {lld : Bool}
    (run : d.read (σ := σ) nm strtab x lld = ok (.Ok (),d')) : d'.says = d.says.with lld strtab.val x.d_tag.val x.d_val.val := by
  unfold DynamicEntries.read at run
  split at run
  · rename_i tag
    rw [show x.d_tag.val = 0x6ffffffb by rw [tag]; rfl]
    peel run with f mask
    cases same run
    cases same mask
    have bit : (x.d_val &&& bald_elf_types.DF_1_PIE != 0#u64) = x.d_val.val.testBit 27 := by
      rw [bald_elf_types.DF_1_PIE]
      have value : (x.d_val &&& 134217728#u64).val = x.d_val.val &&& 2^27 := by
        show (x.d_val.bv &&& 134217728#64).toNat = _
        rw [BitVec.toNat_and]; rfl
      rw [Nat.and_two_pow] at value
      cases b : x.d_val.val.testBit 27 <;> rw [b] at value
      · have : x.d_val &&& 134217728#u64 = 0#u64 := UScalar.eq_of_val_eq (by rw [value]; rfl)
        simp [this]
      · have : x.d_val &&& 134217728#u64 ≠ 0#u64 := fun h => by rw [h] at value; simp at value
        simp [this]
    simp [DynamicEntries.says,Says.with,bit]
  · rename_i tag
    rw [show x.d_tag.val = 14 by rw [tag]; rfl]
    peel run with o text
    peel run with r give
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      peel run with r1 back
      cases same run
      exact (residual back).elim
    have is := given give
    subst is
    have text := (name_ok host text).2
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    · peel run with w copy
      cases same run
      simp [DynamicEntries.says,Says.with,yes,copied copy,← text]
    · peel run with b blank
      have blank := empty_iff blank
      rcases tested run with ⟨none_,run⟩ | ⟨some_,run⟩
      · cases same run
        simp [Says.with,no,← text,blank.mp none_]
      · peel run with w copy
        cases same run
        have : v.val ≠ [] := fun h => some_ (blank.mpr h)
        simp [DynamicEntries.says,Says.with,copied copy,← text,this]
  · rename_i tag
    rw [show x.d_tag.val = 0x6ffffefc by rw [tag]; rfl]
    peel run with o text
    peel run with r give
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      peel run with r1 back
      cases same run
      exact (residual back).elim
    have is := given give
    subst is
    have text := (name_ok host text).2
    peel run with w push
    cases same run
    simp [DynamicEntries.says,Says.with]
  · rename_i tag
    rw [show x.d_tag.val = 1 by rw [tag]; rfl]
    peel run with o text
    peel run with r give
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      peel run with r1 back
      cases same run
      exact (residual back).elim
    have is := given give
    subst is
    have text := (name_ok host text).2
    peel run with b blank
    have blank := empty_iff blank
    rcases tested run with ⟨none_,run⟩ | ⟨some_,run⟩
    · cases same run
      simp [Says.with,← text,blank.mp none_]
    · peel run with w push
      peel run with w1 push1
      cases same run
      have : v.val ≠ [] := fun h => some_ (blank.mpr h)
      simp [DynamicEntries.says,Says.with,← text,this,pushed push,pushed push1]
  · rename_i tag
    rw [show x.d_tag.val = 29 by rw [tag]; rfl]
    peel run with r give
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      peel run with r1 back
      cases same run
      exact (residual back).elim
    unfold folders at give
    peel give with o text
    have is := given give
    subst is
    have text := (name_ok host text).2
    peel run with w put
    cases same run
    simp [DynamicEntries.says,Says.with,← text,put_folders_ok put]
  · rename_i tag
    rw [show x.d_tag.val = 15 by rw [tag]; rfl]
    peel run with r give
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      peel run with r1 back
      cases same run
      exact (residual back).elim
    unfold folders at give
    peel give with o text
    have is := given give
    subst is
    have text := (name_ok host text).2
    peel run with w put
    cases same run
    simp [DynamicEntries.says,Says.with,← text,put_folders_ok put]
  · rename_i a b c e f g
    cases same run
    have no (n : Int) (t : Std.I64) (h : t.val = n) (k : x.d_tag ≠ t) : x.d_tag.val ≠ n := fun e => k (IScalar.eq_of_val_eq (e.trans h.symm))
    unfold Says.with
    dsimp only
    rw [ite_eq_right (no 0x6ffffffb _ rfl a),ite_eq_right (no 14 _ rfl b),ite_eq_right (no 1 _ rfl e),
      ite_eq_right (no 29 _ rfl f),ite_eq_right (no 15 _ rfl g)]

structure DynOf (l : List Std.U8) (x : bald_elf_abi.Dyn) : Prop where
  tag : x.d_tag.val = (BitVec.ofNat 64 (Stub.unsigned (Stub.field l 0 8))).toInt
  value : x.d_val.val = Stub.unsigned (Stub.field l 8 8)

/-- What the entries before DT_NULL say. -/
def Says.all (s : Says) (lld : Bool) (strings : List Std.U8) (xs : List bald_elf_abi.Dyn) : Says :=
  (xs.takeWhile fun x => x.d_tag.val ≠ 0).foldl (fun s x => s.with lld strings x.d_tag.val x.d_val.val) s

theorem entries_ok (host : Host σ) {nm : Str} {strtab : Slice Std.U8} {lld : Bool} {xs : Slice bald_elf_abi.Dyn} {d d' : DynamicEntries}
    (run : Library.read_dynamic_loop (σ := σ) ⟨xs,0⟩ d nm lld strtab = ok (.Ok (),d')) : d'.says = d.says.all lld strtab.val xs.val := by
  unfold Library.read_dynamic_loop at run
  refine loop_ok (fun x : core.slice.iter.Iter bald_elf_abi.Dyn × DynamicEntries => x.1.slice = xs ∧
      x.2.says.all lld strtab.val (xs.val.drop x.1.i) = d.says.all lld strtab.val xs.val)
    (fun x => xs.val.length - x.1.i) (fun u => u.1 = .Ok () → u.2.says = d.says.all lld strtab.val xs.val) ?_ ?_ _ _
    ⟨rfl,by simp⟩ run rfl
  · rintro ⟨⟨s,i⟩,e⟩ y ⟨same_,eq⟩ step
    dsimp only at same_ eq
    subst same_
    unfold Library.read_dynamic_loop.body at step
    cases rest : s.val.drop i with
    | nil =>
      peel step with r next
      cases same ((LoopRounds.noItem s i rest).symm.trans next)
      cases same step
    | cons x xs =>
      obtain ⟨go,after,_⟩ := LoopRounds.item s i x xs rest
      peel step with r next
      cases same (go.symm.trans next)
      rcases tested step with ⟨_,step⟩ | ⟨some_,step⟩
      · cases same step
      · peel step with r read
        obtain ⟨r,e'⟩ := r
        peel step with cf branch
        obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp branch
        · cases same step
          have tag : x.d_tag.val ≠ 0 := fun h => some_ (IScalar.eq_of_val_eq (by rw [h,bald_elf_types.DT_NULL]; rfl))
          have inside : i < s.val.length := by
            by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
          refine ⟨⟨rfl,?_⟩,by dsimp only; omega⟩
          dsimp only
          rw [after,entry_ok host read,← eq,rest]
          unfold Says.all
          rw [List.takeWhile_cons,ite_eq_left (by simpa using tag),List.foldl_cons]
        · peel step with r1 back
          cases same step
  · rintro ⟨⟨s,i⟩,e⟩ y ⟨same_,eq⟩ step good
    dsimp only at same_ eq
    subst same_
    unfold Library.read_dynamic_loop.body at step
    cases rest : s.val.drop i with
    | nil =>
      peel step with r next
      cases same ((LoopRounds.noItem s i rest).symm.trans next)
      cases same step
      rw [← eq,rest]; rfl
    | cons x xs =>
      obtain ⟨go,after,_⟩ := LoopRounds.item s i x xs rest
      peel step with r next
      cases same (go.symm.trans next)
      rcases tested step with ⟨last,step⟩ | ⟨some_,step⟩
      · cases same step
        have tag : x.d_tag.val = 0 := by rw [last,bald_elf_types.DT_NULL]; rfl
        rw [← eq,rest]
        unfold Says.all
        rw [List.takeWhile_cons,ite_eq_right (by simpa using tag)]; rfl
      · peel step with r read
        obtain ⟨r,e'⟩ := r
        peel step with cf branch
        obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp branch
        · cases same step
        · peel step with r1 back
          cases same step
          subst good
          exact (residual back).elim

/-- What the dynamic section adds to what is known. -/
theorem read_dynamic_ok (host : Host σ) (layout : Casts σ bald_elf_abi.Dyn.Insts.BytemuckPodPod 16 DynOf) {l : Library (σ := σ)}
    {h : bald_elf_abi.Shdr} {d d' : DynamicEntries} (run : l.read_dynamic (σ := σ) h d = ok (.Ok (),d')) :
    ∃ (xs : List bald_elf_abi.Dyn) (strings : List Std.U8) (s : bald_elf_abi.Shdr),
      h.sh_entsize.val = 16 ∧ xs.length * 16 = h.sh_size.val ∧ Table 16 DynOf l.data.val h.sh_offset.val xs ∧
      l.sections.val[h.sh_link.val]? = some s ∧ s.sh_offset.val + s.sh_size.val ≤ l.data.val.length ∧
      (strings = Stub.field l.data.val s.sh_offset.val s.sh_size.val ∨ s.sh_size.val = 0) ∧ strings.getLast? = some 0#u8 ∧
      d'.says = d.says.all l.lld strings xs := by
  unfold Library.read_dynamic at run
  skip run with stride
  peel run with b whole
  need run with yes
  peel run with q quot
  have stride : h.sh_entsize.val = 16 := by
    have : h.sh_entsize.val = (16#u64 : Std.U64).val := by simpa using stride
    rw [this]; rfl
  obtain ⟨z,eq,times⟩ := UScalar.div_spec h.sh_size (y := 16#u64) (by decide)
  rw [eq] at quot
  cases same quot
  have times : q.val = h.sh_size.val / 16 := times
  have whole_ : h.sh_size.val % 16 = 0 := by
    rw [yes] at whole
    simp only [core.num.U64.is_multiple_of,UScalar.is_multiple_of] at whole
    simpa using same whole
  peel run with count cast
  have count_ : count.val = q.val := by rw [← same cast]; exact host.kept q
  peel run with r rows
  peel run with r1 kept
  peel run with cf go
  obtain ⟨xs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    peel run with r2 back
    cases same run
    exact (residual back).elim
  have is := in_context kept
  subst is
  obtain ⟨len,table⟩ := cast_ok host layout rows (by decide)
  peel run with r2 linked
  peel run with cf go
  obtain ⟨strings,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    peel run with r2 back
    cases same run
    exact (residual back).elim
  obtain ⟨s,at_,_,room,are⟩ := linked_ok host linked
  peel run with r3 bound
  peel run with cf go
  obtain ⟨names,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    peel run with r2 back
    cases same run
    exact (residual back).elim
  peel run with it start
  cases same start
  refine ⟨xs.val,names.val,s,stride,by rw [len]; omega,table,at_,room,?_,bounded_last bound,entries_ok host run⟩
  rcases validated bound with h | ⟨h,_⟩
  · exact .inl (h.trans are)
  · right
    have := congrArg List.length (are.symm.trans h)
    simp [Stub.field] at this; omega

#print axioms entry_ok
#print axioms entries_ok
#print axioms read_dynamic_ok

end bald_dynamic
