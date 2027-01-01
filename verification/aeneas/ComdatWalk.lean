import ResolveComdat
import Straight

/-! COMDAT groups of one shard. The walk visits the files in the order in
which they were loaded and keeps the first group of each signature. The
others lose, and a file's mask marks exactly their members. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_comdat
open bald_input_types (ObjectFile ComdatGroup)
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- Aeneas translates numbers of files, groups and sections as plain words. -/
abbrev nat (x : Std.U32) : Nat := x.val

/-! ## The specification -/

/-- What Bald compares for a signature. -/
abbrev Key := Std.U64 × Std.U32

/-- The entries whose key an earlier entry has, in order. -/
def repeated {α : Type} : List Key → List (Key × α) → List α
  | _,[] => []
  | seen,(k,x) :: rest => if k ∈ seen then x :: repeated seen rest else repeated (k :: seen) rest

/-- The keys after a walk. -/
def known {α : Type} : List Key → List (Key × α) → List Key
  | seen,[] => seen
  | seen,(k,_) :: rest => known (if k ∈ seen then seen else k :: seen) rest

/-- An entry loses exactly if an entry before it has the same key. -/
theorem repeated_iff {α : Type} (seen : List Key) (xs : List (Key × α)) (x : α) :
    x ∈ repeated seen xs ↔ ∃ before k after, xs = before ++ (k,x) :: after ∧ (k ∈ seen ∨ ∃ y, (k,y) ∈ before) := by
  induction xs generalizing seen with
  | nil => simp [repeated]
  | cons e rest ih =>
    obtain ⟨k,y⟩ := e
    have later (seen' : List Key) (same : ∀ j, j ∈ seen' ↔ j ∈ seen ∨ j = k) :
        (∃ before j after, rest = before ++ (j,x) :: after ∧ (j ∈ seen' ∨ ∃ z, (j,z) ∈ before)) ↔
          ∃ before j after, (k,y) :: rest = (k,y) :: before ++ (j,x) :: after ∧
            (j ∈ seen ∨ ∃ z, (j,z) ∈ (k,y) :: before) := by
      refine exists_congr fun before => exists_congr fun j => exists_congr fun after => ?_
      simp only [List.cons_append,List.cons.injEq,true_and,same,List.mem_cons,Prod.mk.injEq]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ((h | h) | ⟨z,h⟩)
        · exact .inl h
        · exact .inr ⟨y,.inl ⟨h,rfl⟩⟩
        · exact .inr ⟨z,.inr h⟩
      · rintro (h | ⟨z,⟨h,_⟩ | h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨z,h⟩
    have split : (∃ before j after, (k,y) :: rest = before ++ (j,x) :: after ∧ (j ∈ seen ∨ ∃ z, (j,z) ∈ before)) ↔
        (k ∈ seen ∧ y = x) ∨ ∃ before j after, (k,y) :: rest = (k,y) :: before ++ (j,x) :: after ∧
          (j ∈ seen ∨ ∃ z, (j,z) ∈ (k,y) :: before) := by
      constructor
      · rintro ⟨before,j,after,eq,h⟩
        cases before with
        | nil =>
          simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at eq
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
          exact .inl ⟨by simpa using h,rfl⟩
        | cons b bs =>
          simp only [List.cons_append,List.cons.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact .inr ⟨bs,j,after,rfl,h⟩
      · rintro (⟨h,rfl⟩ | ⟨before,j,after,eq,h⟩)
        · exact ⟨[],k,rest,rfl,.inl h⟩
        · exact ⟨_,j,after,eq,h⟩
    rw [split,repeated]
    split_ifs with h
    · rw [List.mem_cons,ih,later seen fun j => ⟨.inl,fun c => c.elim id fun e => e ▸ h⟩]
      simp [h,eq_comm]
    · rw [ih,later (k :: seen) fun j => by simp [or_comm]]
      simp [h]

private theorem repeated_append {α : Type} (seen : List Key) (xs ys : List (Key × α)) :
    repeated seen (xs ++ ys) = repeated seen xs ++ repeated (known seen xs) ys := by
  induction xs generalizing seen with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k,y⟩ := e
    simp only [List.cons_append,repeated,known]
    split_ifs with h <;> simp [ih]

private theorem known_append {α : Type} (seen : List Key) (xs ys : List (Key × α)) :
    known seen (xs ++ ys) = known (known seen xs) ys := by
  induction xs generalizing seen with
  | nil => rfl
  | cons e rest ih => exact ih _

private theorem repeated_length {α : Type} (seen : List Key) (xs : List (Key × α)) :
    (repeated seen xs).length ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [repeated]
  | cons e rest ih =>
    simp only [repeated,List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih _)

/-- What one group of a file offers. Only GRP_COMDAT groups compete. -/
def claim (f : ObjectFile) (fi : Std.Usize) (gi : bald_input_types.ComdatGroupId) : List (Key × LostGroup) :=
  match f.comdat_groups.val[nat gi]? with
  | some g => if g.comdat then
      [((g.confirm,g.sig_len),⟨(UScalar.cast .U32 fi : Std.U32),
        (f.comdat_bytes.val[nat gi]?).getD bald_input_types.COMDAT_BYTES_UNKNOWN,gi⟩)] else []
  | none => []

/-- The start of a shard in the table of offsets. -/
def bound (f : ObjectFile) (sh : Nat) : Nat := (f.comdat_offsets.val.getD sh 0#u32).val

/-- What a file offers in one shard. -/
def claims (f : ObjectFile) (fi : Std.Usize) (sh : Nat) : List (Key × LostGroup) :=
  ((f.comdat_order.val.take (bound f (sh+1))).drop (bound f sh)).flatMap (claim f fi)

/-- The parser's tables are in range. -/
structure Tables (f : ObjectFile) (sh : Nat) : Prop where
  forward : bound f sh ≤ bound f (sh+1)
  inside : bound f (sh+1) ≤ f.comdat_order.val.length
  groups : ∀ gi ∈ f.comdat_order.val, nat gi < f.comdat_groups.val.length

/-- What the files offer in the order of a walk. -/
def offered (files : Slice ObjectFile) (sh : Nat) (walk : List Std.Usize) : List (Key × LostGroup) :=
  walk.flatMap fun fi => match files.val[fi.val]? with
    | some f => claims f fi sh
    | none => []

/-! ## The walk -/

private theorem visit_exact (f : ObjectFile) (fi : Std.Usize) (gi : bald_input_types.ComdatGroupId)
    (seen : Signatures) (lost : alloc.vec.Vec LostGroup)
    (inside : nat gi < f.comdat_groups.val.length) (room : lost.val.length + (claim f fi gi).length ≤ Std.Usize.max) :
    ∃ next, visit f gi (UScalar.cast .U32 fi : Std.U32) seen lost = ok (known seen (claim f fi gi),next) ∧
      next.val = lost.val ++ repeated seen (claim f fi gi) := by
  obtain ⟨g,read,at_⟩ : ∃ g, Slice.index_usize f.comdat_groups (UScalar.cast .Usize gi) = ok g ∧
      f.comdat_groups.val[nat gi]? = some g := by
    have wide : (UScalar.cast .Usize gi).val = nat gi := by simp
    obtain ⟨g,run,is⟩ := Straight.result (Slice.index_usize_spec f.comdat_groups (UScalar.cast .Usize gi)
      (by rw [wide]; exact inside))
    refine ⟨g,run,?_⟩
    simp only [is,wide]
    exact List.getElem?_eq_getElem inside
  have place : bald_input_types.ComdatGroupId.index gi = ok (UScalar.cast .Usize gi) := rfl
  have claimed : claim f fi gi = if g.comdat then
      [((g.confirm,g.sig_len),⟨(UScalar.cast .U32 fi : Std.U32),
        (f.comdat_bytes.val[nat gi]?).getD bald_input_types.COMDAT_BYTES_UNKNOWN,gi⟩)] else [] := by
    rw [claim,at_]
  rw [claimed] at room ⊢
  rw [visit,place,bind_ok,read,bind_ok]
  cases comdat : g.comdat with
  | false => exact ⟨lost,by simp [known],by simp [repeated]⟩
  | true =>
    by_cases old : (g.confirm,g.sig_len) ∈ seen
    · obtain ⟨next,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec lost
        (⟨(UScalar.cast .U32 fi : Std.U32),(f.comdat_bytes.val[nat gi]?).getD
          bald_input_types.COMDAT_BYTES_UNKNOWN,gi⟩ : LostGroup) (by simp [comdat] at room ⊢; omega))
      have bytes : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) f.comdat_bytes
          (UScalar.cast .Usize gi) = ok (f.comdat_bytes.val[nat gi]?) := by
        simp [core.slice.Slice.get,core.slice.index.Usize.get]
      refine ⟨next,?_,by simpa [repeated,old] using is⟩
      simp only [ite_true,Signatures.repeats,bind_ok,old,decide_true,known,uncurry,bytes]
      cases which : f.comdat_bytes.val[nat gi]? <;> simp only [which,Option.getD] at run <;> simp [run]
    · exact ⟨lost,by simp [Signatures.repeats,old,known],by simp [repeated,old]⟩

/-! Both loops count up through a range. -/

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private abbrev groups_loop (f : ObjectFile) (fi : Std.Usize) (iter : core.ops.range.Range Std.Usize) (seen : Signatures)
    (lost : alloc.vec.Vec LostGroup) :=
  walk_file_loop iter seen () lost f.name f.cache_record f.data f.e_machine f.elf32 f.big_endian f.e_flags
    f.origin f.name_flags f.section_features f.common_storage f.has_deplibs f.attributes_section f.sections f.shstrtab
    f.symbols f.strtab f.shndx_ext f.first_global f.local_frames f.relas f.lazy_relas f.storage f.alloc_rela_count f.comdat_groups
    f.comdat_order f.comdat_offsets f.comdat_bytes f.gsym_meta f.sec_name_lens f.sec_class f.copied_bytes
    f.section_sizes f.merge_bytes f.versioned_globals f.symbol_features f.has_merge_symbol f.may_have_link_order
    f.unknown_alloc_type f.nonalloc_relocations f.link_order_sections f.version_codes f.place_hints f.decompressed
    (UScalar.cast .U32 fi : Std.U32)

private abbrev groups_body (f : ObjectFile) (fi : Std.Usize) (iter : core.ops.range.Range Std.Usize) (seen : Signatures)
    (lost : alloc.vec.Vec LostGroup) :=
  walk_file_loop.body f.name f.cache_record f.data f.e_machine f.elf32 f.big_endian f.e_flags
    f.origin f.name_flags f.section_features f.common_storage f.has_deplibs f.attributes_section f.sections f.shstrtab
    f.symbols f.strtab f.shndx_ext f.first_global f.local_frames f.relas f.lazy_relas f.storage f.alloc_rela_count f.comdat_groups
    f.comdat_order f.comdat_offsets f.comdat_bytes f.gsym_meta f.sec_name_lens f.sec_class f.copied_bytes
    f.section_sizes f.merge_bytes f.versioned_globals f.symbol_features f.has_merge_symbol f.may_have_link_order
    f.unknown_alloc_type f.nonalloc_relocations f.link_order_sections f.version_codes f.place_hints f.decompressed
    (UScalar.cast .U32 fi : Std.U32) iter seen () lost

private theorem shard_groups (f : ObjectFile) (fi : Std.Usize) (n : Nat) (lo hi : Std.Usize) (left : hi.val - lo.val = n)
    (inside : hi.val ≤ f.comdat_order.val.length)
    (tables : ∀ gi ∈ f.comdat_order.val, nat gi < f.comdat_groups.val.length)
    (seen : Signatures) (lost : alloc.vec.Vec LostGroup)
    (room : lost.val.length + (((f.comdat_order.val.take hi.val).drop lo.val).flatMap (claim f fi)).length ≤ Std.Usize.max) :
    ∃ next, groups_loop f fi ⟨lo,hi⟩ seen lost =
        ok (known seen (((f.comdat_order.val.take hi.val).drop lo.val).flatMap (claim f fi)),(),next) ∧
      next.val = lost.val ++ repeated seen (((f.comdat_order.val.take hi.val).drop lo.val).flatMap (claim f fi)) := by
  induction n generalizing lo seen lost with
  | zero =>
    have empty : (f.comdat_order.val.take hi.val).drop lo.val = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_take]; omega)
    refine ⟨lost,?_,by simp [empty,repeated]⟩
    rw [groups_loop,walk_file_loop,loop.eq_def]
    simp only [walk_file_loop.body,stop lo hi (by omega),bind_ok,uncurry,empty]
    rfl
  | succ n ih =>
    have here : lo.val < hi.val := by omega
    obtain ⟨j,val,step⟩ := advance lo hi here
    obtain ⟨gi,read,is⟩ := Straight.result (Slice.index_usize_spec f.comdat_order lo (Nat.lt_of_lt_of_le here inside))
    have cut : (f.comdat_order.val.take hi.val).drop lo.val = gi :: (f.comdat_order.val.take hi.val).drop j.val := by
      rw [val,List.drop_eq_getElem_cons (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨here,by omega⟩),is]
      simp
    rw [cut] at room ⊢
    simp only [List.flatMap_cons,List.length_append] at room ⊢
    have member : nat gi < f.comdat_groups.val.length := tables gi (by rw [is]; exact List.getElem_mem _)
    obtain ⟨mid,run,went⟩ := visit_exact f fi gi seen lost member (by omega)
    have short := repeated_length seen (claim f fi gi)
    obtain ⟨next,rest,last⟩ := ih j (by omega) (known seen (claim f fi gi)) mid (by rw [went,List.length_append]; omega)
    refine ⟨next,?_,by rw [last,went,repeated_append,List.append_assoc]⟩
    have one : groups_body f fi ⟨lo,hi⟩ seen lost = ok (cont (⟨j,hi⟩,known seen (claim f fi gi),(),mid)) := by
      simp only [groups_body,walk_file_loop.body,step,bind_ok,uncurry,Ahead.step,read]
      erw [run]
      rw [bind_ok]
      rfl
    rw [known_append,← rest,groups_loop,walk_file_loop,loop.eq_def]
    dsimp only [groups_body] at one ⊢
    rw [one,bind_ok]
    rfl

private theorem next_fits (sh : Std.Usize) (small : sh.val < 16) : sh.val + (1#usize : Std.Usize).val ≤ Std.Usize.max := by
  scalar_tac

private theorem number_exact (fi : Std.Usize) (small : fi.val ≤ Std.U32.max) :
    bald_input_types.FileId.from_usize_unchecked fi = ok (UScalar.cast .U32 fi : Std.U32) := by
  have low : fi ≤ UScalar.cast .Usize core.num.U32.MAX := by
    simp
    exact small.trans_eq (by rw [U32.max_eq,U32.rMax])
  simp only [bald_input_types.FileId.from_usize_unchecked,lift,bind_ok,Straight.holds _ low]

private theorem file_exact (files : Slice ObjectFile) (fi sh : Std.Usize) (f : ObjectFile) (at_ : files.val[fi.val]? = some f)
    (small : sh.val < 16)
    (few : files.val.length ≤ Std.U32.max) (tables : Tables f sh.val) (seen : Signatures) (lost : alloc.vec.Vec LostGroup)
    (room : lost.val.length + (claims f fi sh.val).length ≤ Std.Usize.max) :
    ∃ next, walk_file files fi sh seen () lost = ok (known seen (claims f fi sh.val),(),next) ∧
      next.val = lost.val ++ repeated seen (claims f fi sh.val) := by
  obtain ⟨here,is⟩ := List.getElem?_eq_some_iff.mp at_
  obtain ⟨g,run,same⟩ := Straight.result (Slice.index_usize_spec files fi here)
  have : g = f := by rw [same]; exact is
  subst this
  have width : g.comdat_offsets.val.length = 17 := g.comdat_offsets.property
  obtain ⟨up,plus,wraps,upval⟩ := Straight.plusSize sh 1#usize (next_fits sh small)
  have upval : up.val = sh.val + 1 := upval
  have entry (k : Std.Usize) (h : k.val < 17) : ∃ w : Std.U32, Array.index_usize g.comdat_offsets k = ok w ∧ w.val = bound g k.val := by
    obtain ⟨w,run,is⟩ := Straight.result (Array.index_usize_spec g.comdat_offsets k (h.trans_eq width.symm))
    refine ⟨w,run,?_⟩
    rw [is,bound,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [width]; exact h)]
    rfl
  obtain ⟨a,reada,vala⟩ := entry sh (by omega)
  obtain ⟨b,readb,valb⟩ := entry up (by omega)
  rw [upval] at valb
  have low : (UScalar.cast .Usize a).val = bound g sh.val := by rw [← vala]; simp
  have high : (UScalar.cast .Usize b).val = bound g (sh.val+1) := by rw [← valb]; simp
  obtain ⟨next,went,out⟩ := shard_groups g fi _ (UScalar.cast .Usize a) (UScalar.cast .Usize b) rfl
    (by rw [high]; exact tables.inside) tables.groups seen lost (by rw [low,high]; exact room)
  rw [low,high] at went out
  refine ⟨next,?_,out⟩
  have number := number_exact fi ((Nat.le_of_lt here).trans few)
  simp only [walk_file,run,number,reada,plus,wraps,readb,lift,bind_ok]
  exact went

/-- The order of a walk: a given one, or that of the files. -/
def turns (files : Slice ObjectFile) (read_order : Slice Std.Usize) : List Std.Usize :=
  if read_order.val = [] then (List.finRange files.val.length).map fun i =>
    UScalar.ofNatCore i.val (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_lt i.isLt) files.property) (by scalar_tac))
  else read_order.val

private theorem turns_length (files : Slice ObjectFile) (read_order : Slice Std.Usize)
    (full : read_order.val = [] ∨ read_order.val.length = files.val.length) :
    (turns files read_order).length = files.val.length := by
  unfold turns
  split_ifs with h
  · simp
  · exact full.resolve_left h

private theorem visited_exact (files : Slice ObjectFile) (read_order : Slice Std.Usize)
    (full : read_order.val = [] ∨ read_order.val.length = files.val.length) (k : Std.Usize) (h : k.val < files.val.length) :
    ∃ fi, visited read_order k = ok fi ∧ (turns files read_order)[k.val]? = some fi := by
  unfold visited turns
  by_cases none_ : read_order.val = []
  · refine ⟨k,?_,?_⟩
    · simp [core.slice.Slice.is_empty,none_]
    · simp [none_,h]
      apply UScalar.eq_of_val_eq
      rfl
  · obtain ⟨fi,run,is⟩ := Straight.result (Slice.index_usize_spec read_order k
      (h.trans_eq (full.resolve_left none_).symm))
    refine ⟨fi,?_,?_⟩
    · simp [core.slice.Slice.is_empty,none_,run]
    · simp only [none_,ite_false,is]
      exact List.getElem?_eq_getElem _

private theorem files_exact (files : Slice ObjectFile) (read_order : Slice Std.Usize) (sh : Std.Usize) (small : sh.val < 16)
    (few : files.val.length ≤ Std.U32.max)
    (full : read_order.val = [] ∨ read_order.val.length = files.val.length)
    (inside : ∀ fi ∈ turns files read_order, fi.val < files.val.length)
    (tables : ∀ f ∈ files.val, Tables f sh.val) (n : Nat) (lo hi : Std.Usize) (left : hi.val - lo.val = n)
    (count : hi.val = files.val.length) (seen : Signatures) (lost : alloc.vec.Vec LostGroup)
    (room : lost.val.length + (offered files sh.val ((turns files read_order).drop lo.val)).length ≤ Std.Usize.max) :
    ∃ next, walk_shard_loop ⟨lo,hi⟩ files read_order sh seen () lost =
        ok (known seen (offered files sh.val ((turns files read_order).drop lo.val)),(),next) ∧
      next.val = lost.val ++ repeated seen (offered files sh.val ((turns files read_order).drop lo.val)) := by
  have total := turns_length files read_order full
  induction n generalizing lo seen lost with
  | zero =>
    have empty : (turns files read_order).drop lo.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨lost,?_,by simp [empty,offered,repeated]⟩
    rw [walk_shard_loop,loop.eq_def]
    simp only [walk_shard_loop.body,stop lo hi (by omega),bind_ok,uncurry,empty]
    rfl
  | succ n ih =>
    have here : lo.val < hi.val := by omega
    obtain ⟨j,val,step⟩ := advance lo hi here
    obtain ⟨fi,pick,place⟩ := visited_exact files read_order full lo (by omega)
    obtain ⟨bounded,is⟩ := List.getElem?_eq_some_iff.mp place
    have cut : (turns files read_order).drop lo.val = fi :: (turns files read_order).drop j.val := by
      rw [val,List.drop_eq_getElem_cons bounded,is]
    have mem : fi ∈ turns files read_order := by rw [← is]; exact List.getElem_mem _
    have within := inside fi mem
    have at_ := List.getElem?_eq_getElem within
    have both : offered files sh.val (fi :: (turns files read_order).drop j.val) =
        claims (files.val[fi.val]'within) fi sh.val ++ offered files sh.val ((turns files read_order).drop j.val) := by
      simp [offered,at_]
    rw [cut,both] at room ⊢
    rw [List.length_append] at room
    obtain ⟨mid,run,went⟩ := file_exact files fi sh _ at_ small few (tables _ (List.getElem_mem _)) seen lost (by omega)
    have short := repeated_length seen (claims (files.val[fi.val]'within) fi sh.val)
    obtain ⟨next,rest,last⟩ := ih j (by omega) (known seen (claims (files.val[fi.val]'within) fi sh.val)) mid
      (by rw [went,List.length_append]; omega)
    refine ⟨next,?_,by rw [last,went,repeated_append,List.append_assoc]⟩
    have one : walk_shard_loop.body files read_order sh ⟨lo,hi⟩ seen () lost =
        ok (cont (⟨j,hi⟩,known seen (claims (files.val[fi.val]'within) fi sh.val),(),mid)) := by
      simp only [walk_shard_loop.body,step,bind_ok,uncurry,pick,run]
    rw [known_append,← rest,walk_shard_loop,loop.eq_def]
    dsimp only
    rw [one,bind_ok]
    rfl

/-- The losers of one shard, for any files and any order in which they are
visited. `repeated_iff` says which groups these are. -/
theorem walk_exact (files : Slice ObjectFile) (read_order : Slice Std.Usize) (sh : Std.Usize) (small : sh.val < 16)
    (few : files.val.length ≤ Std.U32.max)
    (full : read_order.val = [] ∨ read_order.val.length = files.val.length)
    (inside : ∀ fi ∈ turns files read_order, fi.val < files.val.length)
    (tables : ∀ f ∈ files.val, Tables f sh.val) (lost : alloc.vec.Vec LostGroup)
    (room : lost.val.length + (offered files sh.val (turns files read_order)).length ≤ Std.Usize.max) :
    ∃ seen next, walk_shard files read_order sh [] () lost = ok (seen,(),next) ∧
      next.val = lost.val ++ repeated [] (offered files sh.val (turns files read_order)) := by
  have run := files_exact files read_order sh small few full inside tables _ 0#usize (Slice.len files) rfl
    (by simp) [] lost (by simpa using room)
  obtain ⟨next,went,out⟩ := run
  simp only [show (0#usize : Std.Usize).val = 0 from rfl,List.drop_zero] at went out
  exact ⟨_,next,went,out⟩

/-! ## The mask of one file -/

/-- The sections that a group lists. -/
def members (groups : Slice ComdatGroup) (lost : LostGroup) : List Nat :=
  ((groups.val[nat lost.group]?).map fun g => g.members.val.map nat).getD []

private theorem members_exact (mask : Slice Bool) (sections : Slice bald_input_types.SectionId) (k : Nat) :
    ∃ out, mark_members_loop ⟨sections,k⟩ mask = ok (decide (∀ s ∈ sections.val.drop k, nat s < mask.val.length),out) ∧
      out.val.length = mask.val.length ∧
      ((∀ s ∈ sections.val.drop k, nat s < mask.val.length) → ∀ i, i < mask.val.length →
        out.val.getD i false = (mask.val.getD i false || decide (i ∈ (sections.val.drop k).map nat))) := by
  by_cases more : k < sections.val.length
  · have cut := List.drop_eq_getElem_cons more
    have next : core.slice.iter.IteratorSliceIter.next ⟨sections,k⟩ = ok (some sections.val[k],⟨sections,k+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]
      rfl
    have number : bald_input_types.SectionId.index sections.val[k] = ok (UScalar.cast .Usize sections.val[k]) := rfl
    have wide : (UScalar.cast .Usize sections.val[k]).val = nat sections.val[k] := by simp
    by_cases fits : nat sections.val[k] < mask.val.length
    · obtain ⟨mask',put,is⟩ := Straight.result (Slice.update_spec mask (UScalar.cast .Usize sections.val[k]) true
        (by rw [wide]; exact fits))
      obtain ⟨out,run,size,bits⟩ := members_exact mask' sections (k+1)
      have same : mask'.val.length = mask.val.length := by rw [is]; simp
      rw [same] at run size bits
      refine ⟨out,?_,size,fun all i hi => ?_⟩
      · have low : ¬ (UScalar.cast .Usize sections.val[k]) ≥ Slice.len mask := by
          simp only [ge_iff_le,UScalar.le_equiv,wide,Slice.len_val]; exact Nat.not_le_of_lt fits
        have one : mark_members_loop.body ⟨sections,k⟩ mask = ok (cont (⟨sections,k+1⟩,mask')) := by
          simp only [mark_members_loop.body,next,bind_ok,uncurry,number,low,ite_false,put]
        rw [cut]
        simp only [List.forall_mem_cons,fits,true_and]
        rw [← run,mark_members_loop,loop.eq_def]
        dsimp only
        rw [one,bind_ok]
        rfl
      · rw [cut] at all ⊢
        rw [bits (fun s m => all s (List.mem_cons_of_mem _ m)) i hi,is]
        simp only [Slice.set_val_eq,List.getD_eq_getElem?_getD,List.getElem?_set,wide,List.map_cons,List.mem_cons]
        by_cases e : nat sections.val[k] = i
        · subst e; simp [fits]
        · simp [e,Ne.symm e]
    · refine ⟨mask,?_,rfl,fun all => absurd (all sections.val[k] (cut ▸ List.mem_cons_self)) fits⟩
      rw [mark_members_loop,loop.eq_def]
      have high : (UScalar.cast .Usize sections.val[k]) ≥ Slice.len mask := by
        simp only [ge_iff_le,UScalar.le_equiv,wide,Slice.len_val]; exact Nat.le_of_not_lt fits
      simp only [mark_members_loop.body,next,bind_ok,uncurry,number,high,ite_true]
      have : ¬ ∀ s ∈ sections.val.drop k, nat s < mask.val.length := fun all => fits (all _ (cut ▸ List.mem_cons_self))
      simp only [this,decide_false]
  · have empty : sections.val.drop k = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨mask,?_,rfl,by simp [empty]⟩
    rw [mark_members_loop,loop.eq_def]
    simp [mark_members_loop.body,core.slice.iter.IteratorSliceIter.next,more]
    simp [empty]
termination_by sections.val.length - k

/-- The losing groups of one file, shard after shard. -/
def own (losers : List (alloc.vec.Vec LostGroup)) (file : Std.U32) : List LostGroup :=
  losers.flatMap fun shard => shard.val.filter fun l => (show Std.U32 from l.file) = file

/-- The mask after these groups. A file without a losing group has none. -/
def Marks (groups : Slice ComdatGroup) (sections : Nat) (done : List LostGroup) : Option (alloc.vec.Vec Bool) → Prop
  | none => done = []
  | some mask => done ≠ [] ∧ mask.val.length = sections ∧ ∀ i < sections,
      mask.val.getD i false = decide (∃ l ∈ done, i ∈ members groups l)

/-- The bytes that the file no longer copies, unless a group's are unknown. -/
def saved (done : List LostGroup) : Option Nat :=
  if ∀ l ∈ done, l.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN then some (done.map (·.bytes.val)).sum else none

private theorem saved_append (done : List LostGroup) (l : LostGroup) : saved (done ++ [l]) =
    if l.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN then (saved done).map (· + l.bytes.val) else none := by
  have both : (∀ x ∈ done ++ [l], x.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN) ↔
      (∀ x ∈ done, x.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN) ∧ l.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN := by
    simp only [List.forall_mem_append,List.forall_mem_singleton]
  unfold saved
  rw [ite_congr (propext both) (fun _ => rfl) (fun _ => rfl)]
  by_cases a : ∀ x ∈ done, x.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN
  · by_cases b : l.bytes ≠ bald_input_types.COMDAT_BYTES_UNKNOWN
    · rw [ite_eq_left ⟨a,b⟩,ite_eq_left b,ite_eq_left a]; simp
    · rw [ite_eq_right fun h => b h.2,ite_eq_right b]
  · rw [ite_eq_right fun h => a h.1,ite_eq_right a]; simp

private theorem bytes_exact (done : List LostGroup) (l : LostGroup) (dropped : Option Std.U64)
    (so : dropped.map (·.val) = saved done) (room : ((done ++ [l]).map (·.bytes.val)).sum ≤ Std.U64.max) :
    ∃ next, add_bytes dropped l.bytes = ok next ∧ next.map (·.val) = saved (done ++ [l]) := by
  rw [saved_append]
  cases dropped with
  | none => exact ⟨none,rfl,by simp [← so]⟩
  | some sum =>
    simp only [Option.map_some] at so
    by_cases known_ : l.bytes = bald_input_types.COMDAT_BYTES_UNKNOWN
    · exact ⟨none,by simp [add_bytes,known_],by simp [known_]⟩
    · have total : sum.val = (done.map (·.bytes.val)).sum := by
        unfold saved at so
        split_ifs at so
        exact Option.some.inj so
      have wide : (core.convert.num.FromU64U32.from l.bytes).val = l.bytes.val := by simp
      obtain ⟨z,plus,wraps,val⟩ := Straight.plus64 sum (core.convert.num.FromU64U32.from l.bytes)
        (by rw [wide,total]; simpa using room)
      refine ⟨some z,by simp [add_bytes,known_,lift,plus,wraps],?_⟩
      have val : z.val = sum.val + (core.convert.num.FromU64U32.from l.bytes).val := val
      simp [known_,← so,val]

private theorem mark_exact (groups : Slice ComdatGroup) (sections : Std.Usize) (done : List LostGroup) (l : LostGroup)
    (mask : Option (alloc.vec.Vec Bool)) (so : Marks groups sections.val done mask) (inside : nat l.group < groups.val.length) :
    ∃ next, mark_group mask sections groups l.group = ok (decide (∀ s ∈ members groups l, s < sections.val),next) ∧
      ((∀ s ∈ members groups l, s < sections.val) → Marks groups sections.val (done ++ [l]) next) := by
  obtain ⟨start,fresh,size,bits⟩ : ∃ start : alloc.vec.Vec Bool,
      (if core.option.Option.is_none mask then do
          let v ← alloc.vec.from_elem_global core.clone.CloneBool false sections
          ok (some v)
        else ok mask) = ok (some start) ∧ start.val.length = sections.val ∧
      ∀ i < sections.val, start.val.getD i false = decide (∃ x ∈ done, i ∈ members groups x) := by
    cases mask with
    | none =>
      obtain ⟨v,run,val,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false sections rfl)
      have val : v.val = List.replicate sections.val false := val
      have nothing : done = [] := so
      exact ⟨v,by simp [run],by simp [val],fun i h => by simp [val,nothing,h]⟩
    | some mask => exact ⟨mask,by simp,so.2.1,so.2.2⟩
  have wide : (UScalar.cast .Usize l.group).val = nat l.group := by simp
  obtain ⟨g,read,is⟩ := Straight.result (Slice.index_usize_spec groups (UScalar.cast .Usize l.group) (wide.trans_lt inside))
  have listed : members groups l = g.members.val.map nat := by
    have : groups.val[nat l.group]? = some g := by
      simp only [is,wide]
      exact List.getElem?_eq_getElem inside
    simp [members,this]
  obtain ⟨out,run,same,marked⟩ := members_exact start.slice g.members 0
  have place : bald_input_types.ComdatGroupId.index l.group = ok (UScalar.cast .Usize l.group) := rfl
  refine ⟨some ⟨out⟩,?_,fun all => ⟨by simp,?_,fun i h => ?_⟩⟩
  · unfold mark_group
    dsimp only
    rw [fresh,bind_ok]
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry,place,read]
    have all : (∀ s ∈ g.members.val.drop 0, nat s < start.slice.val.length) ↔ ∀ s ∈ members groups l, s < sections.val := by
      rw [listed,List.drop_zero,show start.slice.val.length = sections.val from size]
      simp
    have went : mark_members start.slice g.members = ok (decide (∀ s ∈ members groups l, s < sections.val),out) := by
      rw [← decide_eq_decide.mpr all,← run,mark_members]
      simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    rw [went,bind_ok]
    rfl
  · exact same.trans size
  · have fits : ∀ s ∈ g.members.val.drop 0, nat s < start.slice.val.length := by
      rw [listed] at all
      rw [List.drop_zero,show start.slice.val.length = sections.val from size]
      simpa using all
    have bit := marked fits i (by rw [show start.slice.val.length = sections.val from size]; exact h)
    refine bit.trans ?_
    rw [show start.slice.val.getD i false = _ from bits i h,List.drop_zero,← listed]
    simp [or_and_right,exists_or]

private theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem below (v : alloc.vec.Vec LostGroup) (k : Std.Usize) :
    k < Slice.len (alloc.vec.Vec.deref v) ↔ k.val < v.val.length := by
  rw [UScalar.lt_equiv,Slice.len_val,Slice.length,deref_val]

/-- The rest of a file's groups in one shard, from this position on. -/
def rest (shard : List LostGroup) (file : Std.U32) (k : Nat) : List LostGroup :=
  (shard.drop k).takeWhile fun l => (show Std.U32 from l.file) = file

private theorem shard_exact (groups : Slice ComdatGroup) (sections : Std.Usize) (file : Std.U32) (shard : alloc.vec.Vec LostGroup)
    (n : Nat) (k : Std.Usize) (left : shard.val.length - k.val = n) (done : List LostGroup) (mask : Option (alloc.vec.Vec Bool))
    (dropped : Option Std.U64) (so : Marks groups sections.val done mask) (sum : dropped.map (·.val) = saved done)
    (inside : ∀ l ∈ rest shard.val file k.val, nat l.group < groups.val.length)
    (room : ((done ++ rest shard.val file k.val).map (·.bytes.val)).sum ≤ Std.U64.max) :
    ∃ mask' dropped' stop failed, file_mask_loop0_loop0 file groups sections mask dropped shard k = ok (mask',dropped',stop,failed) ∧
      (failed = true ↔ ∃ l ∈ rest shard.val file k.val, ∃ s ∈ members groups l, sections.val ≤ s) ∧
      (failed = false → stop.val = k.val + (rest shard.val file k.val).length ∧
        Marks groups sections.val (done ++ rest shard.val file k.val) mask' ∧
        dropped'.map (·.val) = saved (done ++ rest shard.val file k.val)) := by
  induction n generalizing k done mask dropped with
  | zero =>
    have empty : rest shard.val file k.val = [] := by rw [rest,List.drop_eq_nil_of_le (by omega)]; rfl
    refine ⟨mask,dropped,k,false,?_,by simp [empty],fun _ => by simpa [empty] using ⟨so,sum⟩⟩
    have none_ : lost_by (alloc.vec.Vec.deref shard) k file = ok none := by
      have : ¬ k < Slice.len (alloc.vec.Vec.deref shard) := by rw [below]; omega
      simp [lost_by,this]
    rw [file_mask_loop0_loop0,loop.eq_def]
    dsimp only
    simp only [file_mask_loop0_loop0.body,none_,bind_ok]
  | succ n ih =>
    have here : k.val < shard.val.length := by omega
    have less := (below shard k).mpr here
    obtain ⟨l,read,is⟩ := Straight.result (Slice.index_usize_spec (alloc.vec.Vec.deref shard) k (by rw [Slice.length,deref_val]; exact here))
    have cut : shard.val.drop k.val = l :: shard.val.drop (k.val+1) := by
      rw [List.drop_eq_getElem_cons here,is]
      simp [alloc.vec.Vec.deref]
    by_cases mine : (show Std.U32 from l.file) = file
    · have some_ : lost_by (alloc.vec.Vec.deref shard) k file = ok (some l) := by
        simp [lost_by,less,read,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,mine]
      have split : rest shard.val file k.val = l :: rest shard.val file (k.val+1) := by
        simp [rest,cut,mine]
      rw [split] at inside room ⊢
      obtain ⟨dropped',add,sum'⟩ := bytes_exact done l dropped sum (by
        simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at room ⊢
        omega)
      obtain ⟨mask',mark,so'⟩ := mark_exact groups sections done l mask so (inside l List.mem_cons_self)
      by_cases fits : ∀ s ∈ members groups l, s < sections.val
      · obtain ⟨j,plus,wraps,val⟩ := Straight.plusSize k 1#usize (by
          have := shard.property
          have : (1#usize : Std.Usize).val = 1 := rfl
          omega)
        have val : j.val = k.val + 1 := val
        obtain ⟨mask'',dropped'',stop,failed,run,bad,good⟩ := ih j (by omega) (done ++ [l]) mask' dropped' (so' fits) sum'
          (by rw [val]; exact fun x m => inside x (List.mem_cons_of_mem _ m)) (by rw [val]; simpa using room)
        rw [val] at bad good
        refine ⟨mask'',dropped'',stop,failed,?_,?_,?_⟩
        · have one : file_mask_loop0_loop0.body file groups sections shard mask dropped k = ok (cont (mask',dropped',j)) := by
            rw [decide_eq_true fits] at mark
            simp only [file_mask_loop0_loop0.body,some_,bind_ok,add,mark,uncurry,plus,wraps,lift,ite_true]
          rw [← run,file_mask_loop0_loop0,loop.eq_def]
          dsimp only
          rw [one,bind_ok]
          rfl
        · rw [bad]
          simp only [List.mem_cons,exists_eq_or_imp]
          exact ⟨.inr,fun h => h.resolve_left fun ⟨s,m,le⟩ => absurd (fits s m) (Nat.not_lt.mpr le)⟩
        · intro ok_
          obtain ⟨end_,marks⟩ := good ok_
          refine ⟨by rw [List.length_cons]; omega,by simpa using marks⟩
      · refine ⟨mask',dropped',k,true,?_,?_,nofun⟩
        · have one : file_mask_loop0_loop0.body file groups sections shard mask dropped k = ok (.done (mask',dropped',k,true)) := by
            rw [decide_eq_false fits] at mark
            simp only [file_mask_loop0_loop0.body,some_,bind_ok,add,mark,uncurry,Bool.false_eq_true,ite_false]
          rw [file_mask_loop0_loop0,loop.eq_def]
          dsimp only
          rw [one,bind_ok]
        · simp only [true_iff]
          simp only [not_forall,Nat.not_lt] at fits
          obtain ⟨s,m,le⟩ := fits
          exact ⟨l,List.mem_cons_self,s,m,le⟩
    · have none_ : lost_by (alloc.vec.Vec.deref shard) k file = ok none := by
        simp [lost_by,less,read,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,mine]
      have empty : rest shard.val file k.val = [] := by simp [rest,cut,mine]
      refine ⟨mask,dropped,k,false,?_,by simp [empty],fun _ => by simpa [empty] using ⟨so,sum⟩⟩
      rw [file_mask_loop0_loop0,loop.eq_def]
      dsimp only
      simp only [file_mask_loop0_loop0.body,none_,bind_ok]

/-- The first place in a sorted shard belonging to file `n` or later. -/
def start (shard : List LostGroup) (n : Nat) : Nat :=
  (shard.filter fun x => decide (nat x.file < n)).length

private theorem next_start (shard : List LostGroup) (file : Std.U32) :
    start shard (file.val + 1) = start shard file.val +
        (shard.filter fun l => (show Std.U32 from l.file) = file).length := by
  induction shard with
  | nil => rfl
  | cons l tail ih =>
    have same : (show Std.U32 from l.file) = file ↔ nat l.file = file.val :=
      ⟨fun h => congrArg _ h,fun h => UScalar.eq_of_val_eq h⟩
    unfold start at *
    simp only [List.filter_cons,same,decide_eq_true_eq] at ih ⊢
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The losers of a shard are sorted by file, so the search finds the first of a file's groups. -/
private theorem first_exact (shard : List LostGroup) (file : Std.U32)
    (sorted : shard.Pairwise fun a b => nat a.file ≤ nat b.file) :
    ∃ cut ≤ shard.length, (∀ i (h : i < shard.length), decide (nat shard[i].file < file.val) = decide (i < cut)) ∧
      cut = start shard file.val ∧
      rest shard file cut = shard.filter fun l => (show Std.U32 from l.file) = file := by
  induction shard with
  | nil => exact ⟨0,Nat.le_refl _,by simp,rfl,rfl⟩
  | cons l tail ih =>
    have whole := sorted
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    have same (x : LostGroup) : (show Std.U32 from x.file) = file ↔ nat x.file = file.val :=
      ⟨fun h => congrArg _ h,fun h => UScalar.eq_of_val_eq h⟩
    by_cases low : nat l.file < file.val
    · obtain ⟨cut,le,parts,at_,all⟩ := ih sorted
      refine ⟨cut+1,Nat.succ_le_succ le,?_,?_,?_⟩
      · rintro (_ | i) h
        · simpa using low
        · simpa using parts i (by simpa using h)
      · simp [start,low,at_]
      · have other : ¬ (show Std.U32 from l.file) = file := fun h => by have := (same l).mp h; omega
        rw [List.filter_cons_of_neg (by simpa using other),← all]
        rfl
    · have high (x : LostGroup) (m : x ∈ l :: tail) : file.val ≤ nat x.file := by
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := first x m; omega
      refine ⟨0,Nat.zero_le _,fun i h => ?_,?_,?_⟩
      · have := high _ (List.getElem_mem h)
        simp only [Nat.not_lt_zero,decide_false,decide_eq_false_iff_not]
        omega
      · suffices (l :: tail).filter (fun x => decide (nat x.file < file.val)) = [] by
          simp [start,this]
        rw [List.filter_eq_nil_iff]
        intro x m
        simp [Nat.not_lt.mpr (high x m)]
      · rw [rest,List.drop_zero]
        clear ih
        generalize l :: tail = xs at high whole
        clear first sorted low
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          obtain ⟨before,after⟩ := List.pairwise_cons.mp whole
          by_cases mine : (show Std.U32 from x.file) = file
          · rw [List.takeWhile_cons_of_pos (by simpa using mine),List.filter_cons_of_pos (by simpa using mine)]
            exact congrArg _ (ih (fun y m => high y (List.mem_cons_of_mem _ m)) after)
          · rw [List.takeWhile_cons_of_neg (by simpa using mine),List.filter_cons_of_neg (by simpa using mine)]
            symm
            rw [List.filter_eq_nil_iff]
            intro y m
            have a := high x List.mem_cons_self
            have b := before y m
            have c : ¬ nat x.file = file.val := fun h => mine ((same x).mpr h)
            have d : ¬ (show Std.U32 from y.file) = file := fun h => by have := (same y).mp h; omega
            simpa using d

private theorem search_exact (shard : alloc.vec.Vec LostGroup) (file : Std.U32)
    (sorted : shard.val.Pairwise fun a b => nat a.file ≤ nat b.file) :
    ∃ k, core.slice.Slice.partition_point file_mask.closure.Insts.CoreOpsFunctionFnMutTupleShared5LostGroupBool
        (alloc.vec.Vec.deref shard) file = ok k ∧
      k.val = start shard.val file.val ∧
      rest shard.val file k.val = shard.val.filter fun l => (show Std.U32 from l.file) = file := by
  obtain ⟨cut,le,parts,at_,all⟩ := first_exact shard.val file sorted
  obtain ⟨k,run,is⟩ := Straight.result (core.slice.Slice.partition_point.spec
    file_mask.closure.Insts.CoreOpsFunctionFnMutTupleShared5LostGroupBool (alloc.vec.Vec.deref shard) file cut
    (by rw [deref_val]; exact le) (fun i hi => by
      have here : i < shard.val.length := by rwa [deref_val] at hi
      have same : (alloc.vec.Vec.deref shard).val[i] = shard.val[i] := by simp only [deref_val]
      rw [same,← parts i here]
      simp [file_mask.closure.Insts.CoreOpsFunctionFnMutTupleShared5LostGroupBool.call_mut,
        core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,
        bald_input_types.FileId.Insts.CoreCmpPartialOrdFileId.partial_cmp,bald_input_types.FileId.Insts.CoreCmpOrd.cmp]
      exact Nat.compare_eq_lt))
  exact ⟨k,run,is.trans at_,by rw [show k.val = cut from is]; exact all⟩

/-- Shards before `k` point to the following file. The remaining
shards point to this file, unless this batch starts with a search. -/
def Cursors (losers : Slice (alloc.vec.Vec LostGroup)) (n : Nat) (starts : Slice Std.Usize)
    (k : Nat) (restart : Bool) : Prop :=
  losers.val.length ≤ starts.val.length ∧
    ∀ i (hi : i < losers.val.length) (hj : i < starts.val.length),
      (i < k ∨ restart = false) →
        starts.val[i].val = start losers.val[i].val (if i < k then n+1 else n)

private theorem move (losers : Slice (alloc.vec.Vec LostGroup)) (n : Nat) (starts : Slice Std.Usize)
    (k : Nat) (restart : Bool) (at_ : Cursors losers n starts k restart)
    (i : Std.Usize) (iv : i.val = k) (here : k < losers.val.length)
    (stop : Std.Usize) (end_ : stop.val = start losers.val[k].val (n+1)) :
    ∃ next, Slice.update starts i stop = ok next ∧ Cursors losers n next (k+1) restart := by
  obtain ⟨len,old⟩ := at_
  obtain ⟨next,put,is⟩ := Straight.result (Slice.update_spec starts i stop (by simp only [Slice.length]; omega))
  refine ⟨next,put,?_⟩
  subst next
  constructor
  · simpa only [Slice.set_val_eq,List.length_set] using len
  intro j hj hj' before
  by_cases same : j = k
  · subst j
    simp [Slice.set_val_eq,iv,end_,show k < starts.val.length by omega]
  · have step := old j hj (by omega) (by rcases before with l | r; exact .inl (by omega); exact .inr r)
    have less : k+1 > j ↔ j < k := by omega
    simpa [Slice.set_val_eq,List.getElem_set,iv,Ne.symm same,less] using step

private abbrev shards := core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec LostGroup)

private theorem stop_shards (losers : Slice (alloc.vec.Vec LostGroup)) (k : Nat) (i : Std.Usize)
    (stop : ¬ k < losers.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next shards ⟨⟨losers,k⟩,i⟩ =
      ok (none,⟨⟨losers,k⟩,i⟩) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine (Straight.pass (x := (none,⟨losers,k⟩)) ?_ _).trans rfl
  simp [shards,core.slice.iter.IteratorSliceIter.next,stop]

private theorem next_shard (losers : Slice (alloc.vec.Vec LostGroup)) (k : Nat) (i : Std.Usize)
    (iv : i.val = k) (here : k < losers.val.length) :
    ∃ j : Std.Usize, j.val = k+1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next shards ⟨⟨losers,k⟩,i⟩ =
        ok (some (i,losers.val[k]),⟨⟨losers,k+1⟩,j⟩) := by
  obtain ⟨j,add,_,eq⟩ := Straight.plusSize i 1#usize (by
    have := losers.property
    have : (1#usize : Std.Usize).val = 1 := rfl
    omega)
  refine ⟨j,by rw [eq,iv]; rfl,?_⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine (Straight.pass (x := (some losers.val[k],⟨losers,k+1⟩)) ?_ _).trans ((Straight.pass add _).trans rfl)
  simp [shards,core.slice.iter.IteratorSliceIter.next,here]
  rfl

private theorem next_start_at (losers : Slice (alloc.vec.Vec LostGroup)) (file : Std.U32)
    (starts : Slice Std.Usize) (k : Nat) (restart : Bool) (cur : Cursors losers file.val starts k restart)
    (i : Std.Usize) (iv : i.val = k) (here : k < losers.val.length)
    (sorted : losers.val[k].val.Pairwise fun a b => nat a.file ≤ nat b.file) :
    ∃ at_ : Std.Usize,
      (if restart then
        core.slice.Slice.partition_point file_mask.closure.Insts.CoreOpsFunctionFnMutTupleShared5LostGroupBool
          (alloc.vec.Vec.deref losers.val[k]) file
      else Slice.index_usize starts i) = ok at_ ∧
      at_.val = start losers.val[k].val file.val ∧
      rest losers.val[k].val file at_.val =
        losers.val[k].val.filter fun l => (show Std.U32 from l.file) = file := by
  obtain ⟨pos,run,first,all⟩ := search_exact losers.val[k] file sorted
  refine ⟨pos,?_,first,all⟩
  cases restart with
  | true => exact run
  | false =>
    obtain ⟨len,old⟩ := cur
    obtain ⟨q,read,is⟩ := Straight.result (Slice.index_usize_spec starts i (by simp only [Slice.length]; omega))
    have value : q = pos := by
      apply UScalar.eq_of_val_eq
      rw [is,first]
      simpa [iv] using old k here (by omega) (.inr rfl)
    rw [← value]
    exact read

/-- One file's mask. It marks what the file's losing groups list. Bald
refuses the file if a group lists a section that does not exist. -/
theorem mask_advance (losers : Slice (alloc.vec.Vec LostGroup)) (file : Std.U32) (groups : Slice ComdatGroup)
    (sections : Std.Usize) (starts : Slice Std.Usize) (restart : Bool)
    (ready : Cursors losers file.val starts 0 restart)
    (sorted : ∀ shard ∈ losers.val, shard.val.Pairwise fun a b => nat a.file ≤ nat b.file)
    (inside : ∀ l ∈ own losers.val file, nat l.group < groups.val.length)
    (room : ((own losers.val file).map (·.bytes.val)).sum ≤ Std.U64.max) :
    ∃ out final, file_mask losers file groups sections starts restart = ok (out,final) ∧
      (out = none ↔ ∃ l ∈ own losers.val file, ∃ s ∈ members groups l, sections.val ≤ s) ∧
      ∀ mask dropped, out = some (mask,dropped) →
        Cursors losers (file.val+1) final 0 false ∧
        Marks groups sections.val (own losers.val file) mask ∧
        dropped.map (·.val) = saved (own losers.val file) := by
  have walk (n k : Nat) (left : losers.val.length - k = n)
      (i : Std.Usize) (iv : i.val = k) (pos : Slice Std.Usize)
      (curr : Cursors losers file.val pos k restart)
      (mask : Option (alloc.vec.Vec Bool)) (dropped : Option Std.U64)
      (so : Marks groups sections.val (own (losers.val.take k) file) mask)
      (sum : dropped.map (·.val) = saved (own (losers.val.take k) file)) :
      ∃ out final, file_mask_loop0 ⟨⟨losers,k⟩,i⟩ file groups sections pos restart mask dropped = ok (out,final) ∧
        (out = none ↔ ∃ l ∈ own (losers.val.drop k) file, ∃ s ∈ members groups l, sections.val ≤ s) ∧
        ∀ mask dropped, out = some (mask,dropped) →
        Cursors losers (file.val+1) final 0 false ∧
        Marks groups sections.val (own losers.val file) mask ∧
          dropped.map (·.val) = saved (own losers.val file) := by
    induction n generalizing k i pos mask dropped with
    | zero =>
      have all : losers.val.take k = losers.val := List.take_of_length_le (by omega)
      have empty : losers.val.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [all] at so sum
      have ready' : Cursors losers (file.val+1) pos 0 false := by
        refine ⟨curr.1,?_⟩
        intro j hj hj' _
        have lt : j < k := by omega
        simpa [lt] using curr.2 j hj hj' (.inl lt)
      refine ⟨some (mask,dropped),pos,?_,by simp [empty,own],fun m d e => by cases e; exact ⟨ready',so,sum⟩⟩
      have stop_ := stop_shards losers k i (by omega)
      unfold shards at stop_
      have one : file_mask_loop0.body file groups sections restart ⟨⟨losers,k⟩,i⟩ pos mask dropped =
          ok (.done (some (mask,dropped),pos)) := by
        simp only [file_mask_loop0.body,stop_,bind_ok,uncurry]
      rw [file_mask_loop0,loop.eq_def]
      dsimp only
      rw [one,bind_ok]
    | succ n ih =>
      have here : k < losers.val.length := by omega
      obtain ⟨j,v,step⟩ := next_shard losers k i iv here
      unfold shards at step
      have cut := List.drop_eq_getElem_cons here
      have upto : losers.val.take (k+1) = losers.val.take k ++ [losers.val[k]] := by simp
      have ownsplit : own losers.val file = own (losers.val.take k) file ++ own (losers.val.drop k) file := by
        rw [own,own,own,← List.flatMap_append,List.take_append_drop]
      have ownhead : own (losers.val.drop k) file =
          (losers.val[k].val.filter fun l => (show Std.U32 from l.file) = file) ++ own (losers.val.drop (k+1)) file := by
        rw [cut,own,List.flatMap_cons]; rfl
      have ownupto : own (losers.val.take (k+1)) file = own (losers.val.take k) file ++
          losers.val[k].val.filter fun l => (show Std.U32 from l.file) = file := by
        rw [upto,own,List.flatMap_append]; simp [own]
      obtain ⟨at_,search,first,found⟩ := next_start_at losers file pos k restart curr i iv here
        (sorted _ (List.getElem_mem _))
      obtain ⟨mask',dropped',stop,failed,run,bad,good⟩ := shard_exact groups sections file losers.val[k] _ at_ rfl
        (own (losers.val.take k) file) mask dropped so sum
        (fun l m => inside l (by rw [ownsplit,ownhead,← found]; simp [m]))
        (by rw [ownsplit,ownhead] at room
            rw [found]
            simp only [List.map_append,List.sum_append] at room ⊢
            omega)
      rw [found] at bad good
      cases failed with
      | true =>
        refine ⟨none,pos,?_,?_,nofun⟩
        · have one : file_mask_loop0.body file groups sections restart ⟨⟨losers,k⟩,i⟩ pos mask dropped = ok (.done (none,pos)) := by
            simp only [file_mask_loop0.body,step,bind_ok,uncurry,search,run,ite_true]
          rw [file_mask_loop0,loop.eq_def]
          dsimp only
          rw [one,bind_ok]
        · obtain ⟨l,m,s⟩ := bad.mp rfl
          simp only [true_iff]
          exact ⟨l,by rw [ownhead]; exact List.mem_append_left _ m,s⟩
      | false =>
        obtain ⟨end_,so',sum'⟩ := good rfl
        obtain ⟨next,put,going⟩ := move losers file.val pos k restart curr i iv here stop
          (by rw [end_,first,next_start])
        rw [← ownupto] at so' sum'
        obtain ⟨out,final,went,fails,works⟩ := ih (k+1) (by rw [← Nat.sub_sub,left]; rfl)
          j v next going mask' dropped' so' sum'
        refine ⟨out,final,?_,?_,works⟩
        · have one : file_mask_loop0.body file groups sections restart ⟨⟨losers,k⟩,i⟩ pos mask dropped =
              ok (cont (⟨⟨losers,k+1⟩,j⟩,next,mask',dropped')) := by
            simp only [file_mask_loop0.body,step,bind_ok,uncurry,search,run,Bool.false_eq_true,ite_false,put]
          rw [← went,file_mask_loop0,loop.eq_def]
          dsimp only
          rw [one,bind_ok]
          rfl
        · rw [fails,ownhead]
          simp only [List.mem_append,or_and_right,exists_or]
          exact ⟨.inr,fun h => h.resolve_left fun h => Bool.false_ne_true (bad.mpr h)⟩
  have go := walk _ 0 rfl 0#usize rfl starts ready none (some 0#u64) (by simp [own,Marks]) (by simp [own,saved])
  rw [List.drop_zero] at go
  obtain ⟨out,final,run,rest_⟩ := go
  refine ⟨out,final,?_,rest_⟩
  rw [← run,file_mask]
  simp [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]

/-- Project the per-file result published by the parallel iterator. -/
def maskResult (losers : Slice (alloc.vec.Vec LostGroup)) (file : Std.U32) (groups : Slice ComdatGroup)
    (sections : Std.Usize) (starts : Slice Std.Usize) (restart : Bool) :
    Result (Option (Option (alloc.vec.Vec Bool) × Option Std.U64)) := do
  let (out,_) ← file_mask losers file groups sections starts restart
  ok out

/-- One file's mask. It marks what the file's losing groups list. Bald
refuses the file if a group lists a section that does not exist. -/
theorem mask_exact (losers : Slice (alloc.vec.Vec LostGroup)) (file : Std.U32) (groups : Slice ComdatGroup)
    (sections : Std.Usize) (starts : Slice Std.Usize) (restart : Bool)
    (ready : Cursors losers file.val starts 0 restart)
    (sorted : ∀ shard ∈ losers.val, shard.val.Pairwise fun a b => nat a.file ≤ nat b.file)
    (inside : ∀ l ∈ own losers.val file, nat l.group < groups.val.length)
    (room : ((own losers.val file).map (·.bytes.val)).sum ≤ Std.U64.max) :
    ∃ out, maskResult losers file groups sections starts restart = ok out ∧
      (out = none ↔ ∃ l ∈ own losers.val file, ∃ s ∈ members groups l, sections.val ≤ s) ∧
      ∀ mask dropped, out = some (mask,dropped) → Marks groups sections.val (own losers.val file) mask ∧
        dropped.map (·.val) = saved (own losers.val file) := by
  obtain ⟨out,final,run,bad,good⟩ :=
    mask_advance losers file groups sections starts restart ready sorted inside room
  refine ⟨out,?_,bad,fun m d e => (good m d e).2⟩
  exact Straight.pass run (fun (x,_) => ok x)

#print axioms walk_exact
#print axioms mask_advance
#print axioms mask_exact
end bald_resolve_comdat
