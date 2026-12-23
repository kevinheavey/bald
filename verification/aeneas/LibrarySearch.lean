import InputSelection
import IteratorStream
import Straight

/-! A library is the first file found when each directory is tried with each of its names, in order. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_selection IteratorStream
namespace LibrarySearch
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

variable {D T N F I J B M : Type}

/-- Try each place in turn until one has a result. The lookup may keep any state. -/
def first (lookup : core.ops.function.FnMut F (D × N) (Option T)) : F → List (D × N) → Result (Option T)
  | _,[] => ok none
  | f,p::ps => do
      let (o,f) ← lookup.call_mut f p
      match o with
      | none => first lookup f ps
      | some _ => ok o

/-- Every name in one directory comes before the next directory. -/
def places (dirs : List D) (names : List N) : List (D × N) := dirs.flatMap fun d => names.map (d,·)

private theorem unroll (copy : core.marker.Copy D) (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (D × N) (Option T)) (i : I) (one : N) (two : Option N) (f : F) :
    search_loop copy into lookup i one two f = (do
      let r ← search_loop.body copy into lookup one i two f
      match r with
      | cont x => search_loop copy into lookup x.1 one x.2.1 x.2.2
      | done r => ok r) := by
  unfold search_loop
  rw [loop.eq_def]
  refine congrArg (search_loop.body copy into lookup one i two f >>= ·) (funext fun r => ?_)
  cases r <;> rfl

theorem search_in_order (copy : core.marker.Copy D) (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (D × N) (Option T)) (dirs : J) (i : I) (ds : List D)
    (start : into.into_iter dirs = ok i) (reads : Reads into.iteratorInst.next i ds) (one : N) (two : Option N) (f : F) :
    search copy into lookup dirs one two f = first lookup f (places ds (one :: two.toList)) := by
  unfold search
  refine (Straight.pass start _).trans ?_
  clear start
  induction reads generalizing f with
  | @nil i j stop =>
    rw [unroll]
    simp only [search_loop.body,stop,uncurry,bind_ok,bind_tc_ok,places,List.flatMap_nil,first]
  | @cons i j d ds step rest ih =>
    rw [unroll]
    cases two with
    | none =>
      simp only [search_loop.body,step,places,uncurry,bind_ok,bind_tc_ok,List.flatMap_cons,List.map_cons,List.map_nil,Option.toList,
        List.cons_append,List.nil_append,first,Std.bind_assoc] at ih ⊢
      refine congrArg (lookup.call_mut f (d,one) >>= ·) (funext fun (o,g) => ?_)
      cases o with
      | none => simp only [uncurry,bind_ok,bind_tc_ok]; exact ih g
      | some t => simp only [uncurry,bind_ok,bind_tc_ok]
    | some two =>
      simp only [search_loop.body,step,places,uncurry,bind_ok,bind_tc_ok,List.flatMap_cons,List.map_cons,List.map_nil,Option.toList,
        List.cons_append,List.nil_append,first,Std.bind_assoc] at ih ⊢
      refine congrArg (lookup.call_mut f (d,one) >>= ·) (funext fun (o,g) => ?_)
      cases o with
      | none =>
        simp only [uncurry,bind_ok,bind_tc_ok,Std.bind_assoc]
        refine congrArg (lookup.call_mut g (d,two) >>= ·) (funext fun (o,h) => ?_)
        cases o with
        | none => simp only [uncurry,bind_ok,bind_tc_ok]; exact ih h
        | some t => simp only [uncurry,bind_ok,bind_tc_ok]
      | some t => simp only [uncurry,bind_ok,bind_tc_ok]

/-- For both kinds of name: an exact name is the only one tried, a static search tries the archive, and any
other search tries the shared object before the archive. -/
theorem find_with_in_order (copy : core.marker.Copy D) (view : core.convert.AsRef B N)
    (into : core.iter.traits.collect.IntoIterator J D I) (named : core.ops.function.Fn M Std.Str B)
    (lookup : core.ops.function.FnMut F (D × N) (Option T)) (dirs : J) (i : I) (ds : List D)
    (start : into.into_iter dirs = ok i) (reads : Reads into.iteratorInst.next i ds) (exact : Option N) (static : Bool)
    (m : M) (f : F) (archive shared : N) (ownedA ownedS : B)
    (callA : named.call m (toStr ".a") = ok ownedA) (ha : view.as_ref ownedA = ok archive)
    (callS : named.call m (toStr ".so") = ok ownedS) (hs : view.as_ref ownedS = ok shared) :
    find_with copy view into named lookup dirs exact static m f = first lookup f (places ds
      (match exact with | some e => [e] | none => if static then [archive] else [shared,archive])) := by
  have run := search_in_order copy into lookup dirs i ds start reads
  unfold find_with
  cases exact with
  | some e => exact run e none f
  | none =>
    cases static
    · simp only [callA,callS,ha,hs,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]; exact run shared (some archive) f
    · simp only [callA,ha,bind_ok,bind_tc_ok,ite_true]; exact run archive none f

/-- The bytes `lib`, the name and the suffix. -/
def Library (suffix lib file : Std.Str) : Prop :=
  file.val = (toStr "lib").val ++ lib.val ++ suffix.val

private theorem bytes_utf8 (s : String) (h) : (toStr s h).utf8 = s.toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
  simp only [Str.utf8,toStr,Slice.from_val,List.map_map,Function.comp_def,ByteArray.toList_eq_data]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  exact back x

private theorem joined_valid (a b c : Std.Str) (r : Std.Str) (e : r.val = a.val ++ b.val ++ c.val)
    (ha : a.utf8.IsValidUTF8) (hb : b.utf8.IsValidUTF8) (hc : c.utf8.IsValidUTF8) : r.utf8.IsValidUTF8 := by
  have : r.utf8 = a.utf8 ++ b.utf8 ++ c.utf8 := by
    apply ByteArray.ext
    apply Array.ext'
    simp [Str.utf8,e]
  rw [this]
  exact (ha.append hb).append hc

/-- Building a file name keeps every byte of the operand. -/
theorem library_name (copy : core.marker.Copy D) (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (D × Std.Str) (Option T)) (lib suffix : Std.Str)
    (valid : lib.utf8.IsValidUTF8) (ending : suffix.utf8.IsValidUTF8)
    (room : 3 + lib.val.length + suffix.val.length ≤ Usize.max) :
    ∃ file owned, Library suffix lib file ∧
      find.closure.Insts.CoreOpsFunctionFnTupleShared2StrString.call copy into lookup lib suffix = ok owned ∧
      alloc.string.String.Insts.CoreConvertAsRefStr.as_ref owned = ok file := by
  have three : (toStr "lib").val.length = 3 := by decide +kernel
  have h : ([toStr "lib",lib,suffix].flatMap Slice.val).length ≤ Usize.max := by
    change ((toStr "lib").val ++ (lib.val ++ (suffix.val ++ []))).length ≤ _
    simp only [List.append_nil,List.length_append]
    omega
  let file := Slice.from ([toStr "lib",lib,suffix].flatMap Slice.val) h
  have e : file.val = (toStr "lib").val ++ lib.val ++ suffix.val := by
    refine (Slice.from_val _ _).trans ?_
    change (toStr "lib").val ++ (lib.val ++ (suffix.val ++ [])) = _
    simp only [List.append_nil,List.append_assoc]
  have v := joined_valid (toStr "lib") lib suffix file e (by rw [bytes_utf8]; exact String.isValidUTF8 _) valid ending
  obtain ⟨t,make,view⟩ := Str.owned_borrow file v
  refine ⟨file,t,e,?_,view⟩
  unfold find.closure.Insts.CoreOpsFunctionFnTupleShared2StrString.call
  have parts : (Array.to_slice (Array.make 3#usize [toStr "lib",lib,suffix])).val = [toStr "lib",lib,suffix] := by
    simp [Array.to_slice,Array.make]
  have join : List.mapM (Shared0T.Insts.CoreBorrowBorrow Std.Str).borrow [toStr "lib",lib,suffix] = ok [toStr "lib",lib,suffix] := by
    simp only [List.mapM_cons,List.mapM_nil,Shared0T.Insts.CoreBorrowBorrow.borrow,pure,bind_ok,bind_tc_ok]
  simp only [lift,bind_ok,bind_tc_ok,alloc.slice.Slice.concat,Slice.Insts.AllocSliceConcatStrString.concat,parts,join]
  rw [dite_eq_left h]
  exact make

/-- The names tried in each directory. A leading colon gives the whole file name. -/
def Names (lib : Std.Str) (static : Bool) (names : List Std.Str) : Prop :=
  match lib.val with
  | b :: rest => if b = 58#u8 then ∃ file : Std.Str, file.val = rest ∧ names = [file] else Plain
  | [] => Plain
where Plain := ∃ archive shared : Std.Str, Library (toStr ".a") lib archive ∧ Library (toStr ".so") lib shared ∧
  names = if static then [archive] else [shared,archive]

/-- The first match in search order, for any directories, any name and any lookup. -/
theorem find_in_order (copy : core.marker.Copy D) (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (D × Std.Str) (Option T)) (dirs : J) (i : I) (ds : List D)
    (start : into.into_iter dirs = ok i) (reads : Reads into.iteratorInst.next i ds) (lib : Std.Str) (static : Bool) (f : F)
    (valid : lib.utf8.IsValidUTF8) (room : 6 + lib.val.length ≤ Usize.max) :
    ∃ names, Names lib static names ∧ bald_input_selection.find copy into lookup dirs lib static f = first lookup f (places ds names) := by
  have two : (toStr ".a").val.length = 2 := by decide +kernel
  have three : (toStr ".so").val.length = 3 := by decide +kernel
  obtain ⟨archive,ownedA,la,callA,ha⟩ := library_name copy into lookup lib (toStr ".a") valid (by rw [bytes_utf8]; exact String.isValidUTF8 _) (by omega)
  obtain ⟨shared,ownedS,ls,callS,hs⟩ := library_name copy into lookup lib (toStr ".so") valid (by rw [bytes_utf8]; exact String.isValidUTF8 _) (by omega)
  have run := fun exact => find_with_in_order copy alloc.string.String.Insts.CoreConvertAsRefStr into
    (find.closure.Insts.CoreOpsFunctionFnTupleShared2StrString copy into lookup) lookup dirs i ds start reads exact static lib f archive shared ownedA ownedS callA ha callS hs
  have colon : core.str.pattern.character ':' = [58#u8] := by decide +kernel
  unfold bald_input_selection.find
  simp only [core.str.Str.strip_prefix,bind_ok,bind_tc_ok,core.str.pattern.width,colon,run]
  unfold Names Names.Plain
  cases h : lib.val with
  | nil =>
    refine ⟨_,⟨archive,shared,la,ls,rfl⟩,?_⟩
    simp [h]
  | cons b rest =>
    by_cases c : b = 58#u8
    · refine ⟨[Str.dropBytes lib 1],?_,?_⟩
      · refine (ite_eq_left (α := Prop) c).symm.mp ?_
        exact ⟨_,by simp [Str.dropBytes,h],rfl⟩
      · simp [h,c]
    · refine ⟨if static then [archive] else [shared,archive],?_,?_⟩
      · refine (ite_eq_right (α := Prop) c).symm.mp ?_
        exact ⟨archive,shared,la,ls,rfl⟩
      · have c' : ¬ (58#u8 = b) := fun k => c k.symm
        simp [h,c,c']

#print axioms search_in_order
#print axioms find_with_in_order
#print axioms library_name
#print axioms find_in_order
end LibrarySearch
