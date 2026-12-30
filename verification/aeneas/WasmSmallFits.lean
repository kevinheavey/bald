import WasmFits
import WasmSmallAlone

/-! The small link of `WasmSmallAlone` again, up to the names that Bald defines itself. Every hypothesis of `objects_fit` is proved for it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots ParseRun WasmModel
open WasmSmallLink (caller callee inline caller' callee' inline' slice vec)
open WasmSmallAlone (files link)
namespace WasmSmallFits

/-! ## Ordered sets and strings that do what `Holds` asks -/

/-- A set is the list of its elements, latest first. A loop over it has the rest of them. -/
instance : bald_wasm_gc_roots.Foreign Plain where
  type8 := Unit
  type9 T _ := List T
  type10 T := List T
  type11 _ := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 _ := Unit
  type18 := Unit
  type19 := Unit
  type20 := Unit

/-- The bytes of some strings in turn. -/
def joined {S : Type} (text : S → Result Str) : List S → Result (List Std.U8)
  | [] => ok []
  | x :: l => do
    let a ← text x
    let b ← joined text l
    ok (a.val ++ b)

instance : bald_wasm_gc_roots.Calls Plain where
  function28 x := ok x
  function29 _ _ s x := ok (true,x::s)
  function30 _ _ := ok 0#usize
  function31 _ s := ok (show List _ from s).isEmpty
  function32 _ s := ok s
  function33 _ := ok []
  function34 it := match it with
    | [] => ok (none,[])
    | x :: l => ok (some x,l)
  function35 inst s := inst.concat s
  function36 inst s := do
    let bytes ← joined inst.borrow s.val
    if h : bytes.length ≤ Usize.max then Str.Insts.AllocBorrowToOwnedString.to_owned (Slice.from bytes h) else fail .panic
  function37 a b := ok (some (compare a b))
  function38 a b := ok (compare a b)
  function39 d z := ok ((flat d).find? fun e => decide (e.1 = z)).isSome
  function40 := ok callee
  function41 _ := ok (toStr "__stack_pointer")
  function42 _ := ok (toStr "__tls_base")

def mem (s : WasmMadeNames.Names) (x : String) : Prop := x ∈ (show List String from s)

theorem holds : WasmMadeNames.Holds mem (fun it => it) look where
  empty := by
    intro s x h
    cases same h
    exact List.not_mem_nil
  insert := by
    intro s x b s' h y
    have := same h
    simp only [Prod.mk.injEq] at this
    obtain ⟨_,rfl⟩ := this
    show y ∈ x :: _ ↔ _
    rw [List.mem_cons,or_comm]; rfl
  bare := by
    intro s h x m
    have := List.isEmpty_iff.mp (same h)
    unfold mem at m
    rw [this] at m; cases m
  each := by
    intro s it h x
    cases same h
    exact Iff.rfl
  next := by
    intro it o it' h
    cases it with
    | nil => cases same h; exact ⟨rfl,fun _ => rfl⟩
    | cons x l => cases same h; exact ⟨rfl,nofun⟩
  defined := by
    intro d z b h
    cases same h; simp [look]
  define := lookup.insert
  join := by
    intro a b x z h t
    obtain ⟨bytes,all_,h⟩ := bind_ok.mp h
    have all_ : bytes = a.val ++ b.val := by
      have pair : (Array.to_slice (Array.make 2#usize [a,b])).val = [a,b] := by simp [Array.make]
      rw [pair] at all_
      obtain ⟨a',ha,all_⟩ := bind_ok.mp all_
      obtain ⟨rest,hr,all_⟩ := bind_ok.mp all_
      obtain ⟨b',hb,hr⟩ := bind_ok.mp hr
      obtain ⟨_,he,hr⟩ := bind_ok.mp hr
      cases same ha; cases same hb; cases same he; cases same hr
      simpa using (same all_).symm
    split at h
    · rw [t.one (WasmMadeNames.owned h),Slice.from_val,all_]
    · cases failed h

/-! ## The link -/

/-- Bald's own names are added to these objects and definitions. -/
def own (os : Slice WasmWinner.Object) (d : bald_wasm_definitions.definitions.Definitions) : Result (alloc.vec.Vec WasmWinner.Object × bald_wasm_definitions.definitions.Definitions) :=
  if h : os.val.length ≤ Usize.max then do
    let m ← made.names (alloc.vec.Vec.deref (vec os.val h)) (alloc.vec.Vec.deref (vec [true,true,true])) (false,false) d
    let r ← made.add m.names (vec os.val h,vec [true,true,true],d) ⟨Unit,⟨⟨⟨fun _ z => ok z⟩,fun _ z => ok (z,())⟩,fun _ z => ok z⟩,()⟩
    ok (r.1,r.2.1)
  else fail .panic

/-- Selection of the small link, and then those names. -/
def whole : Result (alloc.vec.Vec WasmWinner.Object × bald_wasm_definitions.definitions.Definitions) := do
  let r ← WasmSmallAlone.whole
  own r.1 r.2

theorem deref_vec {α : Type} (l : List α) {h : l.length ≤ Usize.max} : (alloc.vec.Vec.deref (vec l h)).val = l := by rw [WasmSteps.deref_val,WasmSmallLink.vec_val]

/-- **Bald's selection is what the later stages ask for.** -/
theorem fitted {v d} (run : whole = ok (v,d)) : (WasmFits.whole v.val (look d) [0,1,2] [0,1,2] 3).Fits link := by
  unfold whole at run
  obtain ⟨⟨os,d1⟩,first,run⟩ := bind_ok.mp run
  unfold WasmSmallAlone.whole at first
  obtain ⟨none_,new_,first⟩ := bind_ok.mp first
  obtain ⟨⟨os',_⟩,select,first⟩ := bind_ok.mp first
  obtain ⟨⟨o,d'⟩,define,first⟩ := bind_ok.mp first
  cases o with
  | none => cases failed first
  | some u =>
  cases same first
  unfold own at run
  split at run
  swap; · cases failed run
  rename_i fits
  obtain ⟨m,names,run⟩ := bind_ok.mp run
  obtain ⟨⟨v',d2,_⟩,add,run⟩ := bind_ok.mp run
  cases same run
  have back : alloc.vec.Vec.deref (vec os.val fits) = os := (Slice.eq_iff ..).mpr (deref_vec _)
  have on : alloc.vec.Vec.deref (vec [true,true,true]) = slice [true,true,true] := (Slice.eq_iff ..).mpr ((deref_vec _).trans (WasmSmallLink.slice_val ..).symm)
  have three : ∀ {f : Nat} {o}, (slice [caller,inline,callee]).val[f]? = some o → f < 3 := fun h => by simpa using (List.getElem?_eq_some_iff.mp h).1
  have reads : ∀ (f : Nat) o, (slice [caller,inline,callee]).val[f]? = some o → (WasmChosen.Stands (files.getD f default) o ∧ WasmChosen.Read (files.getD f default) o) ∧ o.data_names.val = [] := by
    intro f o h
    rw [WasmSmallAlone.at_ (three h)]
    rw [WasmSmallLink.slice_val] at h
    match f with
    | 0 => cases h; exact ⟨⟨WasmSmallLink.stands_caller,WasmSmallLink.read_caller⟩,by simp [caller,WasmSmallLink.object]⟩
    | 1 => cases h; exact ⟨⟨WasmSmallLink.stands_inline,WasmSmallLink.read_inline⟩,by simp [WasmSmallLink.inline,WasmSmallLink.object]⟩
    | 2 => cases h; exact ⟨⟨WasmSmallLink.stands_callee,WasmSmallLink.read_callee⟩,by simp [callee,WasmSmallLink.object]⟩
    | _+3 => cases h
  rw [← back,← on] at select define
  refine WasmFits.objects_fit (files := files) (needs := []) (inputs := WasmSmallAlone.inputs) (.object (.whole (members := #[inline',callee']) .nil)) WasmSmallAlone.links
    (fun f m => ?_) (fun e f le lf ne => by rw [WasmSmallAlone.at_ le,WasmSmallAlone.at_ lf]; exact WasmSmallLink.agree e f le lf ne)
    rfl (fun z => by simp [link]) WasmSmallAlone.agreed holds meets sets (fun z y h => by simpa [core.ops.function.Fn.dyn,eq_comm] using h) (fun z => fresh _ z new_) WasmSmallLink.native_rules (fun _ => rfl)
    (by simp [files]) (by rw [WasmSmallLink.vec_val]; rfl) (by simp) select define names add (fun f o h => (reads f o h).1) (fun f i o s sy h hs hy _ => ?_) (fun p i o c z ho _ hn _ _ => ?_)
    (fun f i s z hs _ _ ch _ _ => ?_)
  · obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
    have lt : i < 3 := (List.getElem?_eq_some_iff.mp h).1
    rw [show f = WasmSmallLink.files i by rw [← WasmSmallAlone.at_ lt,List.getD_eq_getElem?_getD,h]; rfl]
    exact WasmSmallLink.once i
  · rw [WasmSmallAlone.at_ (three h)] at hy ⊢
    rw [WasmSmallLink.slice_val] at h
    exact WasmSmallLink.held h hs hy
  · -- None of these objects has data.
    have settled := WasmGroups.groups_right sets select (by rw [deref_vec,WasmSmallLink.slice_val]; rfl) (fun o m => by
      obtain ⟨f,h⟩ := List.mem_iff_getElem?.mp m
      exact (reads f o h).1.1.tidy) (fun z => fresh _ z new_)
    have ho : (alloc.vec.Vec.deref (vec os.val fits)).val[p]? = some o := by simpa [alloc.vec.Vec.deref] using ho
    have lt : p < 3 := by have := (List.getElem?_eq_some_iff.mp ho).1; rw [settled.length] at this; simpa using this
    obtain ⟨o0,h0,same_,_⟩ := settled.object (k := p) (List.getElem?_range (by simpa using lt)) (by rw [on]; simp; match p, lt with | 0, _ | 1, _ | 2, _ => rfl) ho
    rw [same_,(reads p o0 h0).2] at hn
    cases hn
  · -- Each name that a file uses is defined.
    exfalso
    rw [WasmSmallAlone.chosen_] at ch
    obtain ⟨o,ho,hi⟩ := Option.bind_eq_some_iff.mp hs
    match f with
    | 0 =>
      cases ho
      match i with
      | 0 => cases hi; exact absurd ch (by decide)
      | 1 => cases hi; exact absurd ch (by decide)
      | _+2 => cases hi
    | 1 =>
      cases ho
      match i with
      | 0 => cases hi; exact absurd ch (by decide)
      | _+1 => cases hi
    | 2 =>
      cases ho
      match i with
      | 0 => cases hi; exact absurd ch (by decide)
      | _+1 => cases hi
    | _+3 => cases ho

-- There is such a run. Bald's object defines ten names.
#guard (match whole.match with | .ok (v,_) => v.val.length == 4 && (v.val.getLast?.map fun o => o.symbols.val.length) == some 10 | _ => false)
#print axioms holds
#print axioms fitted
end WasmSmallFits
