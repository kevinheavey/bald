import WasmSetting
import WasmSmallOrder
import WasmResolved

/-! The small link with its archive after the replay: Bald arranges its objects in the order and takes its definitions, and every hypothesis of the general theorems
about that is proved for it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun WasmModel
open WasmSmallLink (caller callee inline caller' callee' inline' files small slice vec setting)
open WasmSetting (loaded)
open WasmSmallOrder (input replayed)
namespace WasmSmallFollowed

/-- What `reorder` in Bald tells of the replay. -/
def arrangement (o : bald_wasm_load_order.bald_wasm_load_order_types.Order) : arrange.Arrangement := ⟨alloc.vec.Vec.deref o.parse,alloc.vec.Vec.deref o.list,alloc.vec.Vec.deref o.unreached⟩

/-- The table of definitions, unless there is none. -/
def tabled (st : state.State) (first : alloc.vec.Vec (Std.Usize × Std.Usize)) : Result (bald_wasm_definitions.definitions.Definitions × state.State) := do
  let r ← arrange.table st WasmSmallLink.rules (alloc.vec.Vec.deref first)
  match r.1 with
  | some d => ok (d,r.2)
  | none => fail .panic

theorem tabled_exact {st st' : state.State} {first d} (run : tabled st first = ok (d,st')) : arrange.table st WasmSmallLink.rules (alloc.vec.Vec.deref first) = ok (some d,st') := by
  unfold tabled at run
  obtain ⟨⟨t,s⟩,run_,run⟩ := bind_ok.mp run
  cases t with
  | none => cases failed run
  | some x => cases same run; exact run_

/-- What `follow` gets. -/
def followed : Result (alloc.vec.Vec WasmWinner.Object × bald_wasm_definitions.definitions.Definitions) := do
  let r ← replayed
  let f ← arrange.follow r.1.met (arrangement r.2) (alloc.vec.Vec.deref r.2.first_definitions) (slice [WasmSmallLink.nothing,WasmSmallLink.nothing,WasmSmallLink.nothing]) WasmSmallLink.rules
  let t ← tabled f.2.1 f.1.1
  ok (f.2.1.objects,t.1)

/-- The rounds and the replay, as in `WasmSmallOrder.ordered`. -/
theorem parts {r o} (run : replayed = ok (r,o)) : bald_wasm_load_order.load_order.order (input r.met r.rows) = ok o ∧ o.unselected.val = [] ∧
    ∃ file, WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] r.rows.val r.met [caller,inline,callee] file 3 3 := by
  unfold replayed at run
  obtain ⟨r',whole_,run⟩ := bind_ok.mp run
  obtain ⟨o',ran,run⟩ := bind_ok.mp run
  rcases tested run with ⟨all,run⟩ | ⟨_,run⟩
  swap
  · cases failed run
  cases same run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,numbers,cut,new_,select1,record1,load_,select2,record2,_⟩ := WasmSmallLink.parts whole_
  exact ⟨ran,all,WasmSmallLink.loaded numbers cut new_ select1 record1 load_ select2 record2⟩

variable {rows : alloc.vec.Vec (Slice Std.Usize)} {st : state.State} {file : Nat → WasmLink.ObjectFile}

theorem empty_ : WasmReplay.NewIsEmpty Plain := by
  intro m b new_ empty
  cases same new_
  exact (same empty).symm

theorem one (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3) : rows.val.length = 1 := kept.offers_.length_eq.symm

theorem given (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3) : WasmSetting.Given (input st rows) st rows.val :=
  ⟨WasmSteps.deref_val _,WasmSteps.deref_val _,by simp [input],WasmSteps.deref_val _,by simp [input,one kept],WasmSmallOrder.symbols _ _,rfl⟩

theorem size (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3) : (input st rows).active.val.length = 3 := by rw [(given kept).active,kept.admitted.size,kept.length_]; rfl

/-- The members are the ones of the archive. -/
theorem kept_ (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3) : WasmSteps.Kept WasmModel.has (fun f => [caller',inline'].getD f default) (fun m => [callee'].getD m default) (input st rows).eager.val [WasmSmallLink.library]
    rows.val st [caller,inline,callee] files 3 3 :=
  have kept' : WasmSteps.Kept has files (setting st rows.val).member (setting st rows.val).w.eager [WasmSmallLink.library] rows.val st [caller,inline,callee]
      (setting st rows.val).file 3 3 := WasmSteps.Kept.named (g := setting st rows.val) kept (WasmSmallLink.handed kept) (fun _ _ => rfl)
  {kept' with
    first_ := fun f lt => by have lt : f < 2 := lt; match f, lt with | 0,_ => rfl | 1,_ => rfl
    member_ := fun m f h => by
      have := kept'.member_ m f h
      have small_ : m < 1 := by
        obtain ⟨_,h,_⟩ := h
        exact Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp h).1 kept'.room
      match m, small_ with | 0,_ => exact this }

/-- Its files are the ones that the objects were made from. -/
theorem same_file (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3) : ∀ f < 3, loaded (input st rows) [caller',inline'] [callee'] f = files f := by
  intro f lt
  by_cases e : f < 2
  · match f, e with | 0,_ => rfl | 1,_ => rfl
  · obtain ⟨m,h⟩ := (kept_ kept).admitted.covers f (Nat.le_of_not_lt e) (by rw [kept.length_]; exact lt)
    rw [WasmSetting.loaded_member (kept_ kept) (given kept) h]
    exact ((kept_ kept).member_ m f h).symm

theorem scanned (m : Nat) (l) (h : [WasmSmallLink.library][m]? = some l) : List.Forall₂ WasmChosen.Spelled (WasmOffers.namesOf l)
    (((WasmReplay.seenOf ([callee'].getD m default)).filter WasmReplay.isDefinition).map (·.name)) := by
  have := WasmSmallLink.scanned m l h
  match m, h with | 0,_ => exact this

theorem once (f) (m : f ∈ [caller',inline'] ++ [callee']) : ((WasmReplay.seenOf f).filter WasmReplay.isDefinition).Pairwise (·.name ≠ ·.name) := by
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · exact WasmSmallLink.once 0
  · exact WasmSmallLink.once 1
  · exact WasmSmallLink.once 2

theorem agree (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3) (e f : Nat) (le : e < (input st rows).active.val.length) (lf : f < (input st rows).active.val.length) (ne : e ≠ f) :
    WasmReplay.Agree (loaded (input st rows) [caller',inline'] [callee'] e) (loaded (input st rows) [caller',inline'] [callee'] f) := by
  rw [size kept] at le lf
  rw [same_file kept e le,same_file kept f lf]
  exact WasmSmallLink.agree e f le lf ne

/-- The archive and the objects, as Bald counts them. -/
theorem counted : WasmReplay.Counted WasmSmallOrder.inputs 0 [caller',inline'] [(callee',0)] := .archive (kept := [callee']) (.keep .nil) (.object (.object .nil))

/-- Read one after another, these files are counted so. Here a file stands for its bytes and for what Bald reads of it. -/
theorem arrived : ∃ objects placed, WasmReplay.Counted WasmSmallOrder.inputs 0 objects placed ∧ objects = [caller',inline'] ∧ placed = [(callee',0)] := by
  obtain ⟨objects,placed,a,b,c⟩ := WasmReplay.counted_right (object := Eq) (waits := Eq) (member := fun (_ _ : WasmLink.ObjectFile) => False) (parsed := Eq) (scanned := Eq)
    (.archive (kept := [callee']) (found := [.waits callee']) (.keep .nil) (.cons (.inl ⟨_,rfl,rfl⟩) .nil) (.object rfl (.object rfl .nil)))
    (.waits rfl (.object rfl (.object rfl .nil)))
  refine ⟨objects,placed,a,?_,?_⟩
  · cases b with | cons x b => cases b with | cons y b => cases b; obtain ⟨_,rfl,rfl⟩ := x; obtain ⟨_,rfl,rfl⟩ := y; rfl
  · cases c with | @cons x _ _ _ e c =>
      cases c
      obtain ⟨f,k⟩ := x
      obtain ⟨rfl,⟨_,rfl,rfl⟩ | no⟩ := e
      · rfl
      · exact no.elim

theorem links : WasmReplay.CommandLine.Links WasmSmallOrder.inputs [] small := by
  obtain ⟨s,pool',run,files_,groups,chosen⟩ := WasmSmallOrder.selected
  exact ⟨_,_,_,_,_,WasmSmallOrder.shelved,by simpa [WasmSmallOrder.work] using run,files_.symm,groups,fun z => (chosen z).symm,WasmSmallOrder.right⟩

variable {o : bald_wasm_load_order.bald_wasm_load_order_types.Order} {st' : state.State} {firsts position ins'}

/-- Each object is one of the three. -/
theorem like_ (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3)
    (ran : bald_wasm_load_order.load_order.order (input st rows) = ok o) (all : o.unselected.val = [])
    (follow : arrange.follow st (arrangement o) (alloc.vec.Vec.deref o.first_definitions) (slice [WasmSmallLink.nothing,WasmSmallLink.nothing,WasmSmallLink.nothing]) WasmSmallLink.rules =
      ok ((firsts,position),st',ins')) {p : Nat} {o2} (h : st'.objects.val[p]? = some o2) :
    ∃ (f : Nat) (o0 : WasmWinner.Object), [caller,inline,callee][f]? = some o0 ∧ WasmSmallLink.Like o0 o2 ∧ o2.data_names.val = [] := by
  obtain ⟨s,pool',run,files_,groups,chosen⟩ := WasmSmallOrder.selected
  have lists : (setting st rows.val).Lists WasmSmallOrder.inputs 0 0 0 [.member,.object,.object] :=
    .archive (n := 1) (.kept rfl .nil) (.object rfl (.object rfl .nil))
  have world := WasmSmallOrder.world_ kept
  have placed : (setting st rows.val).w.Placed [.member,.object,.object] 0 0 0 := by rw [world]; simp [WasmReplay.World.Placed,WasmReplay.world,input]
  have roots : (setting st rows.val).w.roots = List.filterMap (·.1) ([] : List (Option Nat × String)) := by rw [world]; simp [WasmReplay.world,input]
  have good := WasmSmallLink.good kept
  have handed := WasmSmallLink.handed kept
  have kept' : WasmSteps.Kept has files (setting st rows.val).member (setting st rows.val).w.eager [WasmSmallLink.library] rows.val st [caller,inline,callee]
      (setting st rows.val).file 3 3 := WasmSteps.Kept.named (g := setting st rows.val) kept handed (fun _ _ => rfl)
  obtain ⟨_,_,_,list,parse,found,reached,others_⟩ := WasmReplay.definitions_right ran (WasmSmallOrder.native kept) (WasmSmallOrder.provides (one kept)) empty_ all world rfl good lists placed (by simp) roots
    WasmSmallOrder.shelved (by simpa [WasmSmallOrder.work] using run) files_.symm groups (fun z => (chosen z).symm) WasmSmallOrder.right
  obtain ⟨_,length_,from_,_⟩ := WasmFollow.follow_right (notes := alloc.vec.Vec.deref o.first_definitions) (by rw [WasmSteps.deref_val]; exact found) sets fresh kept' handed WasmSmallLink.native_rules
    (by simpa [arrangement,WasmSteps.deref_val] using parse) (by simpa [arrangement,WasmSteps.deref_val] using list) others_ (fun m => by
      rw [show (arrangement o).unreached.val = o.unreached.val by simp [arrangement,WasmSteps.deref_val]]; exact reached rfl m) (fun e m => by
      rw [WasmSteps.deref_val] at m
      obtain ⟨f,x,mx,ex⟩ := found.named (WasmReplay.pair e) (List.mem_map_of_mem m)
      rw [handed.rows_] at mx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp mx
      have : y.id.val = e.1.val := ex
      rw [← this]; exact y.id.hBounds) follow
  have lt : p < 3 := by have := (List.getElem?_eq_some_iff.mp h).1; rwa [length_] at this
  have perm := (WasmReplay.order_layout ran (WasmSmallOrder.native kept) (WasmSmallOrder.provides (one kept)) empty_ all world rfl good lists placed (by simp) roots
    WasmSmallOrder.shelved (by simpa [WasmSmallOrder.work] using run)).2
  have three : (arrangement o).layout.val.length = 3 := by
    have := perm.length_eq
    rw [show (input st rows).active.val = st.active.val from WasmSteps.deref_val _,kept.admitted.size,kept.length_] at this
    simpa [arrangement,WasmSteps.deref_val] using this
  obtain ⟨u,hu⟩ : ∃ u, (arrangement o).layout.val[p]? = some u := ⟨_,List.getElem?_eq_getElem (by rw [three]; exact lt)⟩
  obtain ⟨o0,o1,o3,h0,h3,d,a⟩ := from_ p u hu
  rw [h] at h3; cases h3
  refine ⟨u.val,o0,h0,WasmSmallLink.like d a,?_⟩
  have s := d.1
  unfold WasmGroups.Same at s
  unfold WasmArrange.Apart at a
  rw [a,s]
  show o0.data_names.val = []
  match u.val, h0 with
  | 0, h0 | 1, h0 | 2, h0 => cases h0; simp [caller,WasmSmallLink.inline,callee,WasmSmallLink.object]
  | _+3, h0 => cases h0

theorem spots (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3)
    (ran : bald_wasm_load_order.load_order.order (input st rows) = ok o) (all : o.unselected.val = [])
    (follow : arrange.follow st (arrangement o) (alloc.vec.Vec.deref o.first_definitions) (slice [WasmSmallLink.nothing,WasmSmallLink.nothing,WasmSmallLink.nothing]) WasmSmallLink.rules =
      ok ((firsts,position),st',ins')) {r : Std.Usize × Std.Usize} {s} (h : WasmWinner.symbol? st'.objects.val (WasmWinner.row r) = some s) :
    s.kind = 0#u8 ∧ ∃ t, bald_wasm_resolution.link.function_type_index (alloc.vec.Vec.deref st'.objects) r = ok (.Ok t) := by
  obtain ⟨o,ho,hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,o0,h0,l,_⟩ := like_ kept ran all follow ho
  rw [l.symbols] at hs
  exact ⟨WasmSmallLink.functions h0 (List.mem_of_getElem? hs),WasmSmallLink.typed h0 (by rw [WasmSteps.deref_val]; exact ho) l (List.getElem?_eq_some_iff.mp hs).1⟩

/-- All symbols are functions of one type. -/
theorem typed (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [caller,inline,callee] file 3 3)
    (ran : bald_wasm_load_order.load_order.order (input st rows) = ok o) (all : o.unselected.val = [])
    (follow : arrange.follow st (arrangement o) (alloc.vec.Vec.deref o.first_definitions) (slice [WasmSmallLink.nothing,WasmSmallLink.nothing,WasmSmallLink.nothing]) WasmSmallLink.rules =
      ok ((firsts,position),st',ins')) {c d : Std.Usize × Std.Usize} {s a} (hc : WasmWinner.symbol? st'.objects.val (WasmWinner.row c) = some s) (hd : WasmWinner.symbol? st'.objects.val (WasmWinner.row d) = some a) :
    a.kind = s.kind ∧ WasmWinner.Typed (alloc.vec.Vec.deref st'.objects) s c d := by
  obtain ⟨k,x,hx⟩ := spots kept ran all follow hc
  obtain ⟨k',y,hy⟩ := spots kept ran all follow hd
  refine ⟨k'.trans k.symm,fun _ => ?_⟩
  obtain ⟨oc,oc_,_⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨od,od_,_⟩ := Option.bind_eq_some_iff.mp hd
  unfold bald_wasm_resolution.link.same_function_type
  refine bind_ok.mpr ⟨oc,WasmNamed.index_slice.mpr (by rw [WasmSteps.deref_val]; exact oc_),bind_ok.mpr ⟨_,hx,bind_ok.mpr ⟨_,rfl,?_⟩⟩⟩
  refine bind_ok.mpr ⟨od,WasmNamed.index_slice.mpr (by rw [WasmSteps.deref_val]; exact od_),bind_ok.mpr ⟨_,hy,bind_ok.mpr ⟨_,rfl,?_⟩⟩⟩
  exact bind_ok.mpr ⟨true,rfl,rfl⟩

/-- **Bald's objects and definitions are the Lean linker's,** and each name that a file uses has one. -/
theorem followed_right {os d} (run : followed = ok (os,d)) : ∃ file order parsed, let x := WasmSelected.selected os.val (look d) order parsed
    small.files.toList = parsed.map file ∧ WasmSelected.Files small x ∧ WasmSelected.Looked small os.val (look d) x ∧
    ∀ f i s, small.symbol? (f,i) = some s → s.kind ≠ .section_ → WasmLink.Meaning.Symbol.isLocal s = false → s.definition ≠ .undefined → small.chosen[s.name]? ≠ none := by
  unfold followed at run
  obtain ⟨⟨r,o⟩,first,run⟩ := bind_ok.mp run
  obtain ⟨⟨⟨firsts,position⟩,st',ins'⟩,follow,run⟩ := bind_ok.mp run
  obtain ⟨⟨defs,st''⟩,table_,run⟩ := bind_ok.mp run
  cases same run
  obtain ⟨ran,all,_,kept⟩ := parts first
  obtain ⟨places,q,es,good,lists,placed,first_⟩ := WasmSetting.setting_good counted (kept_ kept) scanned (given kept) (by simp [input]) rfl (by simp [input]) rfl once (agree kept)
  have handed := WasmSetting.handed (objects := [caller',inline']) (members := [callee']) (places := places) (q := q) (kept_ kept) (given kept)
  obtain ⟨_,pool,pool',work,s,shelved,walked,files_,groups,chosen,right⟩ := links
  obtain ⟨parsed,listed,others,list,parse,found,reached,others_⟩ := WasmReplay.definitions_right ran (WasmSmallOrder.native kept)
    (by rw [(given kept).definitions]; exact WasmSmallOrder.provides (one kept)) empty_ all rfl rfl good lists placed (needs := []) (by simp) (by simp [WasmSetting.setting,WasmReplay.world,input]) shelved walked files_ groups chosen right
  have nothing : ∀ z : String, small.supplied[z]? = none := fun z => by simp [small]
  obtain ⟨_,files,looked⟩ := WasmFollow.replayed_right (notes := alloc.vec.Vec.deref o.first_definitions) good (by rw [WasmSteps.deref_val]; exact found) sets fresh lookup numbered
    (WasmSteps.Kept.named (g := WasmSetting.setting (input r.met r.rows) r.met.known.names [caller',inline'] [callee'] places q) (kept_ kept) handed first_) handed WasmSmallLink.native_rules
    (by simpa [arrangement,WasmSteps.deref_val] using parse) (by simpa [arrangement,WasmSteps.deref_val] using list) others_
    (fun m => by rw [show (arrangement o).unreached.val = o.unreached.val by simp [arrangement,WasmSteps.deref_val]]; exact reached rfl m) follow (tabled_exact table_)
    (fun c d s a _ hc hd _ _ _ => typed kept ran all follow hc hd) (fun f i o s sy h hs hy _ => by
      have e : loaded (input r.met r.rows) [caller',inline'] [callee'] f = files f := same_file kept f (List.getElem?_eq_some_iff.mp h).1
      have hy : (loaded (input r.met r.rows) [caller',inline'] [callee'] f).symbols[i]? = some sy := hy
      show _ = (loaded (input r.met r.rows) [caller',inline'] [callee'] f).held sy
      rw [e] at hy ⊢; exact WasmSmallLink.held h hs hy)
  let g := WasmSetting.setting (input r.met r.rows) r.met.known.names [caller',inline'] [callee'] places q
  have file_ : ∀ f < g.w.objects, f < 3 ∧ g.file f = WasmSmallLink.files f := fun f lt =>
    have lt := Nat.lt_of_lt_of_eq lt (show g.w.objects = 3 from size kept)
    ⟨lt,same_file kept f lt⟩
  exact ⟨_,_,parsed,found.files,files,looked,fun f i s hs kind loc def_ => WasmSelected.every_right good found nothing (fun f lt i s hi seen def_ y hy z hz => by
    obtain ⟨lt,e⟩ := file_ f lt
    have hi : (g.file f).symbols[i]? = some s := hi
    have hy : y ∈ WasmReplay.groupsOf (g.file f) s := hy
    have hz : z ∈ WasmReplay.groupsOf (g.file f) s := hz
    rw [e] at hi hy hz
    exact WasmSelected.one_group ((kept_ kept).read_ f _ (List.getElem?_eq_getElem lt)).1 hi seen def_ hy hz) hs kind loc def_⟩

-- There is such a run. The member's object comes first.
#guard (match followed.match with | .ok (v,d) => v.val.length == 3 && look d WasmSmallLink.f_ == some (0,0) && look d WasmSmallLink.main_ == some (1,0) | _ => false)
#print axioms arrived
#print axioms followed_right
end WasmSmallFollowed
