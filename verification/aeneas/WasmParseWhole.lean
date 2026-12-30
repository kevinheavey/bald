import WasmParseInner

/-! An object is what its file says. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Module ObjectFile)
open WasmLink.Parse (Listed isList listOf Stand)
open PartialLoop (bound)
namespace WasmParse
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

theorem Comes.got {α : Type} {run : Result (Answer α)} {P : α → Prop} (h : Comes run P) {v : α} (e : run = Result.ok (.Ok v)) : P v := by
  obtain ⟨x,run,⟨w,rfl,is⟩ | ⟨e',rfl⟩⟩ := h
  · cases ok_inj (run.symm.trans e); exact is
  · cases ok_inj (run.symm.trans e)

theorem Changes.got {β : Type} {run : Result (Answer β × Object)} {P : β → Object → Prop} (h : Changes run P) {v : β} {o : Object} (e : run = ok (.Ok v,o)) : P v o := by
  obtain ⟨x,o',run,⟨w,rfl,is⟩ | ⟨e',rfl⟩⟩ := h
  · cases ok_inj (run.symm.trans e); exact is
  · cases ok_inj (run.symm.trans e)

/-- What symbols refer to does not depend on the rest of an object. -/
theorem Referred.same {o o' : Object} {m : Module} (h : Referred o m) (a : o'.imports = o.imports ∧ o'.globals = o.globals ∧ o'.tag_imports = o.tag_imports ∧ o'.tables = o.tables)
    (b : o'.functions = o.functions ∧ o'.defined_globals = o.defined_globals ∧ o'.tags = o.tags ∧ o'.table_types = o.table_types) (c : o'.data = o.data) : Referred o' m := by
  obtain ⟨a1,a2,a3,a4⟩ := a
  obtain ⟨b1,b2,b3,b4⟩ := b
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  exact ⟨by rw [a1]; exact h1,by rw [a2]; exact h2,by rw [a3]; exact h3,by rw [a4]; exact h4,by rw [b1]; exact h5,by rw [b2]; exact h6,by rw [b3]; exact h7,
    by rw [b4,a4]; exact h8,by rw [c]; exact h9⟩

theorem begun_refers {nm : String} {m : bald_wasm_object_sections.Module} {o : Object} (begun : Begun nm m o) {parts : List WasmLink.Tables.Part} {w : Module}
    (held : ModuleHeld parts m w) : Referred o w := by
  obtain ⟨i1,i2,i3,i4⟩ := begun.imports
  obtain ⟨o1,o2,o3⟩ := begun.own
  obtain ⟨g1,g2,g3⟩ := begun.globals
  obtain ⟨d1,-,-,-⟩ := begun.data
  refine ⟨by rw [i1]; exact held.imports.functions,by rw [i2]; exact held.imports.globals,by rw [i3]; exact held.imports.tags,by rw [i4]; exact held.imports.tables,?_,?_,?_,?_,?_⟩
  · rw [o1]; simpa using held.functions.length_eq
  · obtain ⟨at_,h,items,-⟩ := held.globals
    rw [g3]
    have := congrArg List.length items
    simp only [List.length_map,_root_.Array.length_toList] at this
    rw [← this]; exact h.chunks.length_eq
  · rw [o2]; simpa using held.tags.length_eq
  · rw [begun.table_types,List.length_append,i4,held.tables.length_eq,held.imports.tableTypes.length_eq,held.imports.tables.length_eq]
    simp
  · obtain ⟨at_,h,items,-⟩ := held.data
    rw [d1,← items,List.map_map]
    have := h.chunks
    generalize m.data.chunks.val = l at this
    generalize at_.toList = l' at this
    induction this with
    | nil => rfl
    | cons one _ ih =>
      rw [List.map_cons,List.map_cons,ih]
      congr 1
      rw [Function.comp_apply,← one.2.2,bytes_size]

/-- The rows of `rows` are the custom sections of the module, in order. -/
theorem rows_at {ss : List WasmLink.Section} : ∀ {n k : Nat} {cs : List WasmLink.Custom},
    ((ss.map fun s => (s.id,s.contents)).filter (·.1 == 0)).mapM (fun p => WasmLink.Tables.customSection.get p.2) = .ok cs →
    (rows n (ss.map fun s => (s.id,s.contents))).map (·.2) = cs ∧ (rows n (ss.map fun s => (s.id,s.contents))).Pairwise (·.1 < ·.1) ∧
    (∀ x ∈ rows n (ss.map fun s => (s.id,s.contents)), n ≤ x.1) ∧
    ∀ (i t : Nat) (c : WasmLink.Custom), (rows n (ss.map fun s => (s.id,s.contents)))[i]? = some (t,c) →
      (WasmLink.Parse.counted k ss)[t-n]? = some (some (k+i)) := by
  induction ss with
  | nil => intro n k cs h; cases h; simp [rows]
  | cons s ss ih =>
    intro n k cs h
    rw [List.map_cons,List.filter_cons] at h
    by_cases zero : (s.id == 0) = true
    · rw [ite_eq_left zero,List.mapM_cons] at h
      obtain ⟨c,one,h⟩ := CoreLink.bind_ok.1 h
      obtain ⟨cs',rest,h⟩ := CoreLink.bind_ok.1 h
      cases h
      obtain ⟨a,b,low,d⟩ := ih (n := n+1) (k := k+1) rest
      have step : rows n ((s :: ss).map fun s => (s.id,s.contents)) = (n,c) :: rows (n+1) (ss.map fun s => (s.id,s.contents)) := by
        simp [rows,zero,one]
      rw [step]
      refine ⟨by rw [List.map_cons,a],List.pairwise_cons.mpr ⟨fun x mem => low x mem,b⟩,fun x mem => ?_,fun i t c' at_ => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.le_refl _
        · have := low x mem; omega
      · unfold WasmLink.Parse.counted
        rw [ite_eq_left zero]
        cases i with
        | zero => simp at at_; obtain ⟨rfl,-⟩ := at_; simp
        | succ i =>
          have at_ : (rows (n+1) (ss.map fun s => (s.id,s.contents)))[i]? = some (t,c') := by simpa using at_
          have := low _ (List.mem_of_getElem? at_)
          simp only at this
          rw [show t-n = (t-(n+1))+1 by omega,show k+(i+1) = k+1+i by omega]
          simpa using d i t c' at_
    · rw [ite_eq_right zero] at h
      obtain ⟨a,b,low,d⟩ := ih (n := n+1) (k := k) h
      have step : rows n ((s :: ss).map fun s => (s.id,s.contents)) = rows (n+1) (ss.map fun s => (s.id,s.contents)) := by
        simp [rows,zero]
      rw [step]
      refine ⟨a,b,fun x mem => by have := low x mem; omega,fun i t c' at_ => ?_⟩
      unfold WasmLink.Parse.counted
      rw [ite_eq_right zero]
      have := low _ (List.mem_of_getElem? at_)
      simp only at this
      rw [show t-n = (t-(n+1))+1 by omega]
      simpa using d i t c' at_

theorem lookup_at {parts : List WasmLink.Tables.Part} {id : UInt8} (known : id ≠ 0) (nodup : ((parts.filter (·.1 != 0)).map (·.1)).Nodup) :
    ∀ {t : Nat} {b : ByteArray}, parts[t]? = some (id,b) → parts.lookup id = some b := by
  induction parts with
  | nil => intro t b h; simp at h
  | cons p parts ih =>
    intro t b h
    obtain ⟨m,c⟩ := p
    rw [List.lookup_cons]
    have tail : ((parts.filter (·.1 != 0)).map (·.1)).Nodup := by
      by_cases z : (m != 0) = true
      · rw [List.filter_cons,ite_eq_left z,List.map_cons,List.nodup_cons] at nodup; exact nodup.2
      · rwa [List.filter_cons,ite_eq_right z] at nodup
    cases t with
    | zero => simp at h; obtain ⟨rfl,rfl⟩ := h; simp
    | succ t =>
      have h : parts[t]? = some (id,b) := by simpa using h
      have ne : (id == m) = false := by
        cases e : id == m with
        | false => rfl
        | true =>
          have : id = m := by simpa using e
          subst this
          rw [List.filter_cons,ite_eq_left (by simpa using known),List.map_cons,List.nodup_cons] at nodup
          exact (nodup.1 (List.mem_map.mpr ⟨(id,b),List.mem_filter (p := fun p : WasmLink.Tables.Part => p.1 != 0) |>.mpr ⟨List.mem_of_getElem? h,by simpa using known⟩,rfl⟩)).elim
      rw [ne]
      exact ih tail h

theorem lookup_none {parts : List WasmLink.Tables.Part} {id : UInt8} (no : ∀ p ∈ parts, p.1 ≠ id) : parts.lookup id = none := by
  induction parts with
  | nil => rfl
  | cons p parts ih =>
    obtain ⟨m,c⟩ := p
    rw [List.lookup_cons,show (id == m) = false by simpa using (no _ List.mem_cons_self).symm]
    exact ih fun q mem => no q (List.mem_cons_of_mem _ mem)

/-- The sections by number and by id. -/
theorem placed_stand {α β : Type} {ss : _root_.Array WasmLink.Section} {id : UInt8} (known : id ≠ 0) {g : Get α} {bytes_ : α → ByteArray} {held : β → List (Nat × α) → Prop}
    {o : β} {ws : List α} (nodup : (((ss.toList.map fun s => (s.id,s.contents)).filter (·.1 != 0)).map (·.1)).Nodup)
    (h : Placed (ss.toList.map fun s => (s.id,s.contents)) id g bytes_ held o ws) : ∃ at_, held o at_.toList ∧ Stand ss id g bytes_ at_ ws := by
  obtain ⟨at_,is,items,read,none_⟩ := h
  refine ⟨at_,is,items,fun t s there e => ?_,fun no => none_ ?_⟩
  · refine read _ (lookup_at known nodup (t := t) ?_)
    rw [List.getElem?_map,_root_.Array.getElem?_toList,there,← e]; rfl
  · refine lookup_none fun p mem => ?_
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mem
    obtain ⟨t,at_⟩ := List.getElem?_of_mem ms
    exact no t s (by simpa using at_)

/-- The object after the linking section. -/
structure Linked (file : ObjectFile) (ss : _root_.Array WasmLink.Section) (o o' : Object) : Prop where
  steps : ∃ (l : parse.Linking) (o1 : Object) (v : alloc.vec.Vec Symbol) (segments : Option (List WasmLink.Segment)),
    LinkingHeld (WasmLink.number file.module ss) o o1 l file.symbols.toList segments file.comdats file.inits ∧
    (segments = some file.segments.toList ∨ segments = none ∧ file.segments = file.module.data.map fun _ => { «name» := "", align := 0, flags := 0 }) ∧
    Extended { o1 with symbols := l.symbols.rows } l.symbols.tables.val v ∧ o' = { o1 with symbols := v, constructors := l.constructors, comdats := l.comdats, import_constraints := l.symbols.import_constraints }

theorem link_ran {path : String} {ss : _root_.Array WasmLink.Section} {file : ObjectFile} (dec : WasmLink.decodeObject path file.module ss = .ok file)
    {b ids : Slice Std.U8} (count : ids.val.length = ss.size) {c : WasmLink.Custom} (first : file.module.customs.find? (·.name == "linking") = some c)
    (is : bytes b.val = c.data) {o o' : Object} (refers : Referred o file.module)
    (few : o.imports.val.length + o.globals.val.length + o.tag_imports.val.length + o.tables.val.length ≤ Std.Usize.max)
    (run : parse.link b ids o = ok (.Ok (),o')) : Linked file ss o o' := by
  obtain ⟨linking,start,parts,cs,is_,there,version,frames_,p8,p5,p7,e7,p6,e6⟩ := WasmLink.Parse.decoded_linking dec
  cases first.symm.trans there
  rw [← is] at version frames_
  have held := linking_held refers b ids count few version frames_ p8 p5 p7 p6
  unfold parse.link at run
  obtain ⟨⟨x,o1⟩,ran,run⟩ := bound run
  cases x with | Err e => goes run; obtain ⟨_,e_,run⟩ := bound run; cases ok_inj ((passed _).symm.trans e_); cases ok_inj run | Ok l =>
  goes run
  have held := held.got ran
  obtain ⟨v,e,ext⟩ := tables_checked run
  refine ⟨l,o1,v,_,by rw [e7,e6]; exact held,?_,ext,e⟩
  unfold WasmLink.Parse.PartOf at p5
  cases f : parts.toList.lookup 5 with
  | none => rw [f] at p5; exact .inr ⟨rfl,p5⟩
  | some b => exact .inl rfl

theorem stand_size {α : Type} {ss : _root_.Array WasmLink.Section} {n : UInt8} {g : Get α} {bytes_ : α → ByteArray} (takes : WasmLink.Parse.Takes g)
    {at_ : _root_.Array (Nat × α)} {items : List α} (h : Stand ss n g bytes_ at_ items) {N : Nat} (small : ∀ s ∈ ss, s.contents.size ≤ N) : at_.size ≤ N := by
  by_cases some_ : ∃ (t : Nat) (s : WasmLink.Section), ss[t]? = some s ∧ s.id = n
  · obtain ⟨t,s,there,e⟩ := some_
    have := WasmLink.Parse.vec_size (takes.located bytes_) (h.2.1 t s there e)
    have := small s (_root_.Array.mem_of_getElem? there)
    omega
  · rw [h.2.2 fun t s a e => some_ ⟨t,s,a,e⟩]
    exact Nat.zero_le _

theorem rows_length : ∀ (n : Nat) (parts : List WasmLink.Tables.Part), (rows n parts).length ≤ parts.length := by
  intro n parts
  induction parts generalizing n with
  | nil => exact Nat.le_refl _
  | cons p parts ih =>
    unfold rows
    split
    · simpa using ih (n+1)
    · exact Nat.le_succ_of_le (ih (n+1))

theorem sum_length (l : List WasmLink.Tables.Part) : l.length ≤ (l.map (·.2.size + 1)).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

/-- What the frames of a file say, with the numbers of its custom sections. -/
structure Laidout (b : ByteArray) (m : Module) (ss : _root_.Array WasmLink.Section) (N : Nat) : Prop where
  layout : WasmLink.readLayout b = .ok (m,ss)
  nodup : (((ss.toList.map fun s => (s.id,s.contents)).filter (·.1 != 0)).map (·.1)).Nodup
  small : ∀ s ∈ ss, s.contents.size ≤ N
  few : ss.size ≤ N
  total : (ss.toList.map (·.contents.size)).sum ≤ N
  customs : (rows 0 (ss.toList.map fun s => (s.id,s.contents))).map (·.2) = m.customs.toList
  up : (rows 0 (ss.toList.map fun s => (s.id,s.contents))).Pairwise (·.1 < ·.1)
  numbers : ∀ (i t : Nat) (c : WasmLink.Custom), (rows 0 (ss.toList.map fun s => (s.id,s.contents)))[i]? = some (t,c) →
    (WasmLink.number m ss).customs[t]? = some (some i)
  each_ : ∀ s ∈ ss, s.id = 0 → ∃ c, WasmLink.Tables.customSection.get s.contents = .ok c

theorem mapM_each {α β : Type} {f : α → CoreLink.Result β} {l : List α} : ∀ {r : List β}, l.mapM f = .ok r → ∀ a ∈ l, ∃ b, f a = .ok b := by
  induction l with
  | nil => intro r _ a mem; cases mem
  | cons x l ih =>
    intro r h a mem
    rw [List.mapM_cons] at h
    obtain ⟨y,one,h⟩ := CoreLink.bind_ok.1 h
    obtain ⟨ys,rest,h⟩ := CoreLink.bind_ok.1 h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,one⟩
    · exact ih rest a mem

theorem laidout {b : ByteArray} {m : Module} {ss : _root_.Array WasmLink.Section} (layout : WasmLink.readLayout b = .ok (m,ss)) : Laidout b m ss b.size ∧
    ∃ parts, WasmLink.Tables.frames.get (b.extract WasmLink.Tables.header.size b.size) = .ok parts ∧ parts.toList = ss.toList.map (fun s => (s.id,s.contents)) ∧
      WasmLink.Tables.tables (parts.toList.filter (·.1 != 0)) m.customs = .ok m := by
  obtain ⟨parts,read,same,sub⟩ := WasmLink.Parse.layout_frames layout
  have sum := WasmLink.Parse.frames_sum read
  have shorter : (b.extract WasmLink.Tables.header.size b.size).size ≤ b.size := by simp
  have dec := (WasmLink.readLayout_ok layout).1
  unfold WasmLink.Tables.decode at dec
  obtain ⟨_,_,dec⟩ := CoreLink.bind_ok.1 dec
  obtain ⟨parts',read',dec⟩ := CoreLink.bind_ok.1 dec
  cases read.symm.trans read'
  obtain ⟨customs,mapped,dec⟩ := CoreLink.bind_ok.1 dec
  have all_ := WasmLink.Parse.tables_customs dec
  rw [← same] at mapped sum sub
  have sum : ((ss.toList.map fun s => (s.id,s.contents)).map (·.2.size + 1)).sum ≤ _ := sum
  obtain ⟨r1,r2,-,r4⟩ := rows_at (n := 0) (k := 0) mapped
  have weigh (l : List WasmLink.Section) : (l.map (·.contents.size)).sum ≤ ((l.map fun s => (s.id,s.contents)).map (·.2.size + 1)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons s l ih => simp only [List.map_cons,List.sum_cons]; omega
  refine ⟨⟨layout,sub.nodup (by decide),fun s mem => ?_,?_,?_,by rw [r1,all_],r2,fun i t c h => ?_,fun s mem zero => ?_⟩,parts,read,same.symm,by rw [all_]; exact dec⟩
  · have := WasmLink.Parse.sum_member (l := (ss.toList.map fun s => (s.id,s.contents)).map (·.2.size + 1)) (x := s.contents.size + 1)
      (List.mem_map.mpr ⟨(s.id,s.contents),List.mem_map.mpr ⟨s,by simpa using mem,rfl⟩,rfl⟩)
    omega
  · have := sum_length (ss.toList.map fun s => (s.id,s.contents))
    simp only [List.length_map,_root_.Array.length_toList] at this
    omega
  · have := weigh ss.toList; omega
  · have := r4 i t c h
    rw [← WasmLink.Parse.number_customs m,_root_.Array.getElem?_toList] at this
    simpa using this
  · obtain ⟨c,h⟩ := mapM_each mapped (s.id,s.contents) (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,by simpa using mem,rfl⟩,by simp [zero]⟩)
    exact ⟨c,h⟩

theorem linked_kinds {file : ObjectFile} {ss : _root_.Array WasmLink.Section} {o o' : Object} (h : Linked file ss o o') : ∃ kinds, Kinds (alloc.vec.Vec.deref o'.symbols) kinds := by
  obtain ⟨l,o1,v,segments,held,-,ext,rfl⟩ := h
  have first : List.Forall₂ (fun (s : Symbol) k => s.kind = code k) l.symbols.rows.val (file.symbols.toList.map (·.kind)) := by
    rw [List.forall₂_map_right_iff]
    exact held.symbols.imp fun _ _ h => h.kind
  unfold Kinds
  rw [deref_val]
  rcases ext with rfl | ⟨i,_,e,-⟩
  · exact ⟨_,first⟩
  · exact ⟨_ ++ [.table],by rw [e]; exact List.rel_append first (.cons rfl .nil)⟩

/-- The names and flags of segments leave the rest of them alone. -/
theorem linked_rest {file : ObjectFile} {ss : _root_.Array WasmLink.Section} {o o' : Object} (h : Linked file ss o o') :
    (∃ data names strings, { o' with symbols := o.symbols, constructors := o.constructors, comdats := o.comdats, import_constraints := o.import_constraints } =
      { o with data := data, data_names := names, data_strings := strings }) ∧
    List.Forall₂ (fun c c' : Part => c'.bytes = c.bytes ∧ c'.start = c.start ∧ c'.relocs = c.relocs) o.data.val o'.data.val := by
  obtain ⟨l,o1,v,segments,held,-,-,rfl⟩ := h
  have segs := held.segments
  cases segments with
  | none =>
    obtain rfl : o1 = o := segs
    exact ⟨⟨o1.data,o1.data_names,o1.data_strings,rfl⟩,forall₂_self _ fun _ _ => ⟨rfl,rfl,rfl⟩⟩
  | some ws =>
    obtain ⟨data,names,strings,rfl,len,infos⟩ := segs
    refine ⟨⟨data,names,strings,rfl⟩,forall₂_places infos.count fun i c c' hc hc' => ?_⟩
    have lt : i < ws.length := by have := (List.getElem?_eq_some_iff.mp hc).1; omega
    obtain ⟨c1,n,t,e,-,-,j,-,-,-,is⟩ := infos.done_ i ws[i] c (List.getElem?_eq_getElem lt) hc
    cases e.symm.trans hc'
    rw [is]
    exact ⟨rfl,rfl,rfl⟩

theorem fresh_bare {c : Part} {start : Nat} {w : ByteArray} (h : Fresh c start w) : Bare c start w :=
  ⟨by unfold Blank; rw [h.1],h.2.1,h.2.2⟩

/-- **The object is ready for its relocations.** -/
theorem waits_of {nm : String} {file : ObjectFile} {ss : _root_.Array WasmLink.Section} {N : Nat} {b : ByteArray} (laid : Laidout b file.module ss N)
    (short : 4 * N ≤ Std.Usize.max) {m : bald_wasm_object_sections.Module} {o0 o1 o2 o3 : Object} {ids : Slice Std.U8} (ids_ : ids.val.map raw = ss.toList.map (·.id))
    (begun : Begun nm m o0) (held : ModuleHeld (ss.toList.map fun s => (s.id,s.contents)) m file.module) {found : parse.Customs}
    (customs_ : CustomsHeld (rows 0 (ss.toList.map fun s => (s.id,s.contents))) o0 found o1) (named_ : ∃ names, o2 = { o1 with debug_names := names })
    (linked : Linked file ss o2 o3) :
    Waits file ss ids { o3 with code_ref_funcs := false, custom_type_relocs := false } := by
  obtain ⟨⟨data,names,strings,rest⟩,data_⟩ := linked_rest linked
  obtain ⟨names_,rfl⟩ := named_
  have code_ : o3.code = m.code := by
    have := congrArg (·.code) rest
    simp only at this
    rw [this,customs_.same]; exact begun.own.2.2
  have globals_ : o3.defined_globals = m.globals.chunks := by
    have := congrArg (·.defined_globals) rest
    simp only at this
    rw [this,customs_.same]; exact begun.globals.2.2
  have custom_ : o3.custom = o1.custom := congrArg (·.custom) rest
  have data0 : o1.data = m.data.chunks := by rw [customs_.same]; exact begun.data.1
  obtain ⟨at1,h1,s1⟩ := placed_stand (by decide) laid.nodup held.code
  obtain ⟨at2,h2,s2⟩ := placed_stand (by decide) laid.nodup held.data
  obtain ⟨at3,h3,s3⟩ := placed_stand (by decide) laid.nodup held.globals
  have n1 := stand_size WasmLink.Parse.Takes.blob s1 laid.small
  have n2 := stand_size WasmLink.Parse.Takes.data s2 laid.small
  have n3 := stand_size WasmLink.Parse.Takes.global s3 laid.small
  have l1 := h1.length_eq
  have l2 := h2.chunks.length_eq
  have l3 := h3.chunks.length_eq
  have l4 := customs_.custom.length_eq
  have l5 := data_.length_eq
  have l6 := rows_length 0 (ss.toList.map fun s => (s.id,s.contents))
  have l7 := List.length_filter_le (fun x : Nat × WasmLink.Custom => keeps x.2) (rows 0 (ss.toList.map fun s => (s.id,s.contents)))
  have n4 := laid.few
  simp only [List.length_map,_root_.Array.length_toList] at l1 l2 l3 l6
  have kinds_ : ∃ kinds, Kinds (alloc.vec.Vec.deref o3.symbols) kinds := linked_kinds linked
  refine ⟨ids_,kinds_,⟨at1,?_,?_⟩,⟨at2,s2,?_⟩,?_,?_,?_,?_,⟨_,rfl⟩⟩
  · rw [_root_.Array.toList_map]; exact s1
  · change List.Forall₂ _ o3.code.val _
    rw [code_]; exact h1.imp fun _ _ h => fresh_bare h
  · change List.Forall₂ _ o3.data.val _
    have back : List.Forall₂ (fun c' c : Part => c'.bytes = c.bytes ∧ c'.start = c.start ∧ c'.relocs = c.relocs) o3.data.val o1.data.val := data_.flip
    rw [data0] at back
    refine forall₂_trans (fun c' c w a h => ?_) back h2.chunks
    have h := fresh_bare h
    unfold Bare Blank at h ⊢
    rw [a.1,a.2.1,a.2.2]; exact h
  · intro c mem
    change c ∈ o3.defined_globals.val at mem
    rw [globals_] at mem
    obtain ⟨w,-,h⟩ := forall₂_left h3.chunks c mem
    exact (fresh_bare h).1
  · intro c mem
    change c ∈ o3.custom.val at mem
    rw [custom_] at mem
    obtain ⟨x,mx,h,-,bare⟩ := forall₂_left customs_.custom c mem
    obtain ⟨mx,-⟩ := List.mem_filter.mp mx
    obtain ⟨i,hi⟩ := List.getElem?_of_mem mx
    refine ⟨i,x.2,?_,?_,fresh_bare bare⟩
    · rw [h]; exact laid.numbers i x.1 x.2 hi
    · have := congrArg (·[i]?) laid.customs
      simp only [List.getElem?_map,hi,Option.map_some,_root_.Array.getElem?_toList] at this
      exact this.symm
  · change o3.custom.val.Pairwise _
    rw [custom_]
    have same : o1.custom.val.map (·.section.val) = ((rows 0 (ss.toList.map fun s => (s.id,s.contents))).filter (keeps ·.2)).map (·.1) := by
      have := customs_.custom
      generalize o1.custom.val = l at this
      generalize (rows 0 (ss.toList.map fun s => (s.id,s.contents))).filter (keeps ·.2) = l' at this
      induction this with
      | nil => rfl
      | cons one _ ih => rw [List.map_cons,List.map_cons,ih,one.1]
    have up : (((rows 0 (ss.toList.map fun s => (s.id,s.contents))).filter (keeps ·.2)).map (·.1)).Pairwise (· < ·) :=
      List.pairwise_map.mpr (laid.up.filter _)
    rw [← same,List.pairwise_map] at up
    exact up.imp fun h => Nat.ne_of_lt h
  · change o3.code.val.length + o3.data.val.length + o3.defined_globals.val.length + o3.custom.val.length ≤ _
    rw [code_,globals_,custom_]
    have l5 : o1.data.val.length = o3.data.val.length := l5
    rw [data0] at l5
    omega

/-- **How Bald makes an object from a file that the Lean linker accepts too.** Each stage has what the Lean linker finds. -/
structure Stages (file : ObjectFile) (ss : _root_.Array WasmLink.Section) (nm : String) (o : Object) : Prop where
  steps : ∃ (m : bald_wasm_object_sections.Module) (o0 o1 o2 o3 o4 : Object) (found : parse.Customs),
    ModuleHeld (ss.toList.map fun s => (s.id,s.contents)) m file.module ∧ Begun nm m o0 ∧
    CustomsHeld (rows 0 (ss.toList.map fun s => (s.id,s.contents))) o0 found o1 ∧ (∃ names, o2 = { o1 with debug_names := names }) ∧ Linked file ss o2 o3 ∧
    RelocsHeld file ss ((file.module.customs.toList.filter isList).map listOf) { o3 with code_ref_funcs := false, custom_type_relocs := false } o4 ∧
    List.Forall₂ (Marked256 (alloc.vec.Vec.deref o4.data)) o4.symbols.val o.symbols.val ∧ o = scanned { o4 with symbols := o.symbols, elements := o.elements } o

theorem word_max : 2^32 ≤ Std.Usize.max + 1 := by have := Std.Usize.bounds_eq; scalar_tac

theorem spaces_few (is : List WasmLink.Import) : (ofSpace .func is).length + (ofSpace .global is).length + (ofSpace .tag is).length + (ofSpace .table is).length ≤ is.length := by
  unfold ofSpace
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [List.filter_cons,List.length_cons]
    cases i.item.space <;> simp <;> omega

theorem imports_few {parts : List WasmLink.Tables.Part} {customs : _root_.Array WasmLink.Custom} {m : Module} (h : WasmLink.Tables.tables parts customs = .ok m) :
    m.imports.size < 2^32 := by
  unfold WasmLink.Tables.tables at h
  obtain ⟨_,_,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨_,_,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨imports,found,h⟩ := CoreLink.bind_ok.1 h
  iterate 13 obtain ⟨_,_,h⟩ := CoreLink.bind_ok.1 h
  cases h
  rcases WasmLink.Parse.find_whole found with ⟨-,e⟩ | ⟨b,-,got⟩
  · simp only [e]; decide
  · exact WasmLink.Parse.vec_count got

/-- The payloads of relocation sections are parts of the file. -/
theorem lists_total (parts : List WasmLink.Tables.Part) : ∀ n, (((rows n parts).filter (isList ·.2)).map (·.2.data.size)).sum ≤ (parts.map (·.2.size)).sum := by
  induction parts with
  | nil => intro n; exact Nat.le_refl _
  | cons p parts ih =>
    intro n
    have := ih (n+1)
    unfold rows
    split
    · rename_i c zero is
      have size : c.data.size ≤ p.2.size := by
        unfold WasmLink.Tables.customSection at is
        obtain ⟨⟨nm,start⟩,-,is⟩ := CoreLink.bind_ok.1 is
        cases is
        simp
      rw [List.filter_cons]
      split <;> simp only [List.map_cons,List.sum_cons] <;> omega
    · simp only [List.map_cons,List.sum_cons]; omega

theorem inner_held {path nm : String} {whole : ByteArray} {file : ObjectFile} (h : WasmLink.readWritten path whole = .ok file) (short : 4 * whole.size ≤ Std.Usize.max)
    {rest b : Slice Std.U8}
    (cut : bytes rest.val = whole.extract WasmLink.Tables.header.size whole.size) {frames : bald_wasm_object_sections.Frames}
    (framed_ : bald_wasm_object_sections.frames rest = ok (.Ok frames)) {o : Object} (run : parse.parse_inner nm b frames false = ok (.Ok o)) :
    ∃ ss, Laidout whole file.module ss whole.size ∧ Stages file ss nm o := by
  obtain ⟨ss,layout,reads⟩ := object_relocations h
  obtain ⟨laid,parts,found_,same,tables_⟩ := laidout layout
  have h' := CoreLink.bind_ok.1 (WasmLink.label_ok h)
  obtain ⟨⟨m',ss'⟩,layout',h'⟩ := h'
  cases layout.symm.trans layout'
  obtain ⟨file',dec,h'⟩ := CoreLink.bind_ok.1 h'
  obtain ⟨_,_,h'⟩ := CoreLink.bind_ok.1 h'
  cases h'
  obtain ⟨framed,module_⟩ := (sections_read rest (by rw [cut]; exact found_) tables_).got framed_
  rw [same] at framed module_
  obtain ⟨m,o0,o1,o2,o3,o4,found,link_,syms,ad,made,begun,customs_,link_eq,names_,linked,relocs,marked,syms_,last⟩ := inner_steps run
  have held := module_.got made
  have customs_ := customs_read framed (fun p mem zero => by
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mem
    exact laid.each_ s (by simpa using ms) zero) begun.custom customs_
  have refers0 := begun_refers begun held
  have refers2 : Referred o2 file.module := by
    obtain ⟨n,rfl⟩ := names_
    refine refers0.same ?_ ?_ ?_ <;> rw [customs_.same] <;> simp
  have ids_ : (alloc.vec.Vec.deref frames.ids).val.map raw = ss.toList.map (·.id) := by
    rw [deref_val,framed.1,List.map_map]; rfl
  have count : (alloc.vec.Vec.deref frames.ids).val.length = ss.size := by simpa using congrArg List.length ids_
  obtain ⟨linking,-,-,-,-,there,-⟩ := WasmLink.Parse.decoded_linking dec
  have link_is : bytes link_.val = linking.data := by
    have a := customs_.linking
    have b : (((rows 0 (ss.toList.map fun s => (s.id,s.contents))).find? (·.2.name == "linking"))).map (·.2) = some linking := by
      have := List.find?_map (f := fun x : Nat × WasmLink.Custom => x.2) (p := fun c => c.name == "linking") (l := rows 0 (ss.toList.map fun s => (s.id,s.contents)))
      rw [laid.customs,_root_.Array.find?_toList,there] at this
      exact this.symm
    obtain ⟨x,hx,ex⟩ := Option.map_eq_some_iff.mp b
    rw [link_eq,hx] at a
    rw [← ex]
    exact Option.some.inj a
  have few : o2.imports.val.length + o2.globals.val.length + o2.tag_imports.val.length + o2.tables.val.length ≤ Std.Usize.max := by
    rw [refers2.functions.length_eq,refers2.globals.length_eq,refers2.tags.length_eq,refers2.tables.length_eq]
    have := spaces_few file.module.imports.toList
    have := imports_few tables_
    have small := word_max
    simp only [_root_.Array.length_toList] at *
    omega
  have linked := link_ran dec count there link_is refers2 few linked
  have waits := waits_of laid short ids_ begun held customs_ names_ linked
  have relocs := (reads waits (alloc.vec.Vec.deref found.relocations) (by
    rw [deref_val,customs_.lists,← laid.customs,List.filter_map,List.map_map]; rfl) (by
    have a := lists_total (ss.toList.map fun s => (s.id,s.contents)) 0
    have b : total (alloc.vec.Vec.deref found.relocations).val = ((found.relocations.val.map (bytes ·.val)).map (·.size)).sum := by
      rw [deref_val,List.map_map]
      unfold total
      congr 1
      exact List.map_congr_left fun x _ => (bytes_size _).symm
    have c := laid.total
    rw [customs_.lists] at b
    rw [List.map_map] at a
    have a : _ ≤ (ss.toList.map (·.contents.size)).sum := a
    rw [List.map_map] at b
    rw [b]
    exact Nat.le_trans a (by omega))).got relocs
  refine ⟨ss,laid,m,o0,o1,o2,o3,o4,found,held,begun,customs_,names_,linked,relocs,?_,last⟩
  have := addressable_ran marked
  rw [← syms_,deref_val,deref_val] at this
  exact this

theorem header_inside {path : String} {b : ByteArray} {file : ObjectFile} (h : WasmLink.readWritten path b = .ok file) : 8 ≤ b.size := by
  obtain ⟨⟨m,ss⟩,layout,-⟩ := CoreLink.bind_ok.1 (WasmLink.label_ok h)
  have dec := (WasmLink.readLayout_ok layout).1
  unfold WasmLink.Tables.decode at dec
  obtain ⟨_,start,-⟩ := CoreLink.bind_ok.1 dec
  have start := CoreLink.require_ok.1 start
  simp only [Bool.and_eq_true,decide_eq_true_eq] at start
  exact start.1

/-- **The object that Bald reads from a file is what the file says**, if the Lean linker accepts the file too. A file of a quarter of all memory is too long. -/
theorem object_held {path nm : String} {b : Slice Std.U8} {file : ObjectFile} (h : WasmLink.readWritten path (bytes b.val) = .ok file) (short : 4 * b.val.length ≤ Std.Usize.max)
    {o : Object} (run : parse.parse_checked nm b false = ok (.Ok o)) :
    ∃ ss, Laidout (bytes b.val) file.module ss b.val.length ∧ Stages file ss nm o := by
  unfold parse.parse_checked at run
  goes run
  obtain ⟨head_,-,run⟩ := bound run
  goes run
  by_cases other : (!head_) = true
  · rw [ite_eq_left other] at run
    goes run
    goes run
    cases ok_inj run
  rw [ite_eq_right other] at run
  obtain ⟨rest,cut,run⟩ := bound run
  obtain ⟨x,framed_,run⟩ := bound run
  cases x with | Err e => no run | Ok frames =>
  goes run
  obtain ⟨x,inner,run⟩ := bound run
  cases x with | Err e => no run | Ok o' =>
  goes run
  obtain ⟨x,-,run⟩ := bound run
  cases x with | Err e => no run | Ok _ =>
  goes run
  obtain ⟨none_,-,run⟩ := bound run
  have same : o' = o := by
    by_cases e : none_ = true
    · rw [ite_eq_left e] at run
      cases ok_inj run; rfl
    · rw [ite_eq_right e] at run
      obtain ⟨_,-,run⟩ := bound run
      obtain ⟨x,-,run⟩ := bound run
      cases x with | Err e => no run | Ok _ =>
      goes run
      cases ok_inj run; rfl
  subst same
  have rest_ : bytes rest.val = (bytes b.val).extract WasmLink.Tables.header.size (bytes b.val).size := by
    have inside := header_inside h
    rw [bytes_size] at inside
    obtain ⟨s,cut',is,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 8#usize } b inside)
    cases ok_inj (cut'.symm.trans cut)
    rw [is,bytes_size,extract_bytes,List.take_length]; rfl
  rw [← bytes_size b.val] at short ⊢
  exact inner_held h short rest_ framed_ inner

#print axioms link_ran
#print axioms laidout
#print axioms inner_held
#print axioms object_held
end WasmParse
