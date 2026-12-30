import WasmParseReplay
import WasmLinkParseShares

/-! The relocations of an object file are, for each of its parts, those that the Lean linker has. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Fixup SymbolKind ObjectFile)
open WasmLink.Parse (Listed part Stand Lists isId isList listOf ReadsList)
namespace WasmParse
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- A chunk without relocations, which stands at `start` in its section and has the bytes `w`. -/
def Bare (c : Part) (start : Nat) (w : ByteArray) : Prop := Blank c ∧ c.start.val = start ∧ bytes c.bytes.val = w

/-- What Bald has of the object file before it reads the relocations. `ids` are the ids of its sections `ss`. -/
structure Waits (file : ObjectFile) (ss : _root_.Array WasmLink.Section) (ids : Slice Std.U8) (o : Object) : Prop where
  ids_ : ids.val.map raw = ss.toList.map (·.id)
  kinds_ : ∃ kinds, Kinds (alloc.vec.Vec.deref o.symbols) kinds
  code : ∃ at_, Stand ss 10 Codec.blob.get id at_ (file.module.functions.map (·.body)).toList ∧ List.Forall₂ (fun c w => Bare c w.1 w.2) o.code.val at_.toList
  data : ∃ at_, Stand ss 11 WasmLink.Tables.dataEntry.get (·.bytes) at_ file.module.data.toList ∧
    List.Forall₂ (fun c w => Bare c w.1 w.2.bytes) o.data.val at_.toList
  globals : ∀ c ∈ o.defined_globals.val, Blank c
  custom : ∀ c ∈ o.custom.val, ∃ i d, (WasmLink.number file.module ss).customs[c.section.val]? = some (some i) ∧ file.module.customs[i]? = some d ∧
    Bare c.chunk 0 d.data
  apart : o.custom.val.Pairwise fun a b => a.section.val ≠ b.section.val
  few : o.code.val.length + o.data.val.length + o.defined_globals.val.length + o.custom.val.length ≤ Std.Usize.max
  types : ∃ n, bald_wasm_types.types.InputTypes.len o.type_info = ok n

/-- Chunk `c'` is `c` with the relocations `fs`, which are among the records `rel`. -/
structure Holding (rel : Relocations) (fs : List Fixup) (c c' : Part) : Prop where
  chunk : ∃ s, c' = { flagged (fs.any (tabled ·.kind)) c with relocs := s }
  inside : Ending (listed rel).length c'.relocs
  records : List.Forall₂ Is (((listed rel).drop c'.relocs.start.val).take (c'.relocs.end.val-c'.relocs.start.val)) fs
  /-- Each field for a LEB128 number has the longest spelling. -/
  longest : ∀ f ∈ fs, WasmLink.Parse.padded (bytes c.bytes.val) f.offset (WasmLink.Parse.width f.kind) = true

theorem Given.holding {rel : Relocations} {ys : List Fixup} {c c' : Part} (h : Given rel ys c c') : Holding rel ((placed c).item.share ys) c c' := by
  obtain ⟨s,is⟩ := h.chunk
  refine ⟨⟨s,?_⟩,h.inside,h.records,h.longest⟩
  have same : ((placed c).item.share ys).any (tabled ·.kind) = (ys.filter (placed c).item.holds).any (tabled ·.kind) := by
    unfold WasmLink.Parse.Item.share
    rw [List.any_map]; rfl
  rw [same]; exact is

/-- Each field for a LEB128 number in a part of the file has the longest spelling. -/
def Spelled (body : ByteArray) (fs : List Fixup) : Prop := ∀ f ∈ fs, WasmLink.Parse.padded body f.offset (WasmLink.Parse.width f.kind) = true

/-- **Bald's objects have the relocations of their files**: each function, segment and kept custom section has those that the Lean linker gives it. -/
structure RelocsHeld (file : ObjectFile) (ss : _root_.Array WasmLink.Section) (lists : List Listed) (o o' : Object) : Prop where
  same : o' = { o with code := o'.code, data := o'.data, custom := o'.custom, relocations := o'.relocations, code_ref_funcs :=
      o.code_ref_funcs || (part (isId ss 10) lists).any (refers_to (alloc.vec.Vec.deref o.code) true), custom_type_relocs :=
      o.custom_type_relocs || (part (isId ss 0) lists).any (·.kind == 6) }
  code : List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding o'.relocations c.2.toList c.1 c') (o.code.val.zip file.code.toList) o'.code.val
  data : List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding o'.relocations c.2.toList c.1 c') (o.data.val.zip file.data.toList) o'.data.val
  custom : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧ ∃ (i : Nat) (fs : _root_.Array Fixup),
    (WasmLink.number file.module ss).customs[c.section.val]? = some (some i) ∧ file.custom[i]? = some fs ∧ Holding o'.relocations fs.toList c.chunk c'.chunk)
      o.custom.val o'.custom.val
  /-- What Bald asks of the fields in function bodies and segments. -/
  codeSpelled : ∀ x ∈ file.module.functions.toList.zip file.code.toList, Spelled x.1.body x.2.toList
  dataSpelled : ∀ x ∈ file.module.data.toList.zip file.data.toList, Spelled x.1.bytes x.2.toList

theorem kind_id {ids : Slice Std.U8} {ss : _root_.Array WasmLink.Section} (h : ids.val.map raw = ss.toList.map (·.id)) (n : Std.U8) :
    isKind ids n = isId ss (raw n) := by
  funext t
  have here := congrArg (·[t]?) h
  simp only [List.getElem?_map,_root_.Array.getElem?_toList] at here
  unfold isKind isId
  cases a : ids.val[t]? with
  | none =>
    rw [a] at here
    cases b : ss[t]? with
    | none => simp
    | some s => rw [b] at here; cases here
  | some x =>
    rw [a] at here
    cases b : ss[t]? with
    | none => rw [b] at here; cases here
    | some s =>
      rw [b] at here
      have : raw x = s.id := by simpa using here
      simp only [Option.any_some,← this,raw_eq,Option.some.injEq]

theorem item_of {c : Part} {start : Nat} {w : ByteArray} (h : Bare c start w) : (placed c).item = ⟨start,w.size⟩ := by
  obtain ⟨-,a,b⟩ := h
  simp [placed,WasmLink.Parse.Chunk.item,a,b]

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,by simp,one⟩
    · obtain ⟨b,m,r⟩ := ih a mem
      exact ⟨b,List.mem_cons_of_mem _ m,r⟩

theorem holding_all {α : Type} {rel : Relocations} {ys : List Fixup} {bytes_ : α → ByteArray} {l l' : List Part} {ws : List (Nat × α)}
    (bare : List.Forall₂ (fun c w => Bare c w.1 (bytes_ w.2)) l ws) (h : List.Forall₂ (Given rel ys) l l') :
    List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding rel c.2.toList c.1 c')
      (l.zip (ws.map fun w => ((⟨w.1,(bytes_ w.2).size⟩ : WasmLink.Parse.Item).share ys).toArray)) l' := by
  induction bare generalizing l' with
  | nil => cases h; exact .nil
  | cons b _ ih =>
    cases h with
    | cons one rest =>
      refine .cons ?_ (ih rest)
      have := one.holding
      rw [item_of b] at this
      exact this

theorem bare_ready {α : Type} {bytes_ : α → ByteArray} {chunks : Slice Part} {ws : List (Nat × α)}
    (bare : List.Forall₂ (fun c w => Bare c w.1 (bytes_ w.2)) chunks.val ws)
    (apart : WasmLink.Parse.Apart (ws.map fun w => ⟨w.1,(bytes_ w.2).size⟩)) (inside : ∀ w ∈ ws, w.1+(bytes_ w.2).size ≤ Std.Usize.max) : Ready chunks := by
  have same : (places chunks).map (·.item) = ws.map fun w => (⟨w.1,(bytes_ w.2).size⟩ : WasmLink.Parse.Item) := by
    unfold places
    rw [List.map_map]
    generalize chunks.val = l at bare
    clear apart inside
    induction bare with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons,List.map_cons,ih,Function.comp_apply,item_of a]
  refine ⟨⟨by rw [same]; exact apart,fun c mem => ?_⟩,fun c mem => ?_⟩
  · obtain ⟨w,m,-,a,b⟩ := forall₂_left bare c mem
    have := inside w m
    rw [← a,← b,bytes_size] at this
    exact this
  · obtain ⟨w,m,a,-,-⟩ := forall₂_left bare c mem
    rw [a]; exact Nat.lt_irrefl _

theorem spelled_all {α : Type} {rel : Relocations} {bytes_ : α → ByteArray} {l l' : List Part} {ws : List (Nat × α)} {fss : List (_root_.Array Fixup)}
    (bare : List.Forall₂ (fun c w => Bare c w.1 (bytes_ w.2)) l ws)
    (h : List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding rel c.2.toList c.1 c') (l.zip fss) l') :
    ∀ x ∈ (ws.map (·.2)).zip fss, Spelled (bytes_ x.1) x.2.toList := by
  intro x mem
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨one,two⟩ := List.getElem?_zip_eq_some.mp at_
  rw [List.getElem?_map] at one
  obtain ⟨w,hw,e⟩ := Option.map_eq_some_iff.mp one
  have len := bare.length_eq
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hc := List.getElem?_eq_getElem (l := l) (i := i) (by omega)
  have b := (List.forall₂_iff_get.mp bare).2 i (by omega) lt
  have pair : (l.zip fss)[i]? = some (l[i],x.2) := List.getElem?_zip_eq_some.mpr ⟨hc,two⟩
  obtain ⟨c',-,held⟩ := forall₂_left h _ (List.mem_of_getElem? pair)
  have := held.longest
  simp only [List.get_eq_getElem] at b
  rw [← e]
  intro f mf
  have := this f mf
  rw [b.2.2] at this
  exact this

/-- **Bald reads the relocations of an object file as the Lean linker does**, or refuses it. `payloads` are what its relocation sections hold. -/
theorem object_relocations {path : String} {b : ByteArray} {file : ObjectFile} (h : WasmLink.readWritten path b = .ok file) :
    ∃ ss, WasmLink.readLayout b = .ok (file.module,ss) ∧ ∀ {ids : Slice Std.U8} {o : Object}, Waits file ss ids o → ∀ payloads : Slice (Slice Std.U8),
      payloads.val.map (fun b => bytes b.val) = (file.module.customs.toList.filter isList).map (·.data) → total payloads.val ≤ Std.Usize.max →
      Changes (bald_wasm_input_relocs.input_relocs.read_relocations o ids payloads) fun _ o' =>
        RelocsHeld file ss ((file.module.customs.toList.filter isList).map listOf) o o' := by
  obtain ⟨ss,layout,reads,lists⟩ := WasmLink.Parse.object_lists h
  refine ⟨ss,layout,fun {ids o} waits payloads pays room => ?_⟩
  have ten : raw 10#u8 = 10 := by decide
  have eleven : raw 11#u8 = 11 := by decide
  have zero : raw 0#u8 = 0 := by decide
  have id10 := kind_id waits.ids_ 10#u8
  have id11 := kind_id waits.ids_ 11#u8
  have id0 := kind_id waits.ids_ 0#u8
  rw [ten] at id10
  rw [eleven] at id11
  rw [zero] at id0
  obtain ⟨code_,stand1,bare1⟩ := waits.code
  obtain ⟨data_,stand2,bare2⟩ := waits.data
  obtain ⟨share1,clear1⟩ := lists.code _ stand1
  obtain ⟨share2,clear2⟩ := lists.data _ stand2
  have single := WasmLink.Parse.single_of layout
  have width (s) (mem : s ∈ ss) : s.contents.size ≤ Std.Usize.max := by
    obtain ⟨parts,read,same,-⟩ := WasmLink.Parse.layout_frames layout
    have := WasmLink.Parse.frames_small read (s.id,s.contents) (by rw [← same]; exact List.mem_map_of_mem (by simpa using mem))
    have small : 2^32 ≤ Std.Usize.max + 1 := by have := Std.Usize.bounds_eq; scalar_tac
    simp only at this
    omega
  obtain ⟨apart1,in1⟩ := WasmLink.Parse.stand_apart (fun _ _ _ _ h => WasmLink.Parse.blob_ends h) stand1
  obtain ⟨apart2,in2⟩ := WasmLink.Parse.stand_apart (fun _ _ _ _ h => WasmLink.Parse.data_ends h) stand2
  have custom_ (c : CustomPart) (mem : c ∈ o.custom.val) : isId ss 0 c.section.val = true := by
    obtain ⟨i,d,at_,-⟩ := waits.custom c mem
    obtain ⟨-,s,hs,no⟩ := WasmLink.Parse.counted_at (n := 0) (l := ss.toList) (t := c.section.val) (i := i)
      (by rw [← WasmLink.Parse.number_customs file.module,_root_.Array.getElem?_toList]; exact at_)
    simp [isId,show ss[c.section.val]? = some s by simpa using hs,no]
  obtain ⟨kinds,kinds_⟩ := waits.kinds_
  have awaits : Awaits ids o kinds := by
    refine ⟨kinds_,?_,?_,?_,?_,waits.apart,?_,waits.few,⟨?_,?_,?_⟩,waits.types⟩
    · refine bare_ready (bytes_ := id) (by rw [deref_val]; exact bare1) apart1 fun w mem => ?_
      obtain ⟨s,ms,le⟩ := in1 w (by simpa using mem)
      exact Nat.le_trans le (width s ms)
    · refine bare_ready (bytes_ := fun d : WasmLink.Data => d.bytes) (by rw [deref_val]; exact bare2) apart2 fun w mem => ?_
      obtain ⟨s,ms,le⟩ := in2 w (by simpa using mem)
      exact Nat.le_trans le (width s ms)
    · intro c mem s one
      obtain ⟨i,d,-,-,bare⟩ := waits.custom c mem
      refine bare_ready (bytes_ := id) (ws := [(0,d.data)]) (by rw [one]; exact .cons bare .nil) (.cons (by simp) .nil) fun w mem => ?_
      rw [List.mem_singleton.mp mem]
      have := bare.2.2
      simp only [id,← this,bytes_size,Nat.zero_add]
      exact c.chunk.bytes.property
    · intro c mem
      have := custom_ c mem
      rw [← id0] at this
      exact of_decide_eq_true this
    · rintro n (rfl | rfl) t t' a b
      · rw [id10] at a b; exact single.code _ _ a b
      · rw [id11] at a b; exact single.data _ _ a b
    · intro c mem; obtain ⟨w,-,a⟩ := forall₂_left bare1 c mem; exact a.1
    · intro c mem; obtain ⟨w,-,a⟩ := forall₂_left bare2 c mem; exact a.1
    · intro c mem; obtain ⟨_,_,-,-,a⟩ := waits.custom c mem; exact a.1
  have each_ : List.Forall₂ (Payload ids) payloads.val ((file.module.customs.toList.filter isList).map listOf) := by
    have len := congrArg List.length pays
    simp only [List.length_map] at len
    refine forall₂_places (by rw [List.length_map]; exact len.symm) fun i p l hp hl => ?_
    have mem := List.mem_of_getElem? hl
    rw [List.getElem?_map] at hl
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hl
    have same : bytes p.val = c.data := by
      have := congrArg (·[i]?) pays
      simpa [hp,hc] using this
    obtain ⟨mc,yes⟩ := List.mem_filter.mp (List.mem_of_getElem? hc)
    have reads := reads c (by simpa using mc) yes
    have alone {q : Nat → Bool} (is : q (listOf c).1 = true) (one : ∀ a, q a = true → a = (listOf c).1)
        (h : WasmLink.Parse.Spaced (part q ((file.module.customs.toList.filter isList).map listOf))) : Clear (listOf c).2 := by
      rw [WasmLink.Parse.part_one lists.nodup mem is fun a _ e => one _ e] at h
      exact List.Pairwise.isChain h
    refine ⟨by rw [same]; exact reads,lists.up _ mem,?_,?_⟩
    · rcases lists.kind _ mem with k | k | ⟨-,j,d,at_,there⟩
      · exact alone k (fun a e => single.code _ _ e k) clear1
      · exact alone k (fun a e => single.data _ _ e k) clear2
      · obtain ⟨_,-,-,clear⟩ := lists.custom _ j at_ d there
        exact alone (q := (· == (listOf c).1)) (by simp) (fun a e => by simpa using e) clear
    · rw [id10,id11,id0]
      exact (lists.kind _ mem).imp id (Or.imp id (·.1))
  obtain ⟨x,o',run,⟨v,rfl,h⟩ | no⟩ := relocations_read awaits waits.globals payloads lists.nodup each_ room
  swap
  · exact ⟨_,_,run,.inr no⟩
  refine ⟨_,_,run,.inl ⟨v,rfl,?_⟩⟩
  obtain ⟨same,code,data,custom⟩ := h
  rw [id10] at same code
  rw [id11] at data
  rw [id0] at same
  have codes : List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding o'.relocations c.2.toList c.1 c') (o.code.val.zip file.code.toList) o'.code.val := by
    rw [share1]; exact holding_all (bytes_ := id) bare1 code
  have datas : List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding o'.relocations c.2.toList c.1 c') (o.data.val.zip file.data.toList) o'.data.val := by
    rw [share2]; exact holding_all (bytes_ := fun d : WasmLink.Data => d.bytes) bare2 data
  refine ⟨same,codes,datas,forall₂_mem custom fun c mem c' h => ⟨h.1,?_⟩,fun x mem => ?_,?_⟩
  · obtain ⟨i,d,at_,there,bare⟩ := waits.custom c mem
    obtain ⟨fs,hf,is,-⟩ := lists.custom _ i at_ d there
    have := h.2.holding
    rw [item_of bare,← is] at this
    exact ⟨i,fs,at_,hf,this⟩
  · have a := spelled_all (bytes_ := id) bare1 codes
    rw [stand1.1] at a
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨one,two⟩ := List.getElem?_zip_eq_some.mp at_
    exact a (x.1.body,x.2) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨by simpa using congrArg (Option.map (·.body)) one,two⟩))
  · have b := spelled_all (bytes_ := fun d : WasmLink.Data => d.bytes) bare2 datas
    rw [stand2.1] at b
    exact b

#print axioms object_relocations
end WasmParse
