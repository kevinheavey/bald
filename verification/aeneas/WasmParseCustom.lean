import WasmParseRelocated
import PartialLoop

/-! The custom sections of a file: which of them Bald keeps, and which it reads itself. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open PartialLoop (bound)
namespace WasmParse
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem named_list (v : Str) : (named v).toList = v.val.map fun b => Char.ofNat b.val := by
  unfold named CoreLink.spell CoreLink.ofLetters
  rw [String.toList_ofList]
  simp [bytes,raw]

theorem named_eq (v s : Str) : decide (v = s) = (named v == named s) := by
  by_cases h : v = s
  · simp [h]
  · have : named v ≠ named s := fun e => h (named_inj.mp e)
    simp [h,this]

theorem named_starts (v p : Str) : p.val.isPrefixOf v.val = (named v).startsWith (named p) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [List.isPrefixOf_iff_prefix,String.startsWith_string_iff,named_list,named_list]
  constructor
  · rintro ⟨r,e⟩
    exact ⟨r.map _,by rw [← List.map_append,e]⟩
  · rintro ⟨r,e⟩
    have len := congrArg List.length e
    simp only [List.length_append,List.length_map] at len
    have take := congrArg (List.take p.val.length) e
    rw [List.take_left' (by simp),← List.map_take] at take
    have inj : Function.Injective fun b : Std.U8 => Char.ofNat b.val := by
      intro a b h
      have small (c : Std.U8) : (Char.ofNat c.val).toNat = c.val := by
        have := c.hBounds
        have : c.val.isValidChar := Or.inl (by scalar_tac)
        simp [Char.ofNat,this,Char.toNat,Char.ofNatAux,UInt32.toNat]
      have := congrArg Char.toNat h
      simp only [small] at this
      exact UScalar.eq_of_val_eq this
    have front : v.val.take p.val.length <+: v.val := List.take_prefix _ _
    rwa [← List.map_injective_iff.mpr inj take] at front

theorem spelled : named (toStr "linking") = "linking" ∧ named (toStr "target_features") = "target_features" ∧ named (toStr "reloc.") = "reloc." ∧
    named (toStr "name") = "name" ∧ named (toStr "producers") = "producers" := by decide +kernel

/-- Bald reads these itself, or leaves them out. -/
def others : List String := ["target_features","name","producers"]

/-- What Bald does with the custom section `c`, which has the number `at_`. -/
inductive Taken (c : WasmLink.Custom) (at_ : Std.Usize) (found : parse.Customs) (o : Object) (found' : parse.Customs) (o' : Object) : Prop
  | linking (rest : Slice Std.U8) : c.name = "linking" → bytes rest.val = c.data → found.linking = none → found' = { found with linking := some rest } → o' = o →
      Taken c at_ found o found' o'
  | list (rest : Slice Std.U8) (v : alloc.vec.Vec (Slice Std.U8)) : WasmLink.Parse.isList c = true → bytes rest.val = c.data → v.val = found.relocations.val ++ [rest] →
      found' = { found with relocations := v } → o' = o → Taken c at_ found o found' o'
  | read : c.name ∈ others → found'.linking = found.linking → found'.relocations = found.relocations →
      o' = { o with memory64 := o'.memory64, features := o'.features, producers := o'.producers } → Taken c at_ found o found' o'
  | kept (k : CustomPart) (v : alloc.vec.Vec CustomPart) : c.name ≠ "linking" → c.name ∉ others → WasmLink.Parse.isList c = false → v.val = o.custom.val ++ [k] →
      k.section = at_ → CoreLink.named k.name = c.name → Fresh k.chunk 0 c.data → found' = found → o' = { o with custom := v } → Taken c at_ found o found' o'

/-- The next step of a run that returned gave `e`. -/
macro "goes" run:ident : tactic => `(tactic| (obtain ⟨_,e_,$run:ident⟩ := bound $run; cases ok_inj e_))

/-- A step that has refused is not in a run that returned a value. -/
macro "refused" run:ident : tactic => `(tactic| (goes $run; obtain ⟨_,e_,$run:ident⟩ := bound $run; cases ok_inj ((passed _).symm.trans e_); cases ok_inj $run))

def whole_ (rest : Slice Std.U8) : Part :=
  { bytes := rest, start := 0#u32, alignment_and_flags := 0#u8, retain := false, relocs := ⟨0#usize,0#usize⟩, grouped := false, discarded := false, tls := false }

theorem utf8_bytes (v : Str) : Str.utf8 v = bytes v.val := by
  apply ByteArray.ext
  simp only [Str.utf8,bytes,List.data_toByteArray]
  congr 1
  apply List.map_congr_left
  intro b _
  apply UInt8.toNat.inj
  have := b.hBounds
  simp [raw]

theorem owned_name {v : Str} {text : String} (h : Str.Insts.AllocBorrowToOwnedString.to_owned v = ok text) : CoreLink.named text = named v := by
  have u : Str.utf8 v = bytes v.val := utf8_bytes v
  unfold Str.Insts.AllocBorrowToOwnedString.to_owned alloc.string.String.Insts.CoreConvertFromShared0Str.from at h
  change (match String.fromUTF8? (Str.utf8 v) with | some x => ok x | none => fail .panic) = ok text at h
  unfold String.fromUTF8? at h
  split at h
  · rename_i x e
    split at e
    · cases e
      cases ok_inj h
      rw [CoreLink.named,named,← u]; rfl
    · cases e
  · simp at h

theorem custom_taken {b : Slice Std.U8} {c : WasmLink.Custom} (is : WasmLink.Tables.customSection.get (bytes b.val) = .ok c) {at_ : Std.Usize}
    {found found' : parse.Customs} {o o' : Object} (run : parse.custom at_ b found o = ok (.Ok (),found',o')) : Taken c at_ found o found' o' := by
  obtain ⟨n1,n2,n3,n4,n5⟩ := spelled
  unfold WasmLink.Tables.customSection at is
  obtain ⟨⟨nm,start⟩,first,is⟩ := CoreLink.bind_ok.1 is
  cases is
  obtain ⟨x,r,good⟩ := name_meets ⟨b,0#usize⟩ nm start first
  unfold parse.custom at run
  goes run
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj (r.symm.trans e)
  rcases good with ⟨r1,same,pos,v,e,is⟩ | ⟨e,s,e⟩
  swap
  · subst e
    refused run
  subst e
  goes run
  obtain ⟨rest,cut,run⟩ := bound run
  have rest_ : bytes rest.val = (bytes b.val).extract start (bytes b.val).size := by
    have inside : start ≤ (bytes b.val).size := by
      obtain ⟨_,q,a,k⟩ := WasmLink.Parse.get_bind.1 first
      obtain ⟨-,rfl⟩ := WasmLink.Parse.get_pure.1 k
      obtain ⟨n,r,-,c⟩ := WasmLink.Parse.get_bind.1 a
      unfold CoreLink.Get.bytes at c
      split at c
      · cases c; assumption
      · cases c
    rw [bytes_size] at inside
    obtain ⟨s,cut',is,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := r1.pos } b (by rw [pos]; exact inside))
    cases ok_inj (cut'.symm.trans cut)
    rw [is,pos,bytes_size,extract_bytes,List.take_length]
  have eq_ (s : Str) (n : String) (h : named s = n) : core.str.traits.PartialEqStr.eq v s = ok (nm == n) := by
    unfold core.str.traits.PartialEqStr.eq
    rw [named_eq,is,h]
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj ((eq_ _ _ n1).symm.trans e)
  by_cases linking : nm = "linking"
  · rw [ite_eq_left (by simpa using linking)] at run
    goes run
    split at run
    · goes run; goes run; cases ok_inj run
    · rename_i no
      cases ok_inj run
      exact .linking rest linking rest_ (by simpa using no) rfl rfl
  rw [ite_eq_right (by simpa using linking)] at run
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj ((eq_ _ _ n2).symm.trans e)
  by_cases feats : nm = "target_features"
  · rw [ite_eq_left (by simpa using feats)] at run
    obtain ⟨⟨x,v1,b2⟩,-,run⟩ := bound run
    cases x with
    | Err e => refused run
    | Ok u =>
      goes run
      cases ok_inj run
      exact .read (by simp [others,feats]) rfl rfl rfl
  rw [ite_eq_right (by simpa using feats)] at run
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj ((starts v _).symm.trans e)
  rw [named_starts,is,n3] at run
  by_cases list : nm.startsWith "reloc." = true
  · rw [ite_eq_left list] at run
    goes run
    obtain ⟨⟨x,r2⟩,-,run⟩ := bound run
    cases x with
    | Err e => refused run
    | Ok u =>
      goes run
      goes run
      goes run
      split at run
      · goes run; goes run; goes run; cases ok_inj run
      · obtain ⟨v,push,run⟩ := bound run
        cases ok_inj run
        exact .list rest v list rest_ (PartialLoop.pushed _ push) rfl rfl
  rw [ite_eq_right list] at run
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj ((eq_ _ _ n4).symm.trans e)
  by_cases names_ : nm = "name"
  · rw [ite_eq_left (by simpa using names_)] at run
    obtain ⟨⟨x,o1⟩,-,run⟩ := bound run
    cases x with
    | Err e => refused run
    | Ok u =>
      goes run
      cases ok_inj run
      exact .read (by simp [others,names_]) rfl rfl rfl
  rw [ite_eq_right (by simpa using names_)] at run
  obtain ⟨_,e,run⟩ := bound run
  cases ok_inj ((eq_ _ _ n5).symm.trans e)
  by_cases prods : nm = "producers"
  · rw [ite_eq_left (by simpa using prods)] at run
    obtain ⟨⟨x,v1⟩,-,run⟩ := bound run
    cases x with
    | Err e => refused run
    | Ok u =>
      goes run
      cases ok_inj run
      exact .read (by simp [others,prods]) rfl rfl rfl
  rw [ite_eq_right (by simpa using prods)] at run
  goes run
  split at run
  · goes run; goes run; cases ok_inj run
  goes run
  split at run
  · goes run; goes run; cases ok_inj run
  obtain ⟨text,own,run⟩ := bound run
  obtain ⟨k,made,run⟩ := bound run
  have blank : bald_wasm_object.object.Chunk.new rest 0#u32 = ok (whole_ rest) := (Straight.pass rfl _).trans rfl
  cases ok_inj (blank.symm.trans made)
  obtain ⟨w,push,run⟩ := bound run
  cases ok_inj run
  refine .kept _ w linking (by simp [others,feats,names_,prods]) (by simpa [WasmLink.Parse.isList] using list) (PartialLoop.pushed _ push) rfl ?_ ⟨rfl,rfl,rest_⟩ rfl rfl
  rw [← is]
  exact owned_name own

/-! ## All of them -/

/-- The custom sections in `parts` with their numbers, of which the first is `n`. -/
def rows : Nat → List WasmLink.Tables.Part → List (Nat × WasmLink.Custom)
  | _, [] => []
  | n, p :: ps => match p.1 == 0, WasmLink.Tables.customSection.get p.2 with
    | true, .ok c => (n,c) :: rows (n+1) ps
    | _, _ => rows (n+1) ps

/-- Bald keeps this one. -/
def keeps (c : WasmLink.Custom) : Bool := c.name != "linking" && !others.contains c.name && !WasmLink.Parse.isList c

/-- What `customs` has of the object `o0` after the custom sections `cs`. -/
structure CustomsHeld (cs : List (Nat × WasmLink.Custom)) (o0 : Object) (found : parse.Customs) (o : Object) : Prop where
  same : o = { o0 with memory64 := o.memory64, features := o.features, producers := o.producers, custom := o.custom }
  linking : found.linking.map (bytes ·.val) = (cs.find? (·.2.name == "linking")).map (·.2.data)
  lists : found.relocations.val.map (bytes ·.val) = (cs.filter (WasmLink.Parse.isList ·.2)).map (·.2.data)
  custom : List.Forall₂ (fun (k : CustomPart) c => k.section.val = c.1 ∧ CoreLink.named k.name = c.2.name ∧ Fresh k.chunk 0 c.2.data) o.custom.val
    (cs.filter (keeps ·.2))

theorem linking_not_list : ("linking".startsWith "reloc.") = false := by decide +kernel
theorem others_not : ∀ n ∈ others, n ≠ "linking" ∧ n.startsWith "reloc." = false := by decide +kernel

theorem customs_step {cs : List (Nat × WasmLink.Custom)} {o0 o o' : Object} {found found' : parse.Customs} (h : CustomsHeld cs o0 found o) {c : WasmLink.Custom}
    {at_ : Std.Usize} (taken : Taken c at_ found o found' o') : CustomsHeld (cs ++ [(at_.val,c)]) o0 found' o' := by
  obtain ⟨same,linking,lists,custom⟩ := h
  cases taken with
  | linking rest name_ rest_ none_ f e =>
    subst f; subst e
    have no : WasmLink.Parse.isList c = false := by unfold WasmLink.Parse.isList; rw [name_]; exact linking_not_list
    have not_ : keeps c = false := by simp [keeps,name_]
    rw [none_] at linking
    have before : cs.find? (·.2.name == "linking") = none := by
      cases f : cs.find? (·.2.name == "linking") with
      | none => rfl
      | some x => rw [f] at linking; cases linking
    refine ⟨same,?_,?_,?_⟩
    · rw [List.find?_append,before]; simp [name_,rest_]
    · rw [List.filter_append]; simpa [no] using lists
    · rw [List.filter_append]; simpa [not_] using custom
  | list rest v is rest_ v_ f e =>
    subst f; subst e
    have name_ : (c.name == "linking") = false := by
      cases f : c.name == "linking" with
      | false => rfl
      | true =>
        have : c.name = "linking" := by simpa using f
        unfold WasmLink.Parse.isList at is
        rw [this,linking_not_list] at is; cases is
    have not_ : keeps c = false := by simp [keeps,is]
    refine ⟨same,?_,?_,?_⟩
    · rw [List.find?_append]; simpa [name_] using linking
    · rw [List.filter_append,v_,List.map_append,lists]; simp [is,rest_]
    · rw [List.filter_append]; simpa [not_] using custom
  | read name_ l r e =>
    obtain ⟨a,b⟩ := others_not _ name_
    have no : WasmLink.Parse.isList c = false := b
    have not_ : keeps c = false := by simp [keeps,name_]
    refine ⟨?_,?_,?_,?_⟩
    · rw [e]; exact congrArg (fun x : Object => { x with memory64 := o'.memory64, features := o'.features, producers := o'.producers }) same
    · rw [List.find?_append,l]; simpa [a] using linking
    · rw [List.filter_append,r]; simpa [no] using lists
    · rw [List.filter_append,show o'.custom = o.custom by rw [e]]; simpa [not_] using custom
  | kept k v a b no v_ s n bare f e =>
    subst f; subst e
    have yes : keeps c = true := by simp [keeps,a,b,no]
    refine ⟨congrArg (fun x : Object => { x with custom := v }) same,?_,?_,?_⟩
    · rw [List.find?_append]; simpa [a] using linking
    · rw [List.filter_append]; simpa [no] using lists
    · rw [List.filter_append,v_]
      simp only [List.filter_cons,yes,ite_true,List.filter_nil]
      exact List.rel_append custom (.cons ⟨by rw [s],n,bare⟩ .nil)

/-- **Bald takes the custom sections of a file as they are**: the linking section, the relocations in their order, and those that it keeps. -/
theorem customs_read {frames : bald_wasm_object_sections.Frames} {parts : List WasmLink.Tables.Part} (framed : Framed frames.ids frames.bodies parts)
    (all : ∀ p ∈ parts, p.1 = 0 → ∃ c, WasmLink.Tables.customSection.get p.2 = .ok c) {o o' : Object} (empty : o.custom.val = []) {found : parse.Customs}
    (run : parse.customs frames o = ok (.Ok found,o')) : CustomsHeld (rows 0 parts) o found o' := by
  have len1 : frames.ids.val.length = parts.length := by simpa using congrArg List.length framed.1
  have len2 : frames.bodies.val.length = parts.length := by simpa using congrArg List.length framed.2
  suffices go : ∀ (rest : List WasmLink.Tables.Part) (i hi : Std.Usize) (done_ : List (Nat × WasmLink.Custom)) (now : parse.Customs) (o1 : Object),
      parts.drop i.val = rest → hi.val = parts.length → CustomsHeld done_ o now o1 →
      parse.customs_loop frames.ids frames.bodies o1 now ⟨i,hi⟩ = ok (.Ok found,o') → CustomsHeld (done_ ++ rows i.val rest) o found o' by
    refine go parts 0#usize _ [] _ o rfl (by simp [len1]) ⟨rfl,rfl,by simp,by rw [empty]; exact .nil⟩ run
  intro rest
  induction rest with
  | nil =>
    intro i hi done_ now o1 drop hi_ held run
    have over : ¬ i.val < hi.val := by
      have := congrArg List.length drop
      simp only [List.length_drop,List.length_nil] at this
      omega
    unfold parse.customs_loop at run
    rw [loop.eq_def] at run
    have stop : parse.customs_loop.body frames.ids frames.bodies o1 now ⟨i,hi⟩ = ok (.done (.Ok now,o1)) := by
      unfold parse.customs_loop.body
      exact Straight.pass (next_none i hi over) _
    have run := (Straight.pass stop _).symm.trans run
    cases ok_inj run
    simpa [rows] using held
  | cons p rest ih =>
    intro i hi done_ now o1 drop hi_ held run
    have lt : i.val < parts.length := by
      have := congrArg List.length drop
      simp only [List.length_drop,List.length_cons] at this
      omega
    rw [List.drop_eq_getElem_cons lt] at drop
    have here : parts[i.val] = p := (List.cons.inj drop).1
    have later := (List.cons.inj drop).2
    subst here
    obtain ⟨j,next_,jv⟩ := next_some i hi (by omega)
    have id_ : raw frames.ids.val[i.val] = parts[i.val].1 := by
      have := congrArg (·[i.val]?) framed.1
      simpa [len1,lt] using this
    have body_ : bytes frames.bodies.val[i.val].val = parts[i.val].2 := by
      have := congrArg (·[i.val]?) framed.2
      simpa [len2,lt] using this
    have go_ (now' : parse.Customs) (o2 : Object) (cs : List (Nat × WasmLink.Custom)) (h : CustomsHeld (done_ ++ cs) o now' o2)
        (e : rows i.val (parts[i.val] :: rest) = cs ++ rows (i.val+1) rest)
        (run : parse.customs_loop frames.ids frames.bodies o2 now' ⟨j,hi⟩ = ok (.Ok found,o')) : CustomsHeld (done_ ++ rows i.val (parts[i.val] :: rest)) o found o' := by
      have := ih j hi (done_ ++ cs) now' o2 (by rw [jv]; exact later) hi_ h run
      rw [jv,List.append_assoc,← e] at this
      exact this
    unfold parse.customs_loop at run go_
    rw [loop.eq_def] at run
    obtain ⟨_,step,run⟩ := bound run
    have step : parse.customs_loop.body frames.ids frames.bodies o1 now ⟨i,hi⟩ = _ := step
    unfold parse.customs_loop.body at step
    obtain ⟨_,e,step⟩ := bound step
    cases ok_inj (next_.symm.trans e)
    obtain ⟨id2,e,step⟩ := bound step
    have e1 := PartialLoop.got _ e
    rw [List.getElem?_eq_getElem (by omega)] at e1
    cases Option.some.inj e1
    by_cases zero : frames.ids.val[i.val] = 0#u8
    · rw [ite_eq_left zero] at step
      obtain ⟨b,e,step⟩ := bound step
      have e2 := PartialLoop.got _ e
      rw [List.getElem?_eq_getElem (by omega)] at e2
      cases Option.some.inj e2
      obtain ⟨⟨x,now',o2⟩,one,step⟩ := bound step
      have none_ : parts[i.val].1 = 0 := by rw [← id_,zero]; decide
      obtain ⟨c,is⟩ := all _ (List.getElem_mem lt) none_
      cases x with
      | Err e =>
        goes step
        obtain ⟨_,e_,step⟩ := bound step
        cases ok_inj ((passed _).symm.trans e_)
        cases ok_inj step
        cases ok_inj run
      | Ok u =>
        goes step
        cases ok_inj step
        have := customs_step held (custom_taken (by rw [body_]; exact is) one)
        exact go_ _ _ _ this (by simp [rows,none_,is]) run
    · rw [ite_eq_right zero] at step
      cases ok_inj step
      have some_ : (parts[i.val].1 == 0) = false := by
        rw [← id_,show (0 : UInt8) = raw 0#u8 by decide,raw_eq]
        simpa using zero
      exact go_ _ _ [] (by simpa using held) (by simp [rows,some_]) run

#print axioms custom_taken
#print axioms customs_read
end WasmParse
