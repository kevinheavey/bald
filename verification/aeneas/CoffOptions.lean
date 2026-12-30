import CoffReads
import PartialLoop

/-! **Bald takes the options of an object from its last `.drectve` section, as LLD does.** What the options in a text are is the subject of DirectiveReads. -/
open Aeneas Aeneas.Std Result ControlFlow bald_coff
open PartialLoop (Gives)
open LinkBytes (bytes)
open Stub (field)
open CoffNames (text)
open CoffNamed (Header)
open CoffDeclare
namespace CoffOptions
set_option linter.unusedSimpArgs false

abbrev Option_ := bald_coff_directives.Directive
abbrev Note := bald_coff_directive_sources.SourceDirective
abbrev every := bald_coff_directives.Directives.Insts.CoreIterTraitsIteratorIteratorDirective

/-- `.drectve` -/
def own : List Std.U8 := [46#u8,100#u8,114#u8,101#u8,99#u8,116#u8,118#u8,101#u8]

/-- `xs` are the options that Bald finds in a text. -/
def Items (raw : Slice Std.U8) (xs : List Option_) : Prop := ∃ d, bald_coff_directives.directives raw = ok d ∧ every.Yields d xs

theorem append_exact (raw : Slice Std.U8) (k : Std.U32) (old : alloc.vec.Vec Note) :
    Gives (bald_coff_directive_sources.append_section raw k old) fun new => ∃ xs, Items raw xs ∧ new.val.map (·.directive) = old.val.map (·.directive) ++ xs := by
  unfold bald_coff_directive_sources.append_section
  refine Gives.step fun d start => Gives.step fun m made => ?_
  have made : m = ⟨d,(raw,k)⟩ := by simpa [core.iter.traits.iterator.Iterator.map.default] using made.symm
  subst made
  refine Gives.step fun it same => ?_
  have same : it = ⟨d,(raw,k)⟩ := by simpa using same.symm
  subst same
  refine Gives.loops (fun x => x.2.f = (raw,k) ∧ ∃ xs, x.1.val.map (·.directive) = old.val.map (·.directive) ++ xs ∧ ∀ ys, every.Yields x.2.iter ys → every.Yields d (xs ++ ys)) ?_
    ⟨rfl,[],by simp,fun _ h => h⟩
  rintro ⟨v,⟨j,f⟩⟩ ⟨rfl,xs,sum,all⟩
  dsimp only at sum all ⊢
  unfold alloc.vec.Vec.extendStep
  refine Gives.step fun r next => ?_
  change core.iter.adapters.map.Map.next _ _ _ = _ at next
  unfold core.iter.adapters.map.Map.next at next
  dsimp only at next
  obtain ⟨⟨o,j'⟩,one,next⟩ := PartialLoop.bound next
  cases o with
  | none =>
    simp at next; subst next
    exact Gives.ret ⟨xs,⟨d,start,by simpa using all [] (.nil one)⟩,sum⟩
  | some x =>
    simp only [uncurry_apply_pair] at next
    obtain ⟨⟨n,f'⟩,called,next⟩ := PartialLoop.bound next
    simp at next; subst next
    have : n.directive = x ∧ f' = (raw,k) := by
      unfold bald_coff_directive_sources.append_section.closure.Insts.CoreOpsFunctionFnMutTupleDirectiveSourceDirective.call_mut at called
      simp only [uncurry_apply_pair] at called
      repeat (obtain ⟨_,_,called⟩ := PartialLoop.bound called)
      simp at called
      obtain ⟨rfl,rfl⟩ := called; exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := this
    refine Gives.step fun w push => Gives.ret ⟨rfl,xs ++ [n.directive],?_,fun ys h => ?_⟩
    · rw [PartialLoop.pushed w push,List.map_append,sum]; simp
    · simpa using all _ (.cons one h)

private theorem named (s : Slice Std.U8) {b : Bool} (h : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s
    (Array.make 8#usize [46#u8,100#u8,114#u8,101#u8,99#u8,116#u8,118#u8,101#u8]) = ok b) : b = true ↔ s.val = own := by
  have all : ∀ (xs ys : List Std.U8), xs.length = ys.length → List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        have h := ih ys (by simpa using h)
        rw [List.zip_cons_cons,List.allM_cons]
        by_cases e : x = y
        · simp [core.cmp.PartialEqU8,e,h]
        · simp [core.cmp.PartialEqU8,e]; rfl
  unfold core.array.equality.SliceArray.eq at h
  split at h
  · rename_i len
    have : decide (s.val = own) = b := by simpa using (all s.val own len).symm.trans h
    rw [← this]; simp
  · rename_i len
    have : b = false := by simpa using h.symm
    subst this
    simp only [Bool.false_eq_true,false_iff]
    exact fun e => len (by rw [e]; rfl)

/-- What one section does to the list of options and to the place where those that count begin. -/
def Adds (data : Slice Std.U8) (declared : Bool) (x : Header) (l : List Std.U8) (old new : List Option_) (start start' : Nat) : Prop :=
  if l = own ∧ declared = false then ∃ raw xs, section_bytes data x = ok raw ∧ Items raw xs ∧ new = old ++ xs ∧ start' = old.length else new = old ∧ start' = start

theorem adds_exact (n : SectionNotes) (k : Std.U32) (declared : Bool) (x : Header) (l data : Slice Std.U8) :
    Gives (SectionNotes.note n k declared x l data) fun m =>
      Adds data declared x l.val (n.directives.val.map (·.directive)) (m.directives.val.map (·.directive)) n.directive_start.val m.directive_start.val := by
  unfold SectionNotes.note
  refine Gives.step fun b eq => ?_
  have is := named l eq
  refine Gives.step fun ⟨v,start,rsc⟩ first => ?_
  have adds : Adds data declared x l.val (n.directives.val.map (·.directive)) (v.val.map (·.directive)) n.directive_start.val start.val := by
    unfold Adds
    cases b with
    | false =>
      have : v = n.directives ∧ start = n.directive_start := by simp at first; exact ⟨first.1.symm,first.2.1.symm⟩
      rw [ite_eq_right (fun h => Bool.noConfusion (is.mpr h.1))]
      exact ⟨by rw [this.1],by rw [this.2]⟩
    | true =>
      simp only [ite_true] at first
      obtain ⟨raw,read,first⟩ := PartialLoop.bound first
      obtain ⟨c,_,first⟩ := PartialLoop.bound first
      cases declared with
      | true =>
        simp at first
        rw [ite_eq_right (by simp)]
        exact ⟨by rw [first.1],by rw [first.2.1]⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false] at first
        obtain ⟨⟨w,s⟩,inner,first⟩ := PartialLoop.bound first
        obtain ⟨u,added,inner⟩ := PartialLoop.bound inner
        simp at inner first
        obtain ⟨rfl,rfl⟩ := inner
        obtain ⟨rfl,rfl,_⟩ := first
        rw [ite_eq_left ⟨is.mp rfl,rfl⟩]
        obtain ⟨xs,items,sum⟩ := append_exact raw k _ u added
        exact ⟨raw,xs,read,items,sum,by simp⟩
  -- Nothing after that touches them.
  intro m run
  simp only [uncurry_apply_pair] at run
  repeat (obtain ⟨_,_,run⟩ := PartialLoop.bound run)
  split at run <;> repeat (first | (obtain ⟨_,_,run⟩ := PartialLoop.bound run) | (simp only [Result.ok.injEq] at run; subst run; exact adds))

/-- The first `many` of the sections that have the name, given the names of all. -/
def picked (many : Nat) (l : List (Header × List Std.U8)) : List Header := ((l.take many).filter fun x => decide (x.2 = own)).map (·.1)

private theorem picked_more (many : Nat) (l : List (Header × List Std.U8)) (x : Header) (t : List Std.U8) :
    picked many (l ++ [(x,t)]) = picked many l ++ if t = own ∧ l.length < many then [x] else [] := by
  unfold picked
  by_cases lt : l.length < many
  · rw [List.take_of_length_le (by simp; omega),List.take_of_length_le (by omega),List.filter_append,List.map_append]
    by_cases e : t = own <;> simp [e,lt]
  · rw [List.take_append_of_le_length (by omega)]
    simp [lt]

/-- The options of each of these sections. -/
def Each (data : Slice Std.U8) : List Header → List (List Option_) → Prop :=
  List.Forall₂ fun x xs => ∃ raw, section_bytes data x = ok raw ∧ Items raw xs

/-- The Lean linker gives the section with the header `x` this name, if any. -/
def Spelled (data : Slice Std.U8) (h : PeLink.Header) (x : Header) (l : List Std.U8) : Prop :=
  ∀ p title, x.name.val = field data.val p 8 → PeLink.sectionName (bytes data.val) h p = .ok title → title = text l

/-- What is known after the first `i` sections. -/
structure Before (data : Slice Std.U8) (h : PeLink.Header) (s : List Header) (many i : Nat) (dirs : List Option_) (start : Nat) (names : List (List Std.U8))
    (lists : List (List Option_)) : Prop where
  count : names.length = i
  spelled : ∀ (j : Nat) (x : Header) (l : List Std.U8), s[j]? = some x → names[j]? = some l → Spelled data h x l
  each : Each data (picked many ((s.take i).zip names)) lists
  all : dirs = lists.flatten
  last : start = lists.dropLast.flatten.length

theorem notes_exact {data : Slice Std.U8} {h : PeLink.Header} {strings : StringTable} {name_ : Str} {s : Slice Header} {many : Std.Usize}
    (table : CoffSymbols.Strings data h strings) (window : CoffSymbols.Window data strings) {m : bald_coff_index.long_names.LongNames} {notes : SectionNotes}
    (run : note_sections name_ data strings s many = ok (.Ok (m,notes))) :
    ∃ names lists, Before data h s.val many.val s.val.length (notes.directives.val.map (·.directive)) notes.directive_start.val names lists := by
  suffices gives : Gives (note_sections name_ data strings s many) fun r => ∀ m notes, r = .Ok (m,notes) →
      ∃ names lists, Before data h s.val many.val s.val.length (notes.directives.val.map (·.directive)) notes.directive_start.val names lists from gives _ run m notes rfl
  unfold note_sections
  refine Gives.step fun long _ => Gives.step fun sn fresh => Gives.step fun it iter_ => Gives.step fun en enum_ => ?_
  have iter_ : it = ⟨s,0⟩ := by simpa [core.slice.Slice.iter] using iter_.symm
  subst iter_
  have enum_ : en = ⟨⟨s,0⟩,0#usize⟩ := by simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using enum_.symm
  subst enum_
  have empty : sn.directives.val = [] ∧ sn.directive_start.val = 0 := by
    unfold SectionNotes.Insts.CoreDefaultDefault.default at fresh
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok] at fresh
    repeat (obtain ⟨_,_,fresh⟩ := PartialLoop.bound fresh)
    simp at fresh; subst fresh; exact ⟨by simp,rfl⟩
  unfold note_sections_loop
  refine Gives.loops (fun x => x.1.iter.slice = s ∧ x.1.count.val = x.1.iter.i ∧ x.1.iter.i ≤ s.val.length ∧
    ∃ names lists, Before data h s.val many.val x.1.iter.i (x.2.2.2.2.2.2.2.2.2.2.2.1.val.map (·.directive)) x.2.2.2.2.2.2.2.2.2.2.2.2.1.val names lists) ?_
    ⟨rfl,rfl,Nat.zero_le _,[],[],rfl,fun _ _ _ _ h => by simp at h,by simp [picked,Each],by simp [empty.1],by simp [empty.2]⟩
  rintro ⟨⟨⟨s',at_⟩,i⟩,long,v,b,v1,v2,v3,v4,v5,sf,i1,dirs,start,rsc⟩ ⟨slice,count,le,names,lists,known⟩
  dsimp only at slice count le known ⊢
  subst slice; subst count
  unfold note_sections_loop.body
  cases left : s'.val.drop i.val with
  | nil =>
    have stop : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Header) ⟨⟨s',i.val⟩,i⟩ = ok (none,⟨⟨s',i.val⟩,i⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass (LoopRounds.noItem s' i.val left) _).trans ?_
      rfl
    have all : i.val = s'.val.length := by
      by_contra no
      rw [List.drop_eq_getElem_cons (by omega)] at left; cases left
    simp only [stop,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.ret fun m notes is => ?_
    simp only [core.result.Result.Ok.injEq,Prod.mk.injEq] at is
    obtain ⟨_,rfl⟩ := is
    exact ⟨names,lists,all ▸ known⟩
  | cons x xs =>
    obtain ⟨n,nv,next⟩ := CoffNamed.next_item s' i x xs left
    have here : s'.val[i.val]? = some x := by
      have := congrArg (·[0]?) left
      simpa using this
    have lt : i.val < s'.val.length := (List.getElem?_eq_some_iff.mp here).1
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun ⟨r,long1⟩ read => ?_
    simp only [uncurry_apply_pair]
    refine Gives.step fun c branch => ?_
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_ok,bind_tc_ok]
      intro r run
      simp at run; subst run
      intro m notes is; cases is
    | Ok title =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp only [lift,bind_ok,bind_tc_ok]
      refine Gives.step fun new noted => Gives.ret ⟨rfl,rfl,?_,names ++ [title.val],?_⟩
      · show n.val ≤ _; omega
      have adds := adds_exact _ _ _ _ _ _ new noted
      dsimp only at adds ⊢
      rw [nv]
      have taken : (s'.val.take (i.val+1)).zip (names ++ [title.val]) = (s'.val.take i.val).zip names ++ [(x,title.val)] := by
        rw [List.take_add_one,here]
        exact List.zip_append (by rw [known.count,List.length_take]; omega)
      have long : ((s'.val.take i.val).zip names).length = i.val := by rw [List.length_zip,known.count,List.length_take]; omega
      have count : (names ++ [title.val]).length = i.val+1 := by rw [List.length_append,known.count]; rfl
      have spelled : ∀ (j : Nat) (y : Header) (l : List Std.U8), s'.val[j]? = some y → (names ++ [title.val])[j]? = some l → Spelled data h y l := by
        intro j y l hy hl
        rcases Nat.lt_trichotomy j i.val with lt | rfl | gt
        · exact known.spelled j y l hy (by rwa [List.getElem?_append_left (by rw [known.count]; exact lt)] at hl)
        · rw [here] at hy; cases hy
          rw [List.getElem?_append_right (by rw [known.count]),known.count,Nat.sub_self] at hl
          cases hl
          exact fun p t same lean => CoffTitles.spelled_exact table window same read lean
        · rw [List.getElem?_eq_none (by rw [count]; omega)] at hl; cases hl
      unfold Adds at adds
      by_cases yes : title.val = own ∧ i.val < many.val
      · rw [ite_eq_left ⟨yes.1,by simpa using yes.2⟩] at adds
        obtain ⟨raw,xs,found,items,sum,from_⟩ := adds
        refine ⟨lists ++ [xs],count,spelled,?_,?_,?_⟩
        · rw [taken,picked_more,ite_eq_left ⟨yes.1,by rw [long]; exact yes.2⟩]
          exact List.rel_append known.each (.cons ⟨raw,found,items⟩ .nil)
        · rw [sum,known.all]; simp
        · rw [from_,known.all]; simp
      · rw [ite_eq_right (fun h => yes ⟨h.1,by simpa using h.2⟩)] at adds
        refine ⟨lists,count,spelled,?_,by rw [adds.1]; exact known.all,by rw [adds.2]; exact known.last⟩
        rw [taken,picked_more,ite_eq_right (by rw [long]; exact yes),List.append_nil]
        exact known.each

theorem text_inj {a b : List Std.U8} (h : text a = text b) : a = b := by
  have one := CoffTitles.same_text a
  rw [h] at one
  exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) (one.trans (CoffTitles.same_text b).symm)

private theorem own_text (l : List Std.U8) : ".drectve" = text l ↔ l = own := by
  rw [show ".drectve" = text own by decide +kernel]
  exact ⟨fun h => (text_inj h).symm,fun h => by rw [h]⟩

private theorem at_place {α : Type} {l : List α} {i : Nat} {lt : i < l.length} {x : α} (h : l[i]? = some x) : l.get ⟨i,lt⟩ = x := by
  rw [List.getElem?_eq_getElem lt] at h; exact Option.some.inj h

/-- What two lists keep that agree in what they leave out. -/
private theorem kept_both {α β γ δ : Type} {Q : α → β → Prop} {R : γ → δ → Prop} {p : α → Bool} {q : β → Bool} {f : α → γ} {g : β → δ}
    (same : ∀ a b, Q a b → p a = q b) (keep : ∀ a b, Q a b → p a = true → R (f a) (g b)) : ∀ {l : List α} {m : List β}, List.Forall₂ Q l m →
      List.Forall₂ R ((l.filter p).map f) ((m.filter q).map g) := by
  intro _ _ all
  induction all with
  | nil => exact .nil
  | @cons a b _ _ one _ ih =>
    have e := same a b one
    cases h : p a with
    | false => rw [List.filter_cons_of_neg (by simp [h]),List.filter_cons_of_neg (by simp [← e,h])]; exact ih
    | true => rw [List.filter_cons_of_pos h,List.filter_cons_of_pos (e ▸ h)]; exact .cons (keep a b one h) ih

/-- **The options of an object.** `directives` of the Lean linker has the text of each `.drectve` section, and `lists` what Bald finds in each. Bald's list has them all
in order, and those of the last section are the ones that count (`CoffObject::directives`), as for LLD. A section that only a symbol declares has none. -/
theorem options_exact {name_ path : String} {data : Slice Std.U8} {p q : ParsedHeaders} {syms} {obj : CoffObject} {o : PeLink.ObjectFile}
    (small : data.val.length < 2^32) (headers : ParsedHeaders.read name_ data = ok (.Ok p)) (symbols : ParsedHeaders.decode_symbols p = ok (.Ok syms,q))
    (finish_ : ParsedHeaders.finish q syms = ok (.Ok obj)) (lean : PeLink.readObject path (bytes data.val) = .ok o) :
    ∃ lists : List (List Option_), List.Forall₂ (fun t xs => ∃ raw, t = text raw.val ∧ Items raw xs) o.directives lists ∧
      obj.notes.directives.val.map (·.directive) = lists.flatten ∧ obj.notes.directive_start.val = lists.dropLast.flatten.length := by
  obtain ⟨h,rows,first,f,reads,_,same,g,each,ss,n,q',new,⟨rfl,rfl⟩,cl,_⟩ := CoffReads.decoded small headers symbols lean
  have contents : ∀ (x : Header) (p : Nat) (d : ByteArray), CoffSections.At data p x → (if PeLink.hasFlag (Relr.Elf.number (bytes data.val) (p+36) 4) 0x80 ||
      Relr.Elf.number (bytes data.val) (p+20) 4 == 0 then pure .empty else CoreLink.slice (bytes data.val) (Relr.Elf.number (bytes data.val) (p+20) 4)
        (Relr.Elf.number (bytes data.val) (p+16) 4)) = Except.ok d → ∃ s, section_bytes data x = ok s ∧ bytes s.val = d := by
    intro x p d at_ lean'
    obtain ⟨_,_,_,_,all⟩ := CoffReads.object_exact small headers symbols finish_ lean
    have := CoffSections.data_exact all.data_ at_ lean'
    unfold CoffObject.section_data at this
    rwa [all.data_] at this
  -- `finish` keeps what it notes of the sections.
  unfold ParsedHeaders.finish at finish_
  simp only [uncurry_apply_pair] at finish_
  obtain ⟨many,mv,finish_⟩ := PartialLoop.bound finish_
  obtain ⟨title,_,finish_⟩ := PartialLoop.bound finish_
  obtain ⟨l,view,finish_⟩ := PartialLoop.bound finish_
  obtain ⟨r,noted,finish_⟩ := PartialLoop.bound finish_
  obtain ⟨cf,branch,finish_⟩ := PartialLoop.bound finish_
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finish_
  | Ok r =>
  obtain ⟨long,notes⟩ := r
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  simp only [uncurry_apply_pair] at finish_
  repeat (obtain ⟨_,_,finish_⟩ := PartialLoop.bound finish_)
  simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at finish_
  subst finish_
  dsimp only at view noted mv ⊢
  have mv : many.val = h.sections := by
    have : many = UScalar.cast .Usize p.header.number_of_sections := by simpa [lift] using mv.symm
    rw [this,UScalar.cast_val_eq,← same.sections]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.header.number_of_sections.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have lv : l.val = Sections.list p.sections ++ new := by
    obtain ⟨l',view',lv⟩ := CoffDeclare.deref_ok q'
    have : l = l' := by have := view.symm.trans view'; simpa using this
    rw [this,lv]; exact cl
  rw [g.data_] at noted
  obtain ⟨names,lists,known⟩ := notes_exact g.strings g.window noted
  refine ⟨lists,?_,known.all,known.last⟩
  have old := g.sections
  have both := kept_both (Q := fun (t : PeLink.Section) (x : Header × List Std.U8) => t.name = text x.2 ∧ ∃ raw, section_bytes data x.1 = ok raw ∧ CoreLink.spell t.data = text raw.val)
    (R := fun (t : String) (x : Header) => ∃ raw, section_bytes data x = ok raw ∧ t = text raw.val) (p := (·.name == ".drectve")) (q := fun x => decide (x.2 = own))
    (f := (CoreLink.spell ·.data)) (g := (·.1)) (fun a b one => by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff,one.1,eq_comm]; exact own_text _) (fun _ _ one _ => one.2)
    (l := o.sections.toList.take h.sections) (m := (l.val.zip names).take many.val) ?_
  · have texts := known.each
    rw [List.take_length] at texts
    rw [PeLink.readObject_directives lean reads]
    unfold Each picked at texts
    revert both texts
    generalize ((l.val.zip names).take many.val |>.filter _).map _ = hs
    generalize ((o.sections.toList.take h.sections).filter _).map _ = ts
    intro both texts
    clear * - both texts
    induction both generalizing lists with
    | nil => cases texts; exact .nil
    | cons one _ ih =>
      cases texts with
      | cons two texts =>
        obtain ⟨raw,read,is⟩ := one
        obtain ⟨raw',read',items⟩ := two
        have : raw = raw' := by simpa using read.symm.trans read'
        subst this
        exact .cons ⟨raw,is,items⟩ (ih _ texts)
  · have most : h.sections ≤ o.sections.toList.length := by
      by_contra no
      obtain ⟨_,_,_,ht,_⟩ := reads.sections o.sections.size (by simpa using Nat.not_le.mp no)
      simp at ht
    refine List.forall₂_iff_get.mpr ⟨by simp only [List.length_take,List.length_zip,known.count,mv,lv,List.length_append,old]; omega,fun i a b => ?_⟩
    have lt : i < h.sections := by rw [List.length_take] at a; omega
    have here : (Sections.list p.sections)[i]? = some ((Sections.list p.sections)[i]'(by omega)) := List.getElem?_eq_getElem _
    generalize (Sections.list p.sections)[i]'(by omega) = x at here
    have inside : l.val[i]? = some x := by rw [lv,List.getElem?_append_left (by omega)]; exact here
    have named_ : names[i]? = some (names[i]'(by rw [known.count,lv,List.length_append]; omega)) := List.getElem?_eq_getElem _
    generalize names[i]'(by rw [known.count,lv,List.length_append]; omega) = t at named_
    have right : ((l.val.zip names).take many.val).get ⟨i,b⟩ = (x,t) := by
      refine at_place ?_
      rw [List.getElem?_take_of_lt (by omega)]
      exact List.getElem?_zip_eq_some.mpr ⟨inside,named_⟩
    obtain ⟨u,t',hu,ht,ren⟩ := reads.sections i lt
    have left : (o.sections.toList.take h.sections).get ⟨i,a⟩ = t' := at_place (by
      rw [List.getElem?_take_of_lt lt,Array.getElem?_toList]; exact ht)
    have at_ := each i x here
    obtain ⟨raw,run,is⟩ := contents x _ _ at_ (PeLink.sectionAt_bytes hu)
    have title := known.spelled i x t inside named_ _ _ at_.title (PeLink.sectionAt_name hu)
    rw [left,right,ren.same]
    exact ⟨title,raw,run,by rw [← is]; rfl⟩

#print axioms adds_exact
#print axioms options_exact
end CoffOptions
