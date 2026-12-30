import ParPicks
import MachoOfferSymbol
import MachoOfferName

/-! All that Bald collects for the export table, in the words of `MachoLinkExported`. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open MachoLink.Bald (Offering Selected)
open MachoOfferSymbol
open PartialLoop ParFold
namespace MachoOfferList
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

private def key (s : Slice Std.U8) : String := nameOf s

/-- What the tables say of the whole link. -/
structure Tabled (input : ExportInputs) (t : Offering) (x : Selected) : Prop where
  known : ∀ (o k : Std.Usize) obj y, input.objects.val[o.val]? = some obj → obj.symbols.val[k.val]? = some y →
    ∃ s, Known input t x o k obj y s ∧ t.rows o.val k.val = some (rowOf s y)
  /-- Tentative storage comes after the header. -/
  after : ∀ c ∈ input.common_symbols.val, c.private = false → input.base.val ≤ c.address.val
  rows : ∀ o k r, t.rows o k = some r → ∃ obj y, input.objects.val[o]? = some obj ∧ obj.symbols.val[k]? = some y
  /-- Tentative storage that others may see. -/
  common : ∀ c ∈ input.common_symbols.val, c.private = false → ∃ s, bald_macho_names.NameTable.get input.names c.name = ok s ∧
    t.common (nameOf s) = some c.address.val
  commons : ∀ n a, t.common n = some a → ∃ c ∈ input.common_symbols.val, c.private = false ∧ c.address.val = a ∧
    ∃ s, bald_macho_names.NameTable.get input.names c.name = ok s ∧ nameOf s = n
  /-- Whether this image defines a name that a library has as a weak definition. -/
  offered : ∀ s ∈ input.dylib_weak_exports.keys, ∃ n, bald_macho_names.NameTable.find input.names s = ok n ∧
    match n with
    | none => (x.names (nameOf s)).isSome = false
    | some n => bald_macho_name_map.NameMap.contains_key input.globals n = ok (x.names (nameOf s)).isSome

/-- An export of a definition in this image, which others may see, or of an alias that they may not: the lists of names drop that one. -/
def Right (t : Offering) (x : Selected) (base : Nat) (e : bald_macho_dyld.Export) : Prop :=
  e.reexport = none ∧ (t.Lists x (seen base e) ∨ t.concealed (nameOf e.name) = true)

variable {input : ExportInputs} {t : Offering} {x : Selected}

/-- Whether an export stays, before the lists of names. -/
def Stays (kept : Kept) (e : bald_macho_dyld.Export) : Prop := kept.keeps e = ok true

/-- Those that don't stay are strong names that Rust has made up, of a program. -/
theorem gone {kept : Kept} {e : bald_macho_dyld.Export} (h : kept.keeps e = ok false) : kept.every_name = false ∧ e.weak = false ∧
    MachoLink.View.mangled (nameOf e.name) = true := by
  unfold Kept.keeps at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i every weak
  obtain ⟨b,run,h⟩ := bound h
  cases b with
  | false => simp at h
  | true => exact ⟨by simpa using every,by simpa using weak,MachoOfferName.rust_mangled run⟩

/-- An export of tentative storage. -/
def Shared (input : ExportInputs) (c : bald_macho_link_synthetics.common.Symbol) (e : bald_macho_dyld.Export) : Prop :=
  c.private = false ∧ bald_macho_names.NameTable.get input.names c.name = ok e.name ∧ e.weak = false ∧ e.kind = .Regular ∧ e.reexport = none ∧
    input.base.val+e.addr.val = c.address.val

theorem stored (after : ∀ c ∈ input.common_symbols.val, c.private = false → input.base.val ≤ c.address.val)
    {v w : alloc.vec.Vec bald_macho_dyld.Export} (run : collect_exports_loop input ⟨input.common_symbols,0⟩ input.base v = ok w) :
    (∀ e ∈ v.val, e ∈ w.val) ∧ (∀ e ∈ w.val, e ∈ v.val ∨ ∃ c ∈ input.common_symbols.val, Shared input c e) ∧
      ∀ c ∈ input.common_symbols.val, c.private = false → ∃ e ∈ w.val, Shared input c e := by
  refine PartialPicks.over (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := input.common_symbols.val)
    (fun rest (u : alloc.vec.Vec bald_macho_dyld.Export) => (∀ e ∈ v.val, e ∈ u.val) ∧ (∀ e ∈ u.val, e ∈ v.val ∨ ∃ c ∈ input.common_symbols.val, Shared input c e) ∧
      (∀ c ∈ rest, c ∈ input.common_symbols.val) ∧
      ∀ c ∈ input.common_symbols.val, c.private = false → c ∈ rest ∨ ∃ e ∈ u.val, Shared input c e)
    (fun (w : alloc.vec.Vec bald_macho_dyld.Export) => (∀ e ∈ v.val, e ∈ w.val) ∧ (∀ e ∈ w.val, e ∈ v.val ∨ ∃ c ∈ input.common_symbols.val, Shared input c e) ∧
      ∀ c ∈ input.common_symbols.val, c.private = false → ∃ e ∈ w.val, Shared input c e) ?_ ?_
    (core.iter.traits.iterator.Iterator.Yields.ofSlice input.common_symbols 0) ⟨fun _ h => h,fun _ h => .inl h,fun _ h => h,fun _ h _ => .inl h⟩ run
  · rintro i j c rest u r next ⟨old,were,from_,all⟩ h
    have h : collect_exports_loop.body input input.base i u = ok r := h
    unfold collect_exports_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    split at h
    · rename_i hides
      refine ⟨u,(same h).symm,old,were,fun d m => from_ d (List.mem_cons_of_mem _ m),fun d mem shown => ?_⟩
      rcases all d mem shown with m | there
      · rcases List.mem_cons.mp m with rfl | m
        · simp [shown] at hides
        · exact .inl m
      · exact .inr there
    · rename_i shown
      obtain ⟨s,called,h⟩ := bound h
      obtain ⟨a,sub,h⟩ := bound h
      obtain ⟨u',push,h⟩ := bound h
      have is := pushed _ push
      have added : Shared input c ⟨s,a,false,.Regular,none⟩ := by
        refine ⟨by simpa using shown,called,rfl,rfl,rfl,?_⟩
        have before := after c (from_ c (by simp)) (by simpa using shown)
        -- A build that doesn't check differences has the same one.
        obtain ⟨z,checked,wraps,is⟩ := Straight.minus64 c.address input.base before
        obtain rfl : a = z := by first
          | exact same (sub.symm.trans checked)
          | exact (same sub).symm.trans wraps
        change input.base.val+a.val = _
        omega
      refine ⟨u',(same h).symm,fun e m => by rw [is]; simp [old e m],fun e m => ?_,fun d m => from_ d (List.mem_cons_of_mem _ m),fun d mem shown => ?_⟩
      · rw [is,List.mem_append,List.mem_singleton] at m
        rcases m with m | rfl
        · exact were e m
        · exact .inr ⟨c,from_ c (by simp),added⟩
      · rcases all d mem shown with m | ⟨e,there,right⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact .inr ⟨_,by rw [is]; simp,added⟩
          · exact .inl m
        · exact .inr ⟨e,by rw [is]; simp [there],right⟩
  · rintro i j u r next ⟨old,were,_,all⟩ h
    have h : collect_exports_loop.body input input.base i u = ok r := h
    unfold collect_exports_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    exact ⟨u,(same h).symm,old,were,fun c m shown => (all c m shown).resolve_left (by simp)⟩
#print axioms stored

/-- An export of a symbol, or of tentative storage. Aliases come later. -/
def Own (t : Offering) (x : Selected) (e : MachoLink.Export) : Prop :=
  (∃ o k r y, t.rows o k = some r ∧ t.shows x o r = true ∧ t.meant o k r = some y ∧ e = ⟨r.name,y.1,y.2⟩) ∨
    ∃ n a, t.common n = some a ∧ e = ⟨n,.regular a,false⟩

theorem Own.lists {e : MachoLink.Export} (h : Own t x e) : t.Lists x e := by
  rcases h with ⟨o,k,r,y,row,shows,meant,rfl⟩ | ⟨n,a,common,rfl⟩
  · exact .symbol row shows meant
  · exact .common common

/-- What the aliases of the command and of the objects add. -/
structure Added (input : ExportInputs) (t : Offering) (x : Selected) : Prop where
  none_ : input.aliases.val = [] → ∀ e, t.Lists x e → Own t x e
  some_ : input.aliases.val ≠ [] → ∀ v w, (∀ e ∈ v.val, e.reexport = none ∧ Own t x (seen input.base.val e)) →
    (∀ e, Own t x e → ∃ f ∈ v.val, seen input.base.val f = e) → add_aliases input v = ok w →
      (∀ e ∈ w.val, Right t x input.base.val e) ∧ ∀ e, t.Lists x e → ∃ f ∈ w.val, nameOf f.name = e.name ∧ f.weak = e.weak

private theorem whole {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

private theorem size {n : Nat} {α : Type} {l : List α} (h : n < l.length) (small : l.length ≤ Std.Usize.max) : ∃ i : Std.Usize, i.val = n :=
  ⟨Usize.ofNatCore n (by scalar_tac),rfl⟩

/-- **The list before names are selected.** -/
theorem gathered {par : bald_par.Par} {kept : Kept} {v : alloc.vec.Vec bald_macho_dyld.Export} (h : Tabled input t x) (added : Added input t x)
    (run : collect_exports par input kept = ok v) : (∀ e ∈ v.val, Right t x input.base.val e) ∧
      ∀ e, t.Lists x e → (∃ f ∈ v.val, nameOf f.name = e.name ∧ f.weak = e.weak) ∨
        kept.every_name = false ∧ e.weak = false ∧ MachoLink.View.mangled e.name = true := by
  unfold collect_exports at run
  obtain ⟨b,empty,run⟩ := bound run
  obtain ⟨every,first,run⟩ := bound run
  -- With aliases every name stays at first.
  have every_ : every = (!b || kept.every_name) := by
    cases b <;> exact (same (show _ = ok every from first)).symm
  subst every_
  obtain ⟨i,h1,run⟩ := bound run
  cases same h1
  obtain ⟨e,h2,run⟩ := bound run
  cases same h2
  obtain ⟨f,h3,run⟩ := bound run
  cases same h3
  obtain ⟨v0,h4,run⟩ := bound run
  obtain ⟨it,h5,run⟩ := bound run
  cases same h5
  obtain ⟨v1,h6,run⟩ := bound run
  have sweep := ParPicks.picks_all (fun obj => alloc.vec.Vec.deref obj.symbols) (fun o obj => (obj,input,o,{ kept with every_name := !b || kept.every_name }))
    (by
      intro o obj s h
      obtain ⟨_,e,h⟩ := bound h
      cases same e
      obtain ⟨_,e,h⟩ := bound h
      cases same e
      exact (same h).symm)
    (by
      intro o obj p r h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      rw [← same h]) h4
  obtain ⟨old,were,all⟩ := stored h.after h6
  have own (e) (mem : e ∈ v1.val) : e.reexport = none ∧ Own t x (seen input.base.val e) := by
    rcases were e mem with mem | ⟨c,there,priv,called,weak,kind,plain,at_⟩
    · obtain ⟨o,obj,k,y,object,symbol,run⟩ := sweep.1 e mem
      rw [whole] at symbol
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨q,shown,run⟩ := bound run
      obtain rfl : q = some e := congrArg Prod.fst (same run)
      obtain ⟨s,known,row⟩ := h.known o k obj _ object symbol
      obtain ⟨whole,plain,is,leaves⟩ := symbol_shown known shown
      obtain rfl := leaves.1 e rfl
      refine ⟨plain e rfl,.inl ?_⟩
      split at is
      · rename_i shows
        obtain ⟨m,meant,is⟩ := Option.map_eq_some_iff.mp is.symm
        exact ⟨_,_,_,m,row,shows,meant,is.symm⟩
      · simp at is
    · obtain ⟨s,called',common⟩ := h.common c there priv
      rw [called] at called'
      cases same called'
      exact ⟨plain,.inr ⟨_,_,common,by simp [seen,weak,kind,at_]⟩⟩
  have found (e) (o : Own t x e) : (∃ f ∈ v1.val, seen input.base.val f = e) ∨
      b = true ∧ kept.every_name = false ∧ e.weak = false ∧ MachoLink.View.mangled e.name = true := by
    rcases o with ⟨o,k,r,y,row,shows,meant,rfl⟩ | ⟨n,a,common,rfl⟩
    · obtain ⟨obj,sym,object,symbol⟩ := h.rows _ _ _ row
      obtain ⟨lo,_⟩ := List.getElem?_eq_some_iff.mp object
      obtain ⟨lk,_⟩ := List.getElem?_eq_some_iff.mp symbol
      obtain ⟨o,rfl⟩ := size lo input.objects.property
      obtain ⟨k,rfl⟩ := size lk obj.symbols.property
      obtain ⟨s,known,row'⟩ := h.known o k obj _ object symbol
      obtain rfl := Option.some.inj (row'.symm.trans row)
      obtain ⟨r,call,has⟩ := sweep.2 o obj k _ object (by rw [whole]; exact symbol)
      obtain ⟨_,_,call⟩ := bound call
      obtain ⟨_,_,call⟩ := bound call
      obtain ⟨q,shown,call⟩ := bound call
      obtain rfl : q = r := congrArg Prod.fst (same call)
      obtain ⟨all_,_,is,leaves⟩ := symbol_shown known shown
      rw [ite_eq_left shows,meant] at is
      obtain ⟨e,rfl,one⟩ := Option.map_eq_some_iff.mp (show all_.map _ = some _ from is)
      rcases leaves.2 e rfl with is | drop
      · exact .inl ⟨e,old e (has e is),one⟩
      · obtain ⟨names,weak,mangled⟩ := gone drop
        simp only [Bool.or_eq_false_iff,Bool.not_eq_false'] at names
        refine .inr ⟨names.1,names.2,?_,?_⟩
        · exact (congrArg MachoLink.Export.weak one).symm.trans weak
        · have : nameOf e.name = nameOf s := congrArg MachoLink.Export.name one
          show MachoLink.View.mangled (nameOf s) = true
          rw [← this]; exact mangled
    · obtain ⟨c,there,priv,rfl,s,called,rfl⟩ := h.commons _ _ common
      obtain ⟨e,mem,_,called',weak,kind,_,at_⟩ := all c there priv
      rw [called] at called'
      cases same called'
      exact .inl ⟨e,mem,by simp [seen,weak,kind,at_]⟩
  have empty_ : b = true ↔ input.aliases.val = [] := by
    rw [← same (show _ = _ from empty)]
    simp
  have weaker {e f : bald_macho_dyld.Export} {k : MachoLink.Export} (is : seen input.base.val f = k) : nameOf f.name = k.name ∧ f.weak = k.weak := by
    rw [← is]; exact ⟨rfl,rfl⟩
  cases b with
  | true =>
    cases same run
    refine ⟨fun e mem => ⟨(own e mem).1,.inl (own e mem).2.lists⟩,fun e lists => ?_⟩
    rcases found e (added.none_ (empty_.mp rfl) e lists) with ⟨f,mem,is⟩ | ⟨_,rest⟩
    · exact .inl ⟨f,mem,by rw [← is]; exact ⟨rfl,rfl⟩⟩
    · exact .inr rest
  | false =>
    obtain ⟨v2,more,run⟩ := bound (show (do let e ← add_aliases input v1; alloc.vec.Vec.retain _ e kept) = ok v from run)
    have some_ : input.aliases.val ≠ [] := fun e => by simpa using empty_.mpr e
    obtain ⟨right,every⟩ := added.some_ some_ v1 v2 own (fun e o => (found e o).resolve_right (by simp)) more
    obtain ⟨p,call,is⟩ := PartialPicks.retained (by
      intro e r h
      obtain ⟨_,_,h⟩ := bound (show (do let b ← kept.keeps e; ok (b,kept)) = ok r from h)
      rw [← same h]) run
    rw [is]
    refine ⟨fun e mem => right e (List.mem_filter.mp mem).1,fun e lists => ?_⟩
    obtain ⟨f,mem,called,weak⟩ := every e lists
    cases keep : p f with
    | true => exact .inl ⟨f,List.mem_filter.mpr ⟨mem,keep⟩,called,weak⟩
    | false =>
      have := call f mem
      obtain ⟨_,test,this⟩ := bound (show (do let b ← kept.keeps f; ok (b,kept)) = ok (p f,kept) from this)
      obtain rfl := congrArg Prod.fst (same this)
      rw [keep] at test
      rw [← called,← weak]
      exact .inr (gone test)
#print axioms gathered

/-- What the two lists of names say. The command turns away a link that has both. -/
structure Chooses (input : ExportInputs) (yes no : String → Bool) : Prop where
  every : input.exported = none → ∀ n, yes n = true
  exported : ∀ ps p s b, input.exported = some ps → bald_symbol_pattern.bytes.PatternSet.new ps = ok p →
    bald_symbol_pattern.bytes.PatternSet.matches p s = ok b → b = yes (nameOf s)
  neither : input.unexported = none → ∀ n, no n = false
  unexported : ∀ ps p s b, input.unexported = some ps → bald_symbol_pattern.bytes.PatternSet.new ps = ok p →
    bald_symbol_pattern.bytes.PatternSet.matches p s = ok b → b = no (nameOf s)

theorem chosen {yes no : String → Bool} (h : Chooses input yes no) {v w : alloc.vec.Vec bald_macho_dyld.Export}
    (run : filter_exports v input.exported input.unexported = ok w) : ∀ e, e ∈ w.val ↔ e ∈ v.val ∧ yes (nameOf e.name) = true ∧ no (nameOf e.name) = false := by
  unfold filter_exports at run
  obtain ⟨u,one,two⟩ := bound run
  have first : ∀ e, e ∈ u.val ↔ e ∈ v.val ∧ yes (nameOf e.name) = true := by
    split at one
    · rename_i none_
      cases same one
      simp [h.every none_]
    · rename_i ps some_
      obtain ⟨p,new,one⟩ := bound one
      obtain ⟨keep,call,is⟩ := PartialPicks.retained (by
        intro e r h
        obtain ⟨_,_,h⟩ := bound (show (do let b ← bald_symbol_pattern.bytes.PatternSet.matches p e.name; ok (b,p)) = ok r from h)
        rw [← same h]) one
      intro e
      rw [is,List.mem_filter]
      refine and_congr_right fun mem => ?_
      obtain ⟨b,test,this⟩ := bound (show (do let b ← bald_symbol_pattern.bytes.PatternSet.matches p e.name; ok (b,p)) = ok (keep e,p) from call e mem)
      have k : b = keep e := congrArg Prod.fst (same this)
      rw [← k,h.exported _ _ _ _ some_ new test]
  intro e
  rw [← and_assoc,← first e]
  split at two
  · rename_i none_
    cases same two
    simp [h.neither none_]
  · rename_i ps some_
    obtain ⟨p,new,two⟩ := bound two
    obtain ⟨keep,call,is⟩ := PartialPicks.retained (by
      intro e r h
      obtain ⟨_,_,h⟩ := bound (show (do let b ← bald_symbol_pattern.bytes.PatternSet.matches p e.name; ok (decide (¬ b = true),p)) = ok r from h)
      rw [← same h]) two
    rw [is,List.mem_filter]
    refine and_congr_right fun mem => ?_
    obtain ⟨b,test,this⟩ := bound (show (do let b ← bald_symbol_pattern.bytes.PatternSet.matches p e.name; ok (decide (¬ b = true),p)) = ok (keep e,p) from call e mem)
    have k : decide (¬ b = true) = keep e := congrArg Prod.fst (same this)
    rw [← k,h.unexported _ _ _ _ some_ new test]
    simp
#print axioms chosen

private theorem compares (a b : Slice Std.U8) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = ok (decide (a = b)) := by
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = _
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff,Slice.eq_iff]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

private theorem holds (s : std.collections.hash.set.HashSet (Slice Std.U8)) (n : Slice Std.U8) :
    std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n =
      ok (decide (n ∈ s.keys)) := by
  simpa using std.collections.hash.set.HashSet.contains.spec (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n id
    (fun _ _ => rfl) (fun x => compares x n)

private theorem listed_ (xs : List (Slice Std.U8)) :
    (std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK (Slice Std.U8)).Yields xs xs := by
  induction xs with
  | nil => exact .nil rfl
  | cons x xs ih => exact .cons rfl ih

/-- The names of a set that pass a test. -/
theorem replacing {F : Type} {fn : core.ops.function.FnMut F (Slice Std.U8) Bool} {f : F} {all o : std.collections.hash.set.HashSet (Slice Std.U8)}
    (key : Slice Std.U8 → Bool) (tests : ∀ s ∈ all.keys, fn.call_mut f s = ok (key s,f)) (run :
    core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorFilter
      (core.iter.traits.iterator.IteratorCopied (std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK
        (Slice Std.U8)) (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))) fn)
      (std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator
        (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash
        U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault) ⟨⟨all.keys⟩,f⟩ = ok o) : ∀ s, s ∈ o.keys ↔ s ∈ all.keys ∧ key s = true := by
  have yields := ((listed_ all.keys).copied (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))).filter fn f key tests
  obtain ⟨i,h1,run⟩ := bound run
  cases same h1
  refine PartialPicks.over (fun rest (a : std.collections.hash.set.HashSet (Slice Std.U8)) => ∀ s, s ∈ a.keys ∨ s ∈ rest ↔
      s ∈ all.keys ∧ key s = true)
    (fun (a : std.collections.hash.set.HashSet (Slice Std.U8)) => ∀ s, s ∈ a.keys ↔ s ∈ all.keys ∧ key s = true)
    ?_ ?_ yields (s := ⟨[]⟩) (by simp) run
  · intro i j n rest a r next here run
    obtain ⟨p,one,run⟩ := bound run
    obtain rfl := same (one.symm.trans next)
    simp only [uncurry_apply_pair] at run
    obtain ⟨p,one,run⟩ := bound run
    obtain rfl := same (one.symm.trans (std.collections.hash.set.HashSet.insert.spec _ a n fun y => compares y n))
    refine ⟨_,(same run).symm,fun s => ?_⟩
    rw [← here s]
    split
    · constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl (by assumption)
          · exact .inr h
    · simp only [List.mem_cons]; tauto
  · intro i j a r next here run
    obtain ⟨p,one,run⟩ := bound run
    obtain rfl := same (one.symm.trans next)
    exact ⟨a,(same run).symm,by simpa using here⟩
#print axioms replacing

/-- The header of a program, which every program exports. -/
def header : Slice Std.U8 := Array.to_slice (Array.make 19#usize [95#u8,95#u8,109#u8,104#u8,95#u8,101#u8,120#u8,101#u8,
  99#u8,117#u8,116#u8,101#u8,95#u8,104#u8,101#u8,97#u8,100#u8,101#u8,114#u8])

theorem header_is : nameOf header = MachoLink.Meaning.Link.headerName := by decide

def dylib : bald_macho_core.OutputMode → Bool
  | .Dylib | .Bundle => true
  | _ => false

/-- **All exports of an image**, and the strong ones that replace a weak definition of a library. -/
structure Collected (input : ExportInputs) (t : Offering) (x : Selected) (yes no : String → Bool) (out : Exports) : Prop where
  own : ∀ e ∈ out.exports.val, e.reexport = none ∧ yes (nameOf e.name) = true ∧ no (nameOf e.name) = false ∧
    (t.Lists x (seen input.base.val e) ∨ dylib input.mode = false ∧ seen input.base.val e = ⟨MachoLink.Meaning.Link.headerName,.regular input.base.val,false⟩)
  all : ∀ e, t.Lists x e → yes e.name = true → no e.name = false → (∃ f ∈ out.exports.val, nameOf f.name = e.name) ∨
    dylib input.mode = false ∧ e.weak = false ∧ MachoLink.View.mangled e.name = true
  replaces : ∀ e ∈ out.exports.val, e.weak = false → e.name ∈ input.dylib_weak_exports.keys → (x.names (nameOf e.name)).isSome = true →
    e.name ∈ out.strong_overrides.val
  honest : ∀ s ∈ out.strong_overrides.val, ∃ e ∈ out.exports.val, e.name = s ∧ e.weak = false ∧ s ∈ input.dylib_weak_exports.keys
  weak : out.weak_exports = out.exports.val.any (·.weak)

theorem collected {par : bald_par.Par} {yes no : String → Bool} {out : Exports} (h : Tabled input t x) (added : Added input t x)
    (chooses : Chooses input yes no) (hides : ∀ n, t.concealed n = true → no n = true) (dyld : input.mode ≠ .StaticExecutable) (run : collect par input = ok out) : Collected input t x yes no out := by
  unfold collect at run
  obtain ⟨b,has,run⟩ := bound run
  obtain rfl : b = true := by
    unfold bald_macho_core.OutputMode.has_dyld at has
    split at has <;> simp_all
  rw [ite_eq_left rfl] at run
  obtain ⟨i,h1,run⟩ := bound run
  cases same h1
  obtain ⟨c,h2,run⟩ := bound run
  cases same h2
  obtain ⟨f,h3,run⟩ := bound run
  cases same h3
  obtain ⟨ov,h4,run⟩ := bound run
  have names := replacing (key := fun s => (x.names (nameOf s)).isSome) (run := h4)
  replace names := names (by
    intro s mem
    obtain ⟨n,find,is⟩ := h.offered s mem
    refine (Straight.pass find _).trans ?_
    cases n with
    | none => exact (Straight.pass (x := false) rfl _).trans (by rw [is])
    | some n => exact (Straight.pass (x := (x.names (nameOf s)).isSome) is _).trans rfl)
  obtain ⟨d,h5,run⟩ := bound run
  obtain rfl : d = dylib input.mode := by
    unfold bald_macho_core.OutputMode.is_dylib_like at h5
    split at h5 <;> rename_i m <;> rw [m] <;> exact (same h5).symm
  obtain ⟨every,h6,run⟩ := bound run
  have every_ : every = false → dylib input.mode = false := by
    intro e; subst e
    split at h6
    · simp at h6
    · rename_i no_
      exact Bool.eq_false_iff.mpr no_
  obtain ⟨v1,h7,run⟩ := bound run
  obtain ⟨right,all⟩ := gathered h added h7
  obtain ⟨v2,h8,run⟩ := bound run
  have more : (∀ e ∈ v1.val, e ∈ v2.val) ∧ ∀ e ∈ v2.val, e ∈ v1.val ∨ dylib input.mode = false ∧ e.reexport = none ∧
      seen input.base.val e = ⟨MachoLink.Meaning.Link.headerName,.regular input.base.val,false⟩ := by
    split at h8
    · cases same h8
      exact ⟨fun _ m => m,fun _ m => .inl m⟩
    · rename_i no_
      obtain ⟨s,is,h8⟩ := bound h8
      obtain rfl : header = s := same is
      have is := pushed _ h8
      refine ⟨fun e m => by rw [is]; simp [m],fun e m => ?_⟩
      rw [is,List.mem_append,List.mem_singleton] at m
      refine m.imp_right ?_
      rintro rfl
      exact ⟨Bool.eq_false_iff.mpr no_,rfl,by simp [seen,header_is]⟩
  obtain ⟨v3,h9,run⟩ := bound run
  have picks := chosen chooses h9
  obtain ⟨b2,h10,run⟩ := bound run
  obtain ⟨so,h11,run⟩ := bound run
  obtain ⟨i,h12,run⟩ := bound run
  cases same h12
  obtain ⟨⟨w,_⟩,h13,run⟩ := bound run
  cases same run
  rw [core.slice.iter.IteratorSliceIter.any_eq _ () (fun e => e.weak) (fun _ => rfl)] at h13
  have weak := congrArg Prod.fst (same h13)
  have over : ∀ s, s ∈ so.val ↔ ∃ e ∈ v3.val, e.name = s ∧ e.weak = false ∧ s ∈ ov.keys := by
    split at h11
    · rename_i none_
      cases same h11
      have : ov.keys = [] := by
        have := same (show _ = _ from h10)
        rw [none_] at this
        simpa using this
      simp [this]
    · obtain ⟨i,h12,h11⟩ := bound h11
      cases same h12
      obtain ⟨f,h12,h11⟩ := bound h11
      cases same h12
      obtain ⟨m,h12,h11⟩ := bound h11
      cases same h12
      have is := ParPicks.kept_mapped (fun e => !e.weak && decide (e.name ∈ ov.keys)) (fun e => e.name) (by
        intro e
        refine Eq.trans (b := (if e.weak = true then ok (false,ov) else do
          let b ← std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) ov e.name
          ok (b,ov))) rfl ?_
        cases e.weak <;> simp [holds]) (fun _ => rfl) h11
      intro s
      rw [is]
      simp only [whole,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_iff]
      constructor
      · rintro ⟨e,⟨mem,weak,there⟩,rfl⟩; exact ⟨e,mem,rfl,weak,there⟩
      · rintro ⟨e,mem,rfl,weak,there⟩; exact ⟨e,⟨mem,weak,there⟩,rfl⟩
  constructor
  · intro e mem
    obtain ⟨mem,y,n⟩ := (picks e).mp mem
    rcases more.2 e mem with mem | ⟨d,plain,is⟩
    · exact ⟨(right e mem).1,y,n,.inl ((right e mem).2.resolve_right fun c => by rw [hides _ c] at n; cases n)⟩
    · exact ⟨plain,y,n,.inr ⟨d,is⟩⟩
  · intro e lists y n
    rcases all e lists with ⟨f,mem,called,_⟩ | ⟨names,rest⟩
    · exact .inl ⟨f,(picks f).mpr ⟨more.1 f mem,by rw [called]; exact y,by rw [called]; exact n⟩,called⟩
    · exact .inr ⟨every_ names,rest⟩
  · intro e mem weak there some_
    exact (over _).mpr ⟨e,mem,rfl,weak,(names _).mpr ⟨there,some_⟩⟩
  · intro s mem
    obtain ⟨e,there,is,weak,k⟩ := (over s).mp mem
    exact ⟨e,there,is,weak,((names s).mp k).1⟩
  · simpa [whole] using weak.symm
#print axioms collected
end MachoOfferList
