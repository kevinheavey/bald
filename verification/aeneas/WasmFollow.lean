import WasmArrange
import WasmSelected

/-! The end of a replayed link: the objects, their COMDAT groups and the definitions follow the order (`arrange::follow`), and the names that wasm-ld met
first get their definitions back (`arrange::table`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun
namespace WasmFollow
open WasmWinner (Object Row row symbol? winnerOf Each Lookup)
open WasmReorder (Syms symsOf)
open WasmGroups (Upto Sets)
open WasmNamed (Made Spells)
open WasmChosen (Spelled Arranged Rows)
open WasmReplay (Setting isGlobal)
open WasmSteps (deref_val)
open WasmSelected (Files Looked selected)
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Where a definition is, once the objects have moved. -/
def moved (position : List Std.Usize) (r : Std.Usize × Std.Usize) : Std.Usize × Std.Usize := ((position[r.1.val]?).getD r.1,r.2)

theorem shift_exact {s t : Slice (Std.Usize × Std.Usize)} {position : Slice Std.Usize} (run : arrange.shift s position = ok t) : t.val = s.val.map (moved position.val) := by
  unfold arrange.shift at run
  obtain ⟨⟨it,back⟩,start,run⟩ := bind_ok.mp run
  have := same start
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨done_,run_,run⟩ := bind_ok.mp run
  cases same run
  unfold arrange.shift_loop at run_
  have := PartialLoop.returns (inv := fun x => x.1.slice = s ∧ Upto (moved position.val) s.val x.1.i x.2)
    (post := fun r => r.slice.val.length = s.val.length ∧ ∀ j, r.slice.val[j]? = s.val[j]?.map (moved position.val)) (by
      rintro ⟨⟨sl,i⟩,back⟩ r ⟨rfl,seen⟩ one
      simp only at seen one
      unfold arrange.shift_loop.body core.slice.iter.IteratorIterMut.next at one
      by_cases lt : i < sl.val.length
      · have lt' : i < sl.len.val := lt
        simp only [lt',_root_.dite_true] at one
        obtain ⟨⟨o,it',nb⟩,first,one⟩ := bind_ok.mp one
        have := same first
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl,rfl⟩ := this
        obtain ⟨q,at_,one⟩ := bind_ok.mp one
        cases same one
        have at_ := WasmWinner.index_slice at_
        have := seen.next (List.getElem?_eq_getElem lt)
        unfold moved at this
        rw [show position.val[(sl.val[i]).1.val]? = some q from at_] at this
        exact ⟨rfl,this⟩
      · have lt' : ¬i < sl.len.val := lt
        simp only [lt',_root_.dite_false] at one
        obtain ⟨⟨o,it',nb⟩,first,one⟩ := bind_ok.mp one
        have := same first
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl,rfl⟩ := this
        cases same one
        obtain ⟨a,b⟩ := seen ⟨sl,i⟩ rfl
        refine ⟨a,fun j => (b j).trans ?_⟩
        split
        · rfl
        · have out : sl.val.length ≤ j := by omega
          simp [List.getElem?_eq_none out]) ⟨rfl,fun im size => ⟨size,fun j => by simp⟩⟩ run_
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map]
  exact this.2 j

variable {g : Setting} {l : WasmLink.Meaning.Link} {parsed listed others : List Nat} {has} {first : Nat → WasmLink.ObjectFile} {lazy : List WasmOffers.Lazy} {rows : List (Slice Std.Usize)}

/-- **All of this follows the order.** The premises about it are what `definitions_right` proves of it. -/
theorem follow_right {notes : Slice (Std.Usize × Std.Usize)} (found : g.Found l parsed listed (notes.val.map row)) (sets : Sets has)
    (fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z)
    {st st' : state.State} {os0 : List Object} {order : arrange.Arrangement} {rules : bald_wasm_resolution.winner.Rules} {ins ins' firsts position}
    (kept : WasmSteps.Kept has first g.member g.w.eager lazy rows st os0 g.file os0.length os0.length)
    (handed : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows) (native : WasmWinner.Native rules)
    (parse_ : order.parse.val.map (·.val) = parsed ++ others) (layout_ : order.layout.val.map (·.val) = listed ++ others)
    (others_ : others = (List.range g.w.objects).filter (· ∉ parsed))
    (left_ : ∀ m, m ∈ order.unreached.val.map (·.val) ↔ ∃ f, g.w.member m = some f ∧ f ∉ parsed)
    (small : ∀ e ∈ notes.val, e.1.val < 2^32) (run : arrange.follow st order notes ins rules = ok ((firsts,position),st',ins')) :
    st'.known.names = st.known.names ∧ st'.objects.val.length = os0.length ∧
    (∀ (p : Nat) (s : Std.Usize), order.layout.val[p]? = some s → ∃ o0 o1 o2, os0[s.val]? = some o0 ∧ st'.objects.val[p]? = some o2 ∧ WasmArrange.Decided o0 o1 ∧ WasmArrange.Apart o1 o2) ∧
    (∀ r, r ∈ firsts.val ↔ ∃ f, (order.layout.val.map (·.val))[r.1.val]? = some f ∧ ∃ id, (id,f) ∈ notes.val.map row ∧ (WasmFirsts.firstOf (symsOf st.symbols f) id).map (·.index.val) = some r.2.val) ∧
    ∀ t, st'.known.slots = some t →
      ∃ calls, Arranged g l parsed listed others (alloc.vec.Vec.deref st'.objects) (order.layout.val.map (·.val)) st.symbols calls (winnerOf t) := by
  have size : os0.length = g.w.objects := by rw [handed.objects_,kept.length_]
  have every := WasmArrange.all_of found others_
  have every' : (listed ++ others).Perm (List.range g.w.objects) := (found.same.append_right _).trans every
  have lay : WasmPermute.Layout order.layout.val os0.length := by
    refine ⟨?_,by rw [layout_]; exact every'.nodup_iff.mpr List.nodup_range,fun s m => ?_⟩
    · have := every'.length_eq
      rw [← layout_,List.length_map,List.length_range] at this; omega
    · have : s.val ∈ List.range g.w.objects := every'.mem_iff.mp (by rw [← layout_]; exact List.mem_map_of_mem m)
      rw [size]; exact List.mem_range.mp this
  unfold arrange.follow at run
  obtain ⟨first1,find,run⟩ := bind_ok.mp run
  obtain ⟨⟨moves,st2⟩,arrange_,run⟩ := bind_ok.mp run
  obtain ⟨pos,places,run⟩ := bind_ok.mp run
  obtain ⟨first2,shift_,run⟩ := bind_ok.mp run
  obtain ⟨⟨s,back⟩,view,run⟩ := bind_ok.mp run
  have := same view
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨s1,ins1⟩,insert_,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := this
  obtain ⟨⟨⟨_,names_,still⟩,_⟩,length_,from_,table_⟩ := WasmArrange.arrange_right found sets fresh kept size native parse_ layout_ others_ handed.member_ left_
    (WasmArrange.rows_kept found kept size handed) arrange_
  have apart := WasmArrange.insert_exact insert_ (by rw [WasmArrange.slice_val,length_]; exact lay.length)
  rw [WasmArrange.slice_val] at apart
  refine ⟨names_,?_,fun p s h => ?_,fun r => ?_,fun t e => ?_⟩
  · show s1.val.length = _
    rw [← apart.length_eq]; exact length_
  · obtain ⟨o0,o1,h0,h1,d⟩ := from_ p s h
    rcases WasmArrange.Apart.at (os := st2.objects.val) (os' := s1.val) apart p with ⟨_,none_⟩ | ⟨o1',o2,h2,h3,a⟩
    · rw [none_] at h1; cases h1
    · rw [h1] at h2; cases h2
      exact ⟨o0,o1,o2,h0,h3,d,a⟩
  · have noted := WasmFirsts.firsts_right small find
    -- Each file with a noted name has a place.
    have place : ∀ {id f : Std.Usize}, (id,f) ∈ notes.val → ∃ (p : Nat) (s : Std.Usize), order.layout.val[p]? = some s ∧ s = f := by
      intro id f m
      have := found.notes (row (id,f)) (List.mem_map_of_mem m)
      have : f.val ∈ order.layout.val.map (·.val) := by rw [layout_]; exact List.mem_append_left _ (found.same.mem_iff.mpr this)
      obtain ⟨s,ms,e⟩ := List.mem_map.mp this
      obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp ms
      exact ⟨p,s,hp,UScalar.eq_of_val_eq e⟩
    have entry : ∀ {id f : Nat}, (id,f) ∈ notes.val.map row ↔ ∃ x ∈ notes.val, x.1.val = id ∧ x.2.val = f := by
      intro id f
      simp only [List.mem_map,row,Prod.mk.injEq]
    have at_ : ∀ {p f : Nat}, (order.layout.val.map (·.val))[p]? = some f ↔ ∃ s, order.layout.val[p]? = some s ∧ s.val = f := by
      intro p f
      rw [List.getElem?_map,Option.map_eq_some_iff]
    rcases tested places with ⟨yes,places⟩ | ⟨no,places⟩
    · obtain ⟨v,where_,places⟩ := bind_ok.mp places
      cases same places
      obtain ⟨⟨s3,back1⟩,view1,shift_⟩ := bind_ok.mp shift_
      have := same view1
      simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      obtain ⟨s4,shifted,shift_⟩ := bind_ok.mp shift_
      cases same shift_
      have shifted := shift_exact shifted
      rw [WasmArrange.slice_val,deref_val] at shifted
      obtain ⟨_,where_⟩ := WasmPermute.positions_exact where_ lay
      show r ∈ (alloc.vec.Vec.mk s4).val ↔ _
      rw [shifted,List.mem_map]
      constructor
      · rintro ⟨r0,m,rfl⟩
        obtain ⟨id,mn,hx⟩ := (noted r0).mp m
        obtain ⟨p,s,hp,rfl⟩ := place mn
        obtain ⟨q,hq,e⟩ := where_ p _ hp
        refine ⟨r0.1.val,at_.mpr ⟨_,?_,rfl⟩,id.val,entry.mpr ⟨_,mn,rfl,rfl⟩,hx⟩
        unfold moved
        rw [hq]
        show order.layout.val[q.val]? = _
        rw [e]; exact hp
      · rintro ⟨f,hp,id,mn,hx⟩
        obtain ⟨s,hs,rfl⟩ := at_.mp hp
        obtain ⟨⟨a,b⟩,ma,rfl,e⟩ := entry.mp mn
        have e : b = s := UScalar.eq_of_val_eq e
        subst e
        refine ⟨(b,r.2),(noted _).mpr ⟨a,ma,hx⟩,?_⟩
        obtain ⟨q,hq,e⟩ := where_ _ _ hs
        unfold moved
        rw [hq]
        exact Prod.ext (UScalar.eq_of_val_eq e) rfl
    · cases same places
      cases same shift_
      have still := still (by simpa using no)
      have here : ∀ {p f : Nat}, (order.layout.val.map (·.val))[p]? = some f ↔ p = f ∧ f < os0.length := by
        intro p f
        rw [still,List.getElem?_eq_some_iff]
        constructor
        · rintro ⟨lt,e⟩; rw [List.getElem_range] at e; exact ⟨e,by rw [← e]; simpa using lt⟩
        · rintro ⟨rfl,lt⟩; exact ⟨by simpa using lt,List.getElem_range _⟩
      rw [noted r]
      constructor
      · rintro ⟨id,mn,hx⟩
        have := found.within _ (found.notes (row (id,r.1)) (List.mem_map_of_mem mn))
        exact ⟨r.1.val,here.mpr ⟨rfl,by rw [size]; exact this⟩,id.val,entry.mpr ⟨_,mn,rfl,rfl⟩,hx⟩
      · rintro ⟨f,hp,id,mn,hx⟩
        obtain ⟨rfl,_⟩ := here.mp hp
        obtain ⟨⟨a,b⟩,ma,rfl,e⟩ := entry.mp mn
        have e : b = r.1 := UScalar.eq_of_val_eq e
        subst e
        exact ⟨a,ma,hx⟩
  · obtain ⟨calls,arr⟩ := table_ t e
    exact ⟨calls,WasmArrange.Arranged.apart arr (by rw [deref_val,deref_val]; show List.Forall₂ _ _ (alloc.vec.Vec.mk s1).val; rw [← WasmArrange.slice_val]; exact apart)⟩

/-- A table with numbered names finds a name by its number. -/
def Numbered (look : bald_wasm_definitions.definitions.Definitions → Str → Option Row) : Prop :=
  ∀ {n slots id z}, Made n → Spells n id z → look (.Interned n slots) z = winnerOf slots id

/-- What an object stands for, wherever it is and whatever groups it lost. -/
theorem held_same {o0 o1 o2 : Object} (d : WasmArrange.Decided o0 o1) (a : WasmArrange.Apart o1 o2) (s : WasmWinner.Symbol) :
    o2.symbols = o0.symbols ∧ WasmSelected.heldOf o2 s = WasmSelected.heldOf o0 s := by
  have h := d.1
  unfold WasmGroups.Same at h
  unfold WasmArrange.Apart at a
  constructor
  · rw [a,h]
  · unfold WasmSelected.heldOf; rw [a,h]

/-- **What Bald selects in a replayed link** is what the Lean linker selects, as far as files go. `held` is for the reader of objects. `typed` holds in every link
that the claim is about. -/
theorem replayed_right {notes : Slice (Std.Usize × Std.Usize)} (good : g.Good) (found : g.Found l parsed listed (notes.val.map row)) (sets : Sets has)
    (fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z)
    {look : bald_wasm_definitions.definitions.Definitions → Str → Option Row} (map : Lookup look) (numbered : Numbered look)
    {st st' st'' : state.State} {os0 : List Object} {order : arrange.Arrangement} {rules : bald_wasm_resolution.winner.Rules} {ins ins' firsts position defs}
    (kept : WasmSteps.Kept has first g.member g.w.eager lazy rows st os0 g.file os0.length os0.length)
    (handed : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows) (native : WasmWinner.Native rules)
    (parse_ : order.parse.val.map (·.val) = parsed ++ others) (layout_ : order.layout.val.map (·.val) = listed ++ others)
    (others_ : others = (List.range g.w.objects).filter (· ∉ parsed))
    (left_ : ∀ m, m ∈ order.unreached.val.map (·.val) ↔ ∃ f, g.w.member m = some f ∧ f ∉ parsed)
    (run : arrange.follow st order notes ins rules = ok ((firsts,position),st',ins'))
    (table : arrange.table st' rules (alloc.vec.Vec.deref firsts) = ok (some defs,st''))
    (typed : ∀ (c d : Std.Usize × Std.Usize) s a, c ∈ firsts.val → symbol? st'.objects.val (row c) = some s → symbol? st'.objects.val (row d) = some a → s.«name» = a.«name» →
      WasmWinner.Counts (alloc.vec.Vec.deref st'.objects) c → WasmWinner.Counts (alloc.vec.Vec.deref st'.objects) d → a.kind = s.kind ∧ WasmWinner.Typed (alloc.vec.Vec.deref st'.objects) s c d)
    (held : ∀ (f i : Nat) o s sy, os0[f]? = some o → o.symbols.val[i]? = some s → (g.file f).symbols[i]? = some sy →
      sy.kind ≠ .section_ ∨ sy.definition = .undefined → WasmSelected.heldOf o s = (g.file f).held sy) :
    st''.objects = st'.objects ∧
    let x := selected st'.objects.val (look defs) (listed ++ others) parsed
    Files l x ∧ Looked l st'.objects.val (look defs) x := by
  obtain ⟨names_,length_,from_,noted,arranged_⟩ := follow_right found sets fresh kept handed native parse_ layout_ others_ left_ (fun e m => by
    obtain ⟨f,x,mx,ex⟩ := found.named (row e) (List.mem_map_of_mem m)
    rw [handed.rows_] at mx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mx
    have : y.id.val = e.1.val := ex
    rw [← this]; exact y.id.hBounds) run
  unfold arrange.table at table
  cases slots : st'.known.slots with
  | none =>
    rw [slots] at table
    obtain ⟨cf,branch,table⟩ := bind_ok.mp table
    cases same branch
    obtain ⟨o2,none2,table⟩ := bind_ok.mp table
    cases same none2
    cases same table
  | some t =>
  rw [slots] at table
  obtain ⟨cf,branch,table⟩ := bind_ok.mp table
  cases same branch
  obtain ⟨⟨n,n1⟩,taken,table⟩ := bind_ok.mp table
  have taken : n = st'.known.names := by
    obtain ⟨d,_,taken⟩ := bind_ok.mp taken
    have := same taken
    simp only [Prod.mk.injEq] at this
    exact this.1.symm
  subst taken
  obtain ⟨defs',keep,table⟩ := bind_ok.mp table
  cases same table
  have keep := WasmWinner.keep_exact keep native map
  obtain ⟨calls,arr⟩ := arranged_ t slots
  have made : Made st'.known.names := by rw [names_]; exact kept.recorded.made
  rw [deref_val] at keep
  have short : (order.layout.val.map (·.val)).length ≤ Std.Usize.max := by rw [List.length_map]; exact order.layout.property
  have tab := WasmSelected.table_right good found arr short keep noted (by simpa only [deref_val] using typed) (fun id z lt sp => by
    obtain ⟨y,hy⟩ := made.read id (by rw [names_,← handed.names_]; exact lt)
    have : z = y := sp.bytes (handed.spell_ id y (by rw [← names_]; exact hy))
    rw [this]; exact numbered made hy)
  rw [layout_] at tab arr
  refine ⟨rfl,?_⟩
  have := WasmSelected.selected_right good found (arr.laid good) tab (fun p f i o s sy hp _ ho hs hy c => by
    rw [← layout_,List.getElem?_map] at hp
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨o0,o1,o2,h0,h2,d,a⟩ := from_ p u hu
    rw [deref_val,h2] at ho; cases ho
    obtain ⟨e1,e2⟩ := held_same d a s
    rw [e2]
    exact held u.val i o0 s sy h0 (by rw [← e1]; exact hs) hy c)
  rw [deref_val] at this
  exact this

#print axioms shift_exact
#print axioms follow_right
#print axioms replayed_right
end WasmFollow
