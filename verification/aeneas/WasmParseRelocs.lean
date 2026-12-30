import WasmParseLoop

/-! The relocations that Bald keeps for each chunk are those that the Lean linker gives it. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Fixup SymbolKind)
open WasmLink.Parse (home near settled Increasing)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Compact := bald_wasm_object.object.relocations.Compact
abbrev Reloc := bald_wasm_object.object.Reloc

/-- The relocation `x` has these parts. -/
def Parts (x : Reloc) (k : Std.U8) (o i : Std.U32) (a : Std.I64) : Prop := x.kind = k ∧ x.offset.val = o.val ∧ x.index = i ∧ x.addend.val = a.val

/-- The part of a relocation of Bald's that `Entry` compares. -/
def Is (x : Reloc) (f : Fixup) : Prop := x.kind.val = f.kind ∧ x.offset.val = f.offset ∧
  f.target = (if x.kind = 6#u8 then .type x.index.val else .symbol x.index.val) ∧ x.addend.val = f.addend

/-- What a short record means. -/
def Short (t : Compact) (k : Std.U8) (o i : Std.U32) (a : Std.I64) : Prop :=
  ∃ x, bald_wasm_object.object.relocations.Compact.decode t = ok x ∧ Parts x k o i a

/-- An addend that a short record can hold. -/
def short (n : Int) : Bool := decide (-2^31 ≤ n ∧ n < 2^31)

theorem narrow_encodes (R : Type) (c : core.clone.Clone Compact) (fin : alloc.vec.Vec Compact → Result bald_wasm_object.object.relocations.Relocations) :
    Encodes (R := R)
      ⟨c,bald_wasm_object.object.relocations.Narrow.Insts.Bald_wasm_objectObjectRelocationsRepresentationCompact.encode,fin⟩ short Short := by
  refine ⟨fun k o i a _ => ?_⟩
  obtain ⟨y,cast,value⟩ := try_i32 a
  cases y with
  | Ok v =>
    have lo := v.hmin
    have hi := v.hmax
    have value : v.val = a.val := value
    refine ⟨_,(Straight.pass cast _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)),
      .inl ⟨by rw [short,decide_eq_true_eq]; scalar_tac,_,rfl,_,(Straight.pass rfl _).trans (Straight.pass rfl _),rfl,index_val o,rfl,?_⟩⟩
    simp [value]
  | Err e =>
    refine ⟨_,(Straight.pass cast _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)),.inr ⟨?_,rfl⟩⟩
    rw [short,decide_eq_false_iff_not]
    exact value

theorem wide_encodes (R : Type) (c : core.clone.Clone Reloc) (fin : alloc.vec.Vec Reloc → Result bald_wasm_object.object.relocations.Relocations) :
    Encodes (R := R)
      ⟨c,bald_wasm_object.object.relocations.Wide.Insts.Bald_wasm_objectObjectRelocationsRepresentationReloc.encode,fin⟩ (fun _ => true) Parts := by
  refine ⟨fun k o i a _ => ⟨_,Straight.pass rfl _,.inl ⟨rfl,_,rfl,rfl,index_val o,rfl,rfl⟩⟩⟩

theorem Entry.short {t : Compact} {f : Fixup} (h : Entry Short t f) :
    ∃ x, bald_wasm_object.object.relocations.Compact.decode t = ok x ∧ Is x f := by
  obtain ⟨k,o,i,a,⟨x,run,rfl,ox,rfl,ax⟩,hk,ho,ht,ha⟩ := h
  exact ⟨x,run,hk,ox.trans ho,ht,ax.trans ha⟩

theorem Entry.wide {t : Reloc} {f : Fixup} (h : Entry Parts t f) : Is t f := by
  obtain ⟨k,o,i,a,⟨rfl,ox,rfl,ax⟩,hk,ho,ht,ha⟩ := h
  exact ⟨hk,ox.trans ho,ht,ax.trans ha⟩

/-- The records of a chunk. -/
def records_of {T : Type} (v : alloc.vec.Vec T) (s : Span) : List T := (v.val.drop s.start.val).take (s.end.val-s.start.val)

theorem before_here (at_ : List Nat) (i : Nat) : at_.countP (· < i) + at_.count i ≤ at_.length := by
  induction at_ with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.count_cons,List.length_cons]
    split <;> split <;> simp_all <;> omega

/-- The span lies in the first `n` records. -/
def Ending (n : Nat) (s : Span) : Prop := s.start.val ≤ s.end.val ∧ s.end.val ≤ n

/-- Each relocation takes a byte or more. -/
theorem relocs_count {symbols types} {b : ByteArray} (n : Nat) {p q : Nat} {found xs : List Fixup}
    (h : WasmLink.Parse.relocs symbols types n found b p = .ok (xs,q)) : p + xs.length ≤ q + found.length := by
  induction n generalizing p found with
  | zero =>
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    simp
  | succ n ih =>
    obtain ⟨f,p1,one,rest⟩ := WasmLink.Parse.get_bind.1 h
    have := ih rest
    have := (WasmLink.Parse.reloc_moves one).2
    simp only [List.length_append,List.length_cons,List.length_reverse,List.length_nil] at *
    omega

/-- Each field for a LEB128 number that lies in the chunk has the longest spelling. Bald refuses other files. -/
def Longest (c : Part) (ys : List Fixup) : Prop :=
  ∀ f ∈ (placed c).item.share ys, WasmLink.Parse.padded (placed c).bytes f.offset (WasmLink.Parse.width f.kind) = true

/-- **The relocations of a section.** If Bald and the Lean linker read the same list, and it is in order, then each chunk of Bald's keeps
the relocations that lie in it, in the same order, with their offsets from its start. The Lean linker accepts no other lists. -/
theorem relocs_held {R T : Type} {z : Section R T} {fits : Int → Bool} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop}
    (encodes : Encodes z.inst fits means) {kinds : List SymbolKind} (kinds_ : Kinds z.symbols kinds) {chunks : Slice Part} (laid : Laid chunks)
    (fresh : ∀ c ∈ chunks.val, ¬ c.relocs.start.val < c.relocs.end.val) (numbers : z.base.val + chunks.val.length ≤ Std.Usize.max) {r r' : Reader}
    {out out' : bald_wasm_input_relocs.input_relocs.Decoded T}
    (room : out.records.val.length + r.bytes.val.length ≤ Std.Usize.max) (room' : out.extra_runs.val.length + r.bytes.val.length ≤ Std.Usize.max)
    {chunks' : Slice Part}
    (run : bald_wasm_input_relocs.input_relocs.decode_section z.inst r z.symbols z.types z.number z.base chunks out = ok (.Ok true,r',chunks',out'))
    {ys : Array Fixup} {q : Nat} (reads : WasmLink.vec WasmLink.relocEntry (input r) r.pos.val = .ok (ys,q)) (up : Increasing ys.toList) :
    q = r'.pos.val ∧ out'.extra_runs = out.extra_runs ∧ places chunks' = places chunks ∧ out.records.val <+: out'.records.val ∧
    out'.code_ref_funcs = (out.code_ref_funcs || ys.toList.any (refers_to chunks (z.number = 10#u8))) ∧
    out'.custom_type_relocs = (out.custom_type_relocs || (z.number = 0#u8 && ys.toList.any (·.kind == 6))) ∧
    out'.records.val.length = out.records.val.length + ys.toList.length ∧ ys.toList.length ≤ q ∧
    ∀ (i : Nat) (c c' : Part), chunks.val[i]? = some c → chunks'.val[i]? = some c' →
      (∃ s, c' = { flagged ((ys.toList.filter (placed c).item.holds).any (tabled ·.kind)) c with relocs := s }) ∧
      List.Forall₂ (Entry means) (records_of out'.records c'.relocs) ((placed c).item.share ys.toList) ∧ Longest c ys.toList ∧
      (Ending out.records.val.length c.relocs → Ending out'.records.val.length c'.relocs) := by
  obtain ⟨x,run',h⟩ := section_reads encodes kinds_ laid fresh numbers r room room'
  have same : (.Ok true,r',chunks',out') = x := by simpa using run.symm.trans run'
  subst same
  rcases h with ⟨r2,xs,_,plain_,chunks2,out2,e,h,_⟩ | ⟨-,⟨e,he⟩ | ⟨he,-⟩⟩
  rotate_left
  · cases he
  · cases he
  cases e
  obtain ⟨list_,all⟩ := WasmLink.Parse.fieldList_list plain_
  obtain ⟨rfl,rfl,known⟩ := WasmLink.Parse.list_agree list_ reads
  have pos (f) (mem : f ∈ ys.toList) : 0 < WasmLink.Parse.width f.kind := by
    obtain ⟨r,is⟩ := Option.isSome_iff_exists.mp (known f mem)
    exact WasmLink.Parse.width_pos is
  have rising : (ys.toList.map (home (places chunks))).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact up.imp_of_mem fun ma mb le => WasmLink.Parse.home_mono laid.apart (all _ ma) (all _ mb) (pos _ mb) le
  obtain ⟨runs,spans⟩ := h.spans rising
  obtain ⟨rs,rv,entries⟩ := h.records
  have few : ys.toList.length ≤ r'.pos.val := by
    obtain ⟨n,p1,first,rest⟩ := WasmLink.Parse.get_bind.1 list_
    have := relocs_count n rest
    simp only [List.length_nil] at this
    omega
  have many : rs.length = ys.toList.length := by rw [entries.length_eq,List.length_map]
  refine ⟨rfl,runs,h.same,⟨rs,rv.symm⟩,h.refs,h.types,by
    have rv : out'.records.val = out.records.val ++ rs := rv
    rw [rv,List.length_append,many],few,fun i c c' at_ at' => ?_⟩
  have here : (places chunks)[i]? = some (placed c) := by rw [places_at,at_]; rfl
  have mine (f) (mem : f ∈ ys.toList) : (home (places chunks) f == i) = (placed c).item.holds f := by
    refine Bool.eq_iff_iff.mpr ⟨fun e => ?_,fun holds => by simp [WasmLink.Parse.home_of laid.apart (pos f mem) here holds]⟩
    obtain ⟨d,hd,holds⟩ := WasmLink.Parse.home_holds (all f mem)
    rw [beq_iff_eq.mp e,here] at hd
    cases hd; exact holds
  refine ⟨?_,?_,fun f mem => ?_,?_⟩
  · obtain ⟨s,is⟩ := h.part i c' c at' at_
    refine ⟨s,?_⟩
    rw [List.any_filter]
    have : (ys.toList.any fun f => home (places chunks) f == i && tabled f.kind) = ys.toList.any fun f => (placed c).item.holds f && tabled f.kind := by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.any_eq_true]
      exact exists_congr fun f => and_congr_right fun mem => by rw [mine f mem]
    rw [← this]
    exact is
  · have span := spans i c' c at' at_
    rw [← WasmLink.Parse.home_share laid.apart all pos here]
    have stand := WasmLink.Parse.together (List.pairwise_map.mp rising) i
    have c1 : (ys.toList.map (home (places chunks))).count i = ys.toList.countP (home (places chunks) · == i) := by
      rw [List.count,List.countP_map]; rfl
    have c2 : (ys.toList.map (home (places chunks))).countP (· < i) = ys.toList.countP (home (places chunks) · < i) := by
      rw [List.countP_map]; rfl
    unfold Spans at span
    rw [c1,c2] at span
    rw [stand,List.map_take,List.map_drop,records_of]
    by_cases zero : ys.toList.countP (home (places chunks) · == i) = 0
    · rw [ite_eq_left zero] at span
      have := fresh c (List.mem_of_getElem? at_)
      rw [span,zero,show c.relocs.end.val - c.relocs.start.val = 0 by omega]
      exact .nil
    · rw [ite_eq_right zero] at span
      obtain ⟨s1,s2⟩ := span
      have rv : out'.records.val = out.records.val ++ rs := rv
      have s1 : c'.relocs.start.val = out.records.val.length + ys.toList.countP (home (places chunks) · < i) := s1
      rw [s2,s1,Nat.add_sub_cancel_left,rv,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left]
      exact List.forall₂_take _ (List.forall₂_drop _ entries)
  · rw [← WasmLink.Parse.home_share laid.apart all pos here] at mem
    obtain ⟨g,there,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mg,at_home⟩ := List.mem_filter.mp there
    have at_home := beq_iff_eq.mp at_home
    have good := all g mg
    unfold WasmLink.Parse.settled at good
    rw [at_home,here] at good
    simp only [WasmLink.Parse.near,at_home,here,Option.elim_some]
    exact good
  · intro was
    have span := spans i c' c at' at_
    unfold Spans at span
    have all_ := before_here (ys.toList.map (home (places chunks))) i
    have rv : out'.records.val = out.records.val ++ rs := rv
    rw [List.length_map] at all_
    split at span
    · rw [span,rv,List.length_append]
      exact ⟨was.1,by have := was.2; omega⟩
    · have start : c'.relocs.start.val = out.records.val.length + (ys.toList.map (home (places chunks))).countP (· < i) := span.1
      have end_ : c'.relocs.end.val = out.records.val.length + (ys.toList.map (home (places chunks))).countP (· < i) +
          (ys.toList.map (home (places chunks))).count i := span.2
      rw [Ending,start,end_,rv,List.length_append,many]
      omega

/-- What Bald has of a list of relocations after `decode_section`. -/
structure ListHeld {T : Type} (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (number : Std.U8) (chunks : Slice Part)
    (out : bald_wasm_input_relocs.input_relocs.Decoded T) (ys : List Fixup) (chunks' : Slice Part) (out' : bald_wasm_input_relocs.input_relocs.Decoded T) (size : Nat) : Prop where
  runs : out'.extra_runs = out.extra_runs
  places_ : places chunks' = places chunks
  records : out.records.val <+: out'.records.val
  refs : out'.code_ref_funcs = (out.code_ref_funcs || ys.any (refers_to chunks (number = 10#u8)))
  types : out'.custom_type_relocs = (out.custom_type_relocs || (number = 0#u8 && ys.any (·.kind == 6)))
  each_ : ∀ (i : Nat) (c c' : Part), chunks.val[i]? = some c → chunks'.val[i]? = some c' →
      (∃ s, c' = { flagged ((ys.filter (placed c).item.holds).any (tabled ·.kind)) c with relocs := s }) ∧
      List.Forall₂ (Entry means) (records_of out'.records c'.relocs) ((placed c).item.share ys) ∧ Longest c ys ∧
      (Ending out.records.val.length c.relocs → Ending out'.records.val.length c'.relocs)
  count : out'.records.val.length = out.records.val.length + ys.length
  few : ys.length ≤ size
  quiet : out.overlap = false → Clear ys → out'.overlap = false

/-- What the first relocations of a list are. -/
theorem many_begins (n : Nat) {b : ByteArray} {p q : Nat} {found ys : Array Fixup} (h : WasmLink.relocEntry.many n found b p = .ok (ys,q)) :
    found.toList <+: ys.toList := by
  induction n generalizing p found with
  | zero =>
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    exact List.prefix_rfl
  | succ n ih =>
    obtain ⟨f,p1,-,rest⟩ := WasmLink.Parse.get_bind.1 h
    exact .trans ⟨[f],by simp⟩ (ih rest)

theorem list_begins {kinds types} {b : ByteArray} {p p1 q q' n k : Nat} {ws : List Fixup} {ys : Array Fixup} (first : Codec.u32.get b p = .ok (n,p1)) (le : k ≤ n)
    (part : WasmLink.Parse.relocs kinds types k [] b p1 = .ok (ws,q)) (all : WasmLink.vec WasmLink.relocEntry b p = .ok (ys,q')) : ws <+: ys.toList := by
  obtain ⟨n',p2,first',rest⟩ := WasmLink.Parse.get_bind.1 all
  cases first.symm.trans first'
  suffices h : ∀ (k n p : Nat) (found : Array Fixup), k ≤ n → WasmLink.Parse.relocs kinds types k found.toList b p = .ok (ws,q) →
      WasmLink.relocEntry.many n found b p = .ok (ys,q') → ws <+: ys.toList from h k n p1 #[] le part rest
  intro k
  induction k with
  | zero =>
    intro n p found _ a all
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 a
    exact many_begins n all
  | succ k ih =>
    intro n p found le a all
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨f,p1,one,a⟩ := WasmLink.Parse.get_bind.1 a
    obtain ⟨g,p2,one',all⟩ := WasmLink.Parse.get_bind.1 all
    obtain ⟨rfl,rfl,-⟩ := WasmLink.Parse.reloc_agree one one'
    exact ih n _ (found.push f) (by omega) (by simpa using a) all

/-- Bald reads this list, or refuses the file, or has an addend that needs wide records. -/
theorem relocs_meet {R T : Type} {z : Section R T} {fits : Int → Bool} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop}
    (encodes : Encodes z.inst fits means) {kinds : List SymbolKind} (kinds_ : Kinds z.symbols kinds) {chunks : Slice Part} (laid : Laid chunks)
    (fresh : ∀ c ∈ chunks.val, ¬ c.relocs.start.val < c.relocs.end.val) (numbers : z.base.val + chunks.val.length ≤ Std.Usize.max) {r : Reader}
    {out : bald_wasm_input_relocs.input_relocs.Decoded T}
    (room : out.records.val.length + r.bytes.val.length ≤ Std.Usize.max) (room' : out.extra_runs.val.length + r.bytes.val.length ≤ Std.Usize.max)
    {ys : Array Fixup} {q : Nat} (reads : WasmLink.vec WasmLink.relocEntry (input r) r.pos.val = .ok (ys,q)) (up : Increasing ys.toList) :
    ∃ x r' chunks' out', bald_wasm_input_relocs.input_relocs.decode_section z.inst r z.symbols z.types z.number z.base chunks out = ok (x,r',chunks',out') ∧
      ((x = .Ok true ∧ r'.bytes = r.bytes ∧ r'.pos.val = q ∧ ListHeld means z.number chunks out ys.toList chunks' out' q) ∨ (∃ e, x = .Err e) ∨
        x = .Ok false ∧ ∃ ws, ws <+: ys.toList ∧ (∃ f ∈ ws, fits f.addend = false) ∧ Marked chunks ws chunks') := by
  obtain ⟨⟨x,r',chunks',out'⟩,run,⟨r2,xs,same,plain_,chunks2,out2,e,h,quiet⟩ | ⟨-,no⟩⟩ := section_reads encodes kinds_ laid fresh numbers r room room'
  · cases e
    obtain ⟨rfl,rfl,-⟩ := WasmLink.Parse.list_agree (WasmLink.Parse.fieldList_list plain_).1 reads
    obtain ⟨-,a,b,c,d,e,n,m,f⟩ := relocs_held encodes kinds_ laid fresh numbers room room' run reads up
    exact ⟨_,_,_,_,run,.inl ⟨rfl,same,rfl,a,b,c,d,e,f,n,m,quiet⟩⟩
  · exact ⟨_,_,_,_,run,.inr (no.imp id fun ⟨a,_,_,_,ws,_,first,le,part,wide,marked⟩ => ⟨a,ws,list_begins first le part reads,wide,marked⟩)⟩

#print axioms narrow_encodes
#print axioms wide_encodes
#print axioms relocs_held
#print axioms relocs_meet
end WasmParse
