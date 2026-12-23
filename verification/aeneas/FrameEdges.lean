import ScanFrames

/-! The edges of an .eh_frame section that do not depend on a function: those of its zero terminator, and those to
merge sections. -/
open Aeneas Aeneas.Std Result bald_gc_closure bald_gc_section_scan
open GcEdgeWord SymbolEdge ScanRows ScanFrames
namespace FrameEdges
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S R : Type}

/-- Where a sink keeps its edges and its pins. -/
structure Notes (sink : Sink S) (log pins : S → Set Nat) : Prop where
  edge : ∀ s e s', sink.edge s e = ok s' → log s' = insert (Edge.raw e) (log s) ∧ pins s' = pins s
  referenced : ∀ s i s', sink.referenced s i = ok s' → log s' = log s ∧ pins s' = pins s
  pin : ∀ s n s', sink.pin s n = ok s' → log s' = log s ∧ pins s' = insert n.val (pins s)

/-- The edge of a relocation in the terminator, unless it has type 0. -/
def fires (obj : bald_input_types.ObjectFile) (r : bald_elf_abi.Rela) : Option Nat := wanted obj true r

/-- The relocations from `start` on, up to the first at or after `stop`. -/
def head (rs : List bald_elf_abi.Rela) (start stop : Nat) : List bald_elf_abi.Rela := (rs.drop start).takeWhile (·.r_offset.val < stop)

/-- The terminator notes the edge of each relocation in its four bytes. If there is one, the section is pinned. -/
theorem terminator_exact (row : Row R) {sink : Sink S} {log pins : S → Set Nat} (notes : Notes sink log pins)
    {obj : bald_input_types.ObjectFile} (sound : Sound obj) (si offset : Std.Usize) (small : si.val < 2^32)
    (room : offset.val + 4 ≤ Std.Usize.max) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs)
    (start : Std.Usize) {s s' : S} (run : terminator_edges row sink obj si offset rows start s = ok s') :
    log s' = log s ∪ {n | ∃ r ∈ head rs start.val (offset.val + 4), fires obj r = some n} ∧
      pins s' = pins s ∪ {n | n = si.val ∧ ∃ r ∈ head rs start.val (offset.val + 4), fires obj r ≠ none} := by
  have length : rows.val.length = rs.length := all.length_eq
  have size : (Slice.len rows).val = rows.val.length := by simp
  have limit : rows.val.length ≤ Std.Usize.max := rows.property
  have number : (UScalar.cast .U32 si : Std.U32).val = si.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  obtain ⟨stop,plus4,wrap4,stop_⟩ := Straight.plusSize offset 4#usize (by simpa using room)
  have stop_ : stop.val = offset.val + 4 := by simpa using stop_
  have wide : (UScalar.cast .U64 stop : Std.U64).val = stop.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (stop.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by
      change System.Platform.numBits ≤ 64; have := System.Platform.numBits_eq; omega)))
  suffices ∀ (n : Nat) (index : Std.Usize) (done_ : Bool) (s s' : S), rows.val.length - index.val = n →
      (done_ = true → si.val ∈ pins s) →
      terminator_edges_loop row sink obj obj.cache_record obj.e_machine obj.elf32 obj.big_endian obj.e_flags obj.origin
        obj.name_flags obj.section_features obj.common_storage obj.has_deplibs obj.attributes_section obj.first_global obj.relas
        obj.alloc_rela_count obj.copied_bytes obj.section_sizes obj.merge_bytes obj.versioned_globals obj.symbol_features
        obj.has_merge_symbol obj.may_have_link_order obj.unknown_alloc_type obj.nonalloc_relocations obj.decompressed si offset rows
        s done_ index = ok s' →
      log s' = log s ∪ {n | ∃ r ∈ head rs index.val (offset.val + 4), fires obj r = some n} ∧
        pins s' = pins s ∪ {n | n = si.val ∧ ∃ r ∈ head rs index.val (offset.val + 4), fires obj r ≠ none} from
    this _ start false s s' rfl (by simp) run
  intro n
  induction n with
  | zero =>
    intro index done_ s s' left _ run
    have past : ¬index.val < rows.val.length := by omega
    have none_ : head rs index.val (offset.val + 4) = [] := by rw [head,List.drop_eq_nil_of_le (by omega)]; rfl
    unfold terminator_edges_loop at run
    rcases ScanFrames.round run with ⟨x,body,rest⟩ | body
    · simp [terminator_edges_loop.body,UScalar.lt_equiv,size,past] at body
    · simp only [terminator_edges_loop.body,UScalar.lt_equiv,size,past,ite_false] at body
      obtain rfl := ControlFlow.done.inj (ok_injective body)
      simp [none_]
  | succ n ih =>
    intro index done_ s s' left pinned run
    have more : index.val < rows.val.length := by omega
    obtain ⟨up,plus1,wrap1,up_⟩ := next_ index (by omega)
    obtain ⟨r,there,reads⟩ := row_at row all (List.getElem?_eq_getElem more)
    have cut : head rs index.val (offset.val + 4) =
        if r.r_offset.val < offset.val + 4 then r :: head rs up.val (offset.val + 4) else [] := by
      obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp there
      rw [head,List.drop_eq_getElem_cons inside,is,List.takeWhile_cons,up_]
      simp [head]
    -- One round: what it does, and that the walk goes on.
    have step : ∀ y, terminator_edges_loop.body row sink obj obj.cache_record obj.e_machine obj.elf32 obj.big_endian obj.e_flags obj.origin
        obj.name_flags obj.section_features obj.common_storage obj.has_deplibs obj.attributes_section obj.first_global obj.relas
        obj.alloc_rela_count obj.copied_bytes obj.section_sizes obj.merge_bytes obj.versioned_globals obj.symbol_features
        obj.has_merge_symbol obj.may_have_link_order obj.unknown_alloc_type obj.nonalloc_relocations obj.decompressed si offset rows
        s done_ index = ok y →
        (r.r_offset.val < offset.val + 4 ∧ ∃ s1 done1, y = .cont (s1,done1,up) ∧ (done1 = true → si.val ∈ pins s1) ∧
          log s1 = log s ∪ {n | fires obj r = some n} ∧ pins s1 = pins s ∪ {n | n = si.val ∧ fires obj r ≠ none}) ∨
        (¬r.r_offset.val < offset.val + 4 ∧ y = .done s) := by
      intro y body
      simp only [terminator_edges_loop.body,UScalar.lt_equiv,size,more,ite_true,SymbolEdge.read _ _ more,reads,bind_ok,plus4,wrap4,lift,wide,stop_] at body
      by_cases inside : r.r_offset.val < offset.val + 4
      · refine .inl ⟨inside,?_⟩
        obtain ⟨k,ikind,kind⟩ := kind_exact r
        obtain ⟨i,isym,sym⟩ := sym_exact r
        obtain ⟨e,found,is⟩ := edge_exact obj i sound.few (sound.row _) (sound.sections _)
        rw [sym] at is
        simp only [inside,ite_true,plus1,wrap1,ikind,isym,bind_ok,found] at body
        have quiet (h : fires obj r = none) : log s = log s ∪ {n | fires obj r = some n} ∧ pins s = pins s ∪ {n | n = si.val ∧ fires obj r ≠ none} := by
          simp [h]
        by_cases zero : k = 0#u32
        · have none_ : fires obj r = none := by
            have : kindOf r = 0 := by rw [← kind,zero]; rfl
            simp [fires,wanted,this]
          simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false] at body
          exact ⟨s,done_,(ok_injective body).symm,pinned,quiet none_⟩
        · have same : fires obj r = target obj (symbolOf r) := by
            have : kindOf r ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (kind.trans h))
            simp [fires,wanted,this]
          simp only [bne_iff_ne,ne_eq,zero,not_false_eq_true,ite_true] at body
          cases e with
          | none => exact ⟨s,done_,(ok_injective body).symm,pinned,quiet (by rw [same,← is]; rfl)⟩
          | some edge =>
            have here : fires obj r = some (Edge.raw edge) := by rw [same,← is]; rfl
            obtain ⟨s1,ref,body⟩ := ScanFrames.split body
            obtain ⟨s2,put,body⟩ := ScanFrames.split body
            have stays : log s1 = log s ∧ pins s1 = pins s := by
              split at ref
              · exact notes.referenced _ _ _ ref
              · rw [ok.injEq] at ref; rw [ref]; exact ⟨rfl,rfl⟩
            have grown := notes.edge _ _ _ put
            rw [stays.1,stays.2] at grown
            have set_ : {n | fires obj r = some n} = {Edge.raw edge} := by ext n; rw [here]; simp [eq_comm]
            have pins_ : {n | n = si.val ∧ fires obj r ≠ none} = {si.val} := by ext n; simp [here]
            cases done_ with
            | true =>
              simp only [ite_true] at body
              refine ⟨s2,true,(ok_injective body).symm,fun _ => by rw [grown.2]; exact pinned rfl,by rw [grown.1,set_,Set.union_singleton],?_⟩
              rw [grown.2,pins_,Set.union_singleton,Set.insert_eq_of_mem (pinned rfl)]
            | false =>
              simp only [Bool.false_eq_true,ite_false] at body
              obtain ⟨s3,pin,body⟩ := ScanFrames.split body
              have last := notes.pin _ _ _ pin
              rw [grown.1,grown.2,number] at last
              refine ⟨s3,true,(ok_injective body).symm,fun _ => by rw [last.2]; exact .inl rfl,by rw [last.1,set_,Set.union_singleton],?_⟩
              rw [last.2,pins_,Set.union_singleton]
      · simp only [inside,ite_false] at body
        exact .inr ⟨inside,(ok_injective body).symm⟩
    unfold terminator_edges_loop at run
    rcases ScanFrames.round run with ⟨x,body,rest⟩ | body
    · rcases step _ body with ⟨inside,s1,done1,eq,pinned1,edges,marks⟩ | ⟨_,eq⟩
      · obtain rfl := ControlFlow.cont.inj eq
        obtain ⟨edges',marks'⟩ := ih up done1 s1 s' (by omega) pinned1 rest
        rw [cut,ite_eq_left inside,edges',edges,marks',marks]
        constructor
        · ext n; simp [or_assoc]
        · ext n
          simp only [Set.mem_union,Set.mem_ofPred_eq,List.mem_cons,exists_eq_or_imp]
          tauto
      · cases eq
    · rcases step _ body with ⟨_,_,_,eq,_⟩ | ⟨outside,eq⟩
      · cases eq
      · obtain rfl := ControlFlow.done.inj eq
        rw [cut,ite_eq_right outside]
        simp

/-- The merge sections that hold the local symbols of these relocations. -/
def Merged (obj : bald_input_types.ObjectFile) (rs : List bald_elf_abi.Rela) : Set Nat :=
  {n | ∃ r ∈ rs, homeOf obj (symbolOf r) = some n ∧ ∃ c, obj.sec_class.val[n]? = some c ∧ bald_section_class.SectionClass.merge c = ok true}

private theorem merge_step {sink : Sink S} {log pins : S → Set Nat} (notes : Notes sink log pins) {obj : bald_input_types.ObjectFile}
    (sound : Sound obj) (r : bald_elf_abi.Rela) {s s' : S} (run : merge_edge sink obj r s = ok s') :
    log s ⊆ log s' ∧ log s' ⊆ log s ∪ Merged obj [r] ∧ pins s' = pins s := by
  have quiet : s = s' → log s ⊆ log s' ∧ log s' ⊆ log s ∪ Merged obj [r] ∧ pins s' = pins s := by
    rintro rfl; exact ⟨subset_rfl,Set.subset_union_left,rfl⟩
  have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  obtain ⟨i,isym,sym⟩ := sym_exact r
  unfold merge_edge at run
  simp only [isym,bind_ok,lift] at run
  split at run
  swap
  · exact quiet (ok_injective run)
  simp only [UScalar.lt_equiv,wide,show (Slice.len obj.symbols).val = obj.symbols.val.length by simp] at run
  split at run
  swap
  · exact quiet (ok_injective run)
  rename_i inside
  obtain ⟨o,found,is⟩ := home_exact obj (UScalar.cast .Usize i) (by rw [wide]; exact inside)
    (by simp only [wide]; exact sound.row _ _ (List.getElem?_eq_getElem inside))
  rw [wide,sym] at is
  simp only [found,bind_ok] at run
  cases o with
  | none => exact quiet (ok_injective run)
  | some n =>
    simp only [bald_input_types.SectionId.index,bind_ok] at run
    obtain ⟨c,class_,run⟩ := ScanFrames.split run
    obtain ⟨m,merge,run⟩ := ScanFrames.split run
    have class_ := ScanFrames.indexed class_
    rw [wide] at class_
    cases m with
    | false => exact quiet (ok_injective (by simpa using run))
    | true =>
      simp only [ite_true] at run
      obtain ⟨_,_,run⟩ := ScanFrames.split run
      obtain ⟨b,_,run⟩ := ScanFrames.split run
      cases b with
      | false => exact quiet (ok_injective (by simpa using run))
      | true =>
        simp only [ite_true] at run
        have made := Edge.local_made n (sound.sections (symbolOf r) n.val (by rw [← is]; rfl))
        rw [made,bind_ok] at run
        have grown := notes.edge _ _ _ run
        refine ⟨by rw [grown.1]; exact Set.subset_insert _ _,?_,grown.2⟩
        rw [grown.1]
        rintro x (rfl | old)
        · exact .inr ⟨r,by simp,is.symm,c,class_,merge⟩
        · exact .inl old

/-- `merge_edges` adds only edges to merge sections that a relocation names. -/
theorem merge_sound (row : Row R) {sink : Sink S} {log pins : S → Set Nat} (notes : Notes sink log pins)
    {obj : bald_input_types.ObjectFile} (sound : Sound obj) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs)
    {s s' : S} {maxima} (run : merge_edges row sink obj rows s = ok (maxima,s')) :
    log s ⊆ log s' ∧ log s' ⊆ log s ∪ Merged obj rs ∧ pins s' = pins s := by
  simp only [merge_edges,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,merge_edges_loop] at run
  suffices ∀ (xs : List R) (ys : List bald_elf_abi.Rela) (i : Nat) (s s' : S) (m m'), rows.val.drop i = xs → Rows row xs ys →
      loop (fun (x : core.slice.iter.Iter R × S × (Std.U32 × Std.U64)) => merge_edges_loop.body row sink obj obj.cache_record obj.e_machine
        obj.elf32 obj.big_endian obj.e_flags obj.origin obj.name_flags obj.section_features obj.common_storage obj.has_deplibs
        obj.attributes_section obj.first_global obj.relas obj.alloc_rela_count obj.copied_bytes obj.section_sizes obj.merge_bytes
        obj.versioned_globals obj.symbol_features obj.has_merge_symbol obj.may_have_link_order obj.unknown_alloc_type
        obj.nonalloc_relocations obj.decompressed x.1 x.2.1 x.2.2) (⟨rows,i⟩,s,m) = ok (m',s') →
      log s ⊆ log s' ∧ log s' ⊆ log s ∪ Merged obj ys ∧ pins s' = pins s from
    this rows.val rs 0 s s' (0#u32,0#u64) maxima rfl all run
  intro xs
  induction xs with
  | nil =>
    intro ys i s s' m m' here all run
    cases all
    rw [LoopRounds.last (by simp only [merge_edges_loop.body,LoopRounds.noItem rows i here,bind_ok,uncurry]; rfl)] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨subset_rfl,Set.subset_union_left,rfl⟩
  | cons x xs ih =>
    intro ys i s s' m m' here all run
    obtain ⟨next,rest,-⟩ := LoopRounds.item rows i x xs here
    cases all with
    | @cons _ r _ rs first others =>
      rcases ScanFrames.round run with ⟨y,body,go⟩ | body
      · simp only [merge_edges_loop.body,next,bind_ok,uncurry,first] at body
        obtain ⟨s1,step,body⟩ := ScanFrames.split body
        obtain ⟨m1,_,body⟩ := ScanFrames.split body
        obtain rfl := ControlFlow.cont.inj (ok_injective body)
        obtain ⟨a,b,c⟩ := merge_step notes sound r step
        obtain ⟨a',b',c'⟩ := ih rs (i+1) s1 s' m1 m' rest others go
        refine ⟨a.trans a',b'.trans ?_,c'.trans c⟩
        rintro n (old | ⟨q,mem,h⟩)
        · rcases b old with old | ⟨q,mem,h⟩
          · exact .inl old
          · obtain rfl := List.mem_singleton.mp mem
            exact .inr ⟨q,List.mem_cons_self,h⟩
        · exact .inr ⟨q,List.mem_cons_of_mem _ mem,h⟩
      · simp only [merge_edges_loop.body,next,bind_ok,uncurry,first] at body
        obtain ⟨s1,step,body⟩ := ScanFrames.split body
        obtain ⟨m1,_,body⟩ := ScanFrames.split body
        cases ok_injective body

#print axioms terminator_exact
#print axioms merge_sound
end FrameEdges
