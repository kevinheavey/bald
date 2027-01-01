import ScanFrames

/-! The edges of an .eh_frame section that do not depend on a function: those of its zero terminator. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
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
def fires (obj : bald_input_types.ObjectFile) (r : bald_elf_abi.Rela) : Option Nat :=
  if kindOf r = 0 then none else wanted obj r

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
        obj.name_flags obj.section_features obj.common_storage obj.has_deplibs obj.attributes_section obj.first_global obj.local_frames obj.relas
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
        obj.name_flags obj.section_features obj.common_storage obj.has_deplibs obj.attributes_section obj.first_global obj.local_frames obj.relas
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

#print axioms terminator_exact
end FrameEdges
