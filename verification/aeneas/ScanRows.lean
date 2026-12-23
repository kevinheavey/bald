import EdgeFilter
import SymbolEdge
import LoopRounds

/-! GC's scan of one relocation table notes the edge of each relocation, and no other. -/
open Aeneas Aeneas.Std Result bald_gc_closure bald_gc_section_scan
open GcEdgeWord SymbolEdge EdgeFilterProofs
namespace ScanRows
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S : Type}

/-- The symbol and the type of a relocation. -/
def symbolOf (r : bald_elf_abi.Rela) : Nat := r.r_info.val / 2^32
def kindOf (r : bald_elf_abi.Rela) : Nat := r.r_info.val % 2^32

/-- The edge that a relocation needs. An unloaded section can have relocations of type 0. -/
def wanted (obj : bald_input_types.ObjectFile) (note : Bool) (r : bald_elf_abi.Rela) : Option Nat :=
  if note = true ∧ kindOf r = 0 then none else target obj (symbolOf r)

/-- What parsing has checked about an object. -/
structure Sound (obj : bald_input_types.ObjectFile) : Prop where
  few : obj.symbols.val.length ≤ 2^31
  row : ∀ i s, obj.symbols.val[i]? = some s → s.st_shndx.val = 0xffff → i < obj.shndx_ext.val.length
  sections : ∀ i, ∀ n ∈ homeOf obj i, n < 2^31

/-- Where a sink keeps its edges. A sink that runs out of memory gives no result. -/
structure Keeps (sink : Sink S) (log : S → Set Nat) : Prop where
  edge : ∀ s e s', sink.edge s e = ok s' → log s' = insert (Edge.raw e) (log s)
  referenced : ∀ s i s', sink.referenced s i = ok s' → log s' = log s

private theorem split {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem half (v : Std.U64) (small : v.val < 2^32) :
    ∃ x : Std.U32, core.convert.num.TryFromU32U64.try_from v = ok (.Ok x) ∧ x.val = v.val := by
  obtain ⟨r,run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  obtain ⟨x,rfl,is⟩ := fits (by scalar_tac)
  exact ⟨x,run,is⟩

theorem sym_exact (r : bald_elf_abi.Rela) : ∃ s, bald_elf_abi.Rela.sym r = ok s ∧ s.val = symbolOf r := by
  have wide : r.r_info.val < 2^64 := r.r_info.hBounds
  have high : (⟨r.r_info.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨x,run,is⟩ := half _ (by rw [high]; omega)
  refine ⟨x,?_,is.trans high⟩
  simp only [bald_elf_abi.Rela.sym,Straight.shr _ _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < UScalarTy.U64.numBits by decide),
    lift,bind_ok,Straight.shrU64 _ _ (show 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 by decide),run,core.result.Result.expect]

theorem kind_exact (r : bald_elf_abi.Rela) : ∃ k, bald_elf_abi.Rela.rtype r = ok k ∧ k.val = kindOf r := by
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨x,run,is⟩ := half _ (by rw [low]; omega)
  refine ⟨x,?_,is.trans low⟩
  simp only [bald_elf_abi.Rela.rtype,lift,bind_ok,run,core.result.Result.expect]

/-- The filter knows only edges that the sink has. -/
def Known (log : S → Set Nat) (f : EdgeFilter) (s : S) : Prop := ∃ seen, Holds seen f ∧ ∀ e ∈ seen, Edge.raw e ∈ log s

theorem row_exact {sink : Sink S} {log : S → Set Nat} (keeps : Keeps sink log) {obj : bald_input_types.ObjectFile} (sound : Sound obj)
    (r : bald_elf_abi.Rela) (note : Bool) {f f' : EdgeFilter} {s s' : S} (known : Known log f s)
    (run : scan_row sink obj r note f s = ok (f',s')) :
    Known log f' s' ∧ log s' = log s ∪ {n | wanted obj note r = some n} := by
  obtain ⟨seen,holds,sub⟩ := known
  obtain ⟨i,isym,sym⟩ := sym_exact r
  obtain ⟨k,ikind,kind⟩ := kind_exact r
  obtain ⟨e,found,is⟩ := edge_exact obj i sound.few (sound.row _) (sound.sections _)
  rw [sym] at is
  have nothing (h : wanted obj note r = none) : log s = log s ∪ {n | wanted obj note r = some n} := by simp [h]
  have plain (same : wanted obj note r = target obj (symbolOf r))
      (run : (match (generalizing := false) e with
        | none => ok (f,s)
        | some edge => do
          let (b,filter1) ← EdgeFilter.insert f edge
          if b = true then do
            let i0 ← lift (UScalar.cast .Usize i)
            let sink1 ← if i0 >= obj.first_global then do
              let i1 ← lift (UScalar.cast .Usize i)
              sink.referenced s i1
              else ok s
            let sink2 ← sink.edge sink1 edge
            ok (filter1,sink2)
          else ok (filter1,s)) = ok (f',s')) :
      Known log f' s' ∧ log s' = log s ∪ {n | wanted obj note r = some n} := by
    cases e with
    | none =>
      simp only [ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨⟨seen,holds,sub⟩,nothing (by rw [same,← is]; rfl)⟩
    | some edge =>
      have here : {n | wanted obj note r = some n} = {Edge.raw edge} := by
        ext n; rw [same,← is]; simp [eq_comm]
      obtain ⟨new,f1,ins,holds1,old⟩ := keeps_edges f seen holds edge
      simp only [ins,bind_ok,uncurry] at run
      cases new with
      | false =>
        simp only [Bool.false_eq_true,ite_false,ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        have there := sub _ (old rfl)
        refine ⟨⟨_,holds1,?_⟩,?_⟩
        · rintro x (rfl | h)
          · exact there
          · exact sub x h
        · rw [here,Set.union_singleton,Set.insert_eq_of_mem there]
      | true =>
        simp only [ite_true,lift,bind_ok] at run
        obtain ⟨s1,ref,run⟩ := split run
        obtain ⟨s2,put,run⟩ := split run
        simp only [ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        have stays : log s1 = log s := by
          split at ref
          · exact keeps.referenced _ _ _ ref
          · rw [ok.injEq] at ref; rw [ref]
        have grown := keeps.edge _ _ _ put
        rw [stays] at grown
        refine ⟨⟨_,holds1,?_⟩,by rw [here,Set.union_singleton,grown]⟩
        rintro x (rfl | h)
        · rw [grown]; exact .inl rfl
        · rw [grown]; exact .inr (sub x h)
  unfold scan_row at run
  cases note with
  | false =>
    simp only [Bool.false_eq_true,ite_false,isym,bind_ok,found] at run
    exact plain (by simp [wanted]) run
  | true =>
    simp only [ite_true,ikind,isym,bind_ok,found] at run
    by_cases zero : k = 0#u32
    · have none_ : kindOf r = 0 := by rw [← kind,zero]; rfl
      simp only [zero,ite_true,ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨⟨seen,holds,sub⟩,nothing (by simp [wanted,none_])⟩
    · simp only [zero,ite_false] at run
      have some_ : kindOf r ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (kind.trans h))
      exact plain (by simp [wanted,some_]) run

private abbrev State (α S : Type) := core.slice.iter.Iter α × S × EdgeFilter × (Std.U32 × Std.U64)

private theorem walk {α : Type} {sink : Sink S} {log : S → Set Nat} (keeps : Keeps sink log) {obj : bald_input_types.ObjectFile}
    (sound : Sound obj) (note : Bool) (rows : Slice α) (read : α → bald_elf_abi.Rela → Prop)
    (body : State α S → Result (ControlFlow (State α S) ((Std.U32 × Std.U64) × S)))
    (finish : ∀ it it' s f m, core.slice.iter.IteratorSliceIter.next it = ok (none,it') → body (it,s,f,m) = ok (.done (m,s)))
    (step : ∀ it it' x s f m y, core.slice.iter.IteratorSliceIter.next it = ok (some x,it') → body (it,s,f,m) = ok y →
      ∃ r s' f' m', read x r ∧ scan_row sink obj r note f s = ok (f',s') ∧ y = .cont (it',s',f',m')) :
    ∀ (xs : List α) (i : Nat) (s s' : S) (f : EdgeFilter) (m m'), rows.val.drop i = xs → Known log f s →
      loop body (⟨rows,i⟩,s,f,m) = ok (m',s') →
      ∃ rs, List.Forall₂ read xs rs ∧ log s' = log s ∪ {n | ∃ r ∈ rs, wanted obj note r = some n}
  | [],i,s,s',f,m,m',here,_,run => by
    rw [LoopRounds.last (finish _ _ s f m (LoopRounds.noItem rows i here)),ok.injEq,Prod.mk.injEq] at run
    exact ⟨[],.nil,by rw [← run.2]; simp⟩
  | x::xs,i,s,s',f,m,m',here,known,run => by
    obtain ⟨next,rest,-⟩ := LoopRounds.item rows i x xs here
    cases first : body (⟨rows,i⟩,s,f,m) with
    | vis e k => rw [loop.eq_1,first] at run; simp at run
    | div => rw [loop.eq_1,first] at run; simp at run
    | ret y =>
      obtain ⟨r,s1,f1,m1,reads,row,rfl⟩ := step _ _ x s f m y next first
      rw [LoopRounds.more first] at run
      obtain ⟨known1,noted⟩ := row_exact keeps sound r note known row
      obtain ⟨rs,all,is⟩ := walk keeps sound note rows read body finish step xs (i+1) s1 s' f1 m1 m' rest known1 run
      refine ⟨r::rs,.cons reads all,?_⟩
      rw [is,noted]
      ext n
      simp [or_assoc]

/-- The relocations of a table. -/
def Rows : bald_reloc_records.Relocations → List bald_elf_abi.Rela → Prop
  | .Full rows,rs => rs = rows.val
  | .Compact rows,rs => List.Forall₂ (fun row r => bald_reloc_records.CompactRela.decode row = ok r) rows.val rs

theorem rows_exact {sink : Sink S} {log : S → Set Nat} (keeps : Keeps sink log) {obj : bald_input_types.ObjectFile} (sound : Sound obj)
    (relas : bald_reloc_records.Relocations) (note : Bool) {s s' : S} {maxima}
    (run : scan_rows sink obj relas note s = ok (maxima,s')) :
    ∃ rs, Rows relas rs ∧ log s' = log s ∪ {n | ∃ r ∈ rs, wanted obj note r = some n} := by
  obtain ⟨n,-,run⟩ := split run
  obtain ⟨f,made,fresh⟩ := starts_empty n
  rw [made,bind_ok] at run
  have known : Known log f s := ⟨∅,fresh,by simp⟩
  cases relas with
  | Full rows =>
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,scan_rows_loop0] at run
    obtain ⟨rs,all,is⟩ := walk keeps sound note rows (· = ·) _ (by
      intro it it' s f m h
      simp only [scan_rows_loop0.body,scan_rows_loop1.body,h,bind_ok,uncurry]) (by
      intro it it' x s f m y h step
      simp only [scan_rows_loop0.body,scan_rows_loop1.body,h,bind_ok,uncurry] at step
      obtain ⟨⟨f1,s1⟩,row,step⟩ := split step
      obtain ⟨m1,-,step⟩ := split step
      exact ⟨x,s1,f1,m1,rfl,row,(ok_injective step).symm⟩) _ 0 s s' f (0#u32,0#u64) maxima rfl known run
    exact ⟨rs,(List.forall₂_eq_eq_eq ▸ all : rows.val = rs).symm,is⟩
  | Compact rows =>
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,scan_rows_loop1] at run
    obtain ⟨rs,all,is⟩ := walk keeps sound note rows (fun row r => bald_reloc_records.CompactRela.decode row = ok r) _ (by
      intro it it' s f m h
      simp only [scan_rows_loop0.body,scan_rows_loop1.body,h,bind_ok,uncurry]) (by
      intro it it' x s f m y h step
      simp only [scan_rows_loop0.body,scan_rows_loop1.body,h,bind_ok,uncurry] at step
      obtain ⟨r,reads,step⟩ := split step
      obtain ⟨⟨f1,s1⟩,row,step⟩ := split step
      obtain ⟨m1,-,step⟩ := split step
      exact ⟨r,s1,f1,m1,reads,row,(ok_injective step).symm⟩) _ 0 s s' f (0#u32,0#u64) maxima rfl known run
    exact ⟨rs,all,is⟩

#print axioms row_exact
#print axioms rows_exact
end ScanRows
