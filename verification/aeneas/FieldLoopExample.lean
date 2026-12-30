import FieldLoop
import LoopTurns
import FastStore

/-! A section at 0x1000 with four relocations: two addresses that the loop writes itself, one that its caller writes, and one that needs no base
relocation. The first two are for the same symbol, so the loop asks its caller only once. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_fast_reloc
open PeBytes (raw)
open LoopTurns FieldLoop
namespace FieldLoopExample
set_option linter.unusedSimpArgs false

abbrev Moves := alloc.vec.Vec (Std.U64 × Std.U16)

/-- The base relocation that the caller adds. -/
def adds (r : bald_coff_types.Reloc) (site : Std.U64) (moves : Moves) : Result Moves :=
  if r.rtype = 1#u16 then moves.push (site,10#u16) else if r.rtype = 2#u16 then moves.push (site,3#u16) else ok moves

/-- It numbers relocations by their type, and has a short form for type 1. -/
def caller : fields.Steps Unit Unit Unit where
  find _ _ r := ok (.Ok (UScalar.cast .Usize r.rtype),())
  short _ _ a := ok (if a.val = 1 then .Address64 0x402000#u64 else .No)
  apply _ _ file _ r site _ moves := do
    let moves ← adds r site moves
    ok (.Ok (),(),file,moves)
  overflow := ok ()

def want (r : bald_coff_types.Reloc) (site : Std.U64) : List (Std.U64 × Std.U16) :=
  if r.rtype = 1#u16 then [(site,10#u16)] else if r.rtype = 2#u16 then [(site,3#u16)] else []

def Ready (_ : Unit) (r : bald_coff_types.Reloc) (a : Std.Usize) : Prop := a.val = r.rtype.val

def relocs : List bald_coff_types.Reloc := [⟨0#u32,(5#u32 : Std.U32),1#u16⟩,⟨8#u32,(5#u32 : Std.U32),1#u16⟩,⟨16#u32,(5#u32 : Std.U32),2#u16⟩,⟨20#u32,(6#u32 : Std.U32),4#u16⟩]
def file : Slice Std.U8 := .from (List.replicate 28 0#u8) (by simp; scalar_tac)

theorem wide (r : Std.U16) : (UScalar.cast .Usize r).val = r.val := by simp

theorem number_runs (last : Option ((Std.U32 × Std.U16) × Std.Usize)) (r : bald_coff_types.Reloc) :
    ∃ a last', fields.number caller () () last r = ok (.Ok a,(),last') := by
  unfold fields.number
  cases last with
  | none => exact ⟨_,_,by simp [bald_coff_types.SymbolId.get,caller,core.result.Result.Insts.CoreOpsTry.branch]; exact ⟨rfl,rfl⟩⟩
  | some p =>
    obtain ⟨⟨x,y⟩,a⟩ := p
    obtain ⟨b,equal⟩ : ∃ b, core.tuple.PartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqU16 (x,y) (r.symbol,r.rtype) = ok b := by
      unfold core.tuple.PartialEqPair.eq
      by_cases h : x = r.symbol
      · exact ⟨decide (y = r.rtype),by simp [liftFun2,core.cmp.impls.PartialEqU32.eq,core.cmp.impls.PartialEqU16.eq,h]⟩
      · exact ⟨false,by simp [liftFun2,core.cmp.impls.PartialEqU32.eq,h]⟩
    cases b with
    | true => exact ⟨_,_,by simp [bald_coff_types.SymbolId.get,equal]; exact ⟨rfl,rfl⟩⟩
    | false => exact ⟨_,_,by simp [bald_coff_types.SymbolId.get,equal,caller,core.result.Result.Insts.CoreOpsTry.branch]; exact ⟨rfl,rfl⟩⟩

theorem adds_runs {r : bald_coff_types.Reloc} {site : Std.U64} {moves : Moves} (room : moves.val.length < Std.Usize.max) :
    ∃ out, adds r site moves = ok out ∧ out.val.length ≤ moves.val.length+1 := by
  unfold adds
  split
  · obtain ⟨w,push,are⟩ := push_runs moves (site,10#u16) room
    exact ⟨w,push,by rw [are]; simp⟩
  · split
    · obtain ⟨w,push,are⟩ := push_runs moves (site,3#u16) room
      exact ⟨w,push,by rw [are]; simp⟩
    · exact ⟨moves,rfl,by omega⟩

/-- Its list is right for every type, also where it has a short form. -/
theorem adds_want {r : bald_coff_types.Reloc} {site : Std.U64} {moves out : Moves} (run : adds r site moves = ok out) : out.val = moves.val ++ want r site := by
  unfold adds at run
  unfold want
  split at run
  · rename_i h; rw [ite_eq_left h]; exact pushed run
  · rename_i h
    rw [ite_eq_right h]
    split at run
    · rename_i h; rw [ite_eq_left h]; exact pushed run
    · rename_i h; rw [ite_eq_right h]; cases LoopTurns.ok_inj run; simp

theorem address_runs {file : Slice Std.U8} {k : Std.Usize} {site a : Std.U64} {moves : Moves} (here : k.val+8 ≤ file.val.length) (room : moves.val.length < Std.Usize.max) :
    ∃ out moves', apply_fast (.Address64 a) file k site moves = ok (true,out,moves') ∧ out.val.length = file.val.length ∧ moves'.val.length = moves.val.length+1 := by
  have read := FastStore.read64 file k
  rw [ite_eq_left here] at read
  obtain ⟨v,read,_⟩ := read
  obtain ⟨out,put,are⟩ := FastStore.put64 file k (core.num.U64.wrapping_add v a) here
  obtain ⟨w,push,len⟩ := push_runs moves (site,bald_pe_write_plan.IMAGE_REL_BASED_DIR64) room
  refine ⟨out,w,?_,?_,by rw [len]; simp⟩
  · unfold apply_fast
    simp [read,lift,put,push]
  · have := congrArg List.length are
    rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length]; simpa using here),PeBytes.raw_length] at this

theorem loop_runs (rs : List bald_coff_types.Reloc) : ∀ (n : Std.Usize) (last) (file : Slice Std.U8) (moves : Moves),
    (∀ r ∈ rs, r.virtual_address.val+8 ≤ file.val.length) → n.val+rs.length ≤ Std.Usize.max → moves.val.length+rs.length ≤ Std.Usize.max →
      ∃ file' moves', fields.apply_fields_loop caller over ⟨rs,n⟩ () () file 0x1000#u64 moves last = ok (.Ok (),(),file',moves') := by
  induction rs with
  | nil => exact fun n last file moves _ _ _ => ⟨file,moves,loop_done (by simp [fields.apply_fields_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,over])⟩
  | cons r rs ih =>
    intro n last file moves here few room
    simp only [List.length_cons] at few room
    have space := here r (.head _)
    have cap : file.val.length ≤ Std.Usize.max := file.property
    obtain ⟨m,plus,_,ism⟩ := Straight.plusSize n 1#usize (by change n.val+1 ≤ _; omega)
    have ism : m.val = n.val+1 := ism
    obtain ⟨a,last',number⟩ := number_runs last r
    have isk : (UScalar.cast .Usize r.virtual_address).val = r.virtual_address.val := by simp
    obtain ⟨site,sum⟩ : ∃ site, Std.U64.checked_add 0x1000#u64 (core.convert.num.FromU64U32.from r.virtual_address) = some site := by
      have spec := Std.U64.checked_add_bv_spec 0x1000#u64 (core.convert.num.FromU64U32.from r.virtual_address)
      cases h : Std.U64.checked_add 0x1000#u64 (core.convert.num.FromU64U32.from r.virtual_address) with
      | none => rw [h] at spec; exact absurd spec (by simp; scalar_tac)
      | some site => exact ⟨site,rfl⟩
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next over ⟨r::rs,n⟩ = ok (some (n,r),⟨rs,m⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,over,plus]
    obtain ⟨file1,moves1,step,len,grow⟩ : ∃ file1 moves1, fields.apply_fields_loop.body caller over () 0x1000#u64 ⟨r::rs,n⟩ () file moves last =
        ok (.cont (⟨rs,m⟩,(),file1,moves1,last')) ∧ file1.val.length = file.val.length ∧ moves1.val.length ≤ moves.val.length+1 := by
      unfold fields.apply_fields_loop.body
      by_cases one : a.val = 1
      · obtain ⟨out,moves1,fast,len,grow⟩ := address_runs (file := file) (k := UScalar.cast .Usize r.virtual_address) (site := site) (a := 0x402000#u64) (moves := moves)
          (by omega) (by omega)
        have short : caller.short () () a = ok (.Address64 0x402000#u64) := by change ok (if a.val = 1 then _ else _) = _; rw [ite_eq_left one]
        exact ⟨out,moves1,by simp [next,number,core.result.Result.Insts.CoreOpsTry.branch,lift,sum,short,fast],len,by omega⟩
      · obtain ⟨moves1,added,grow⟩ := adds_runs (r := r) (site := site) (moves := moves) (by omega)
        have short : caller.short () () a = ok .No := by change ok (if a.val = 1 then _ else _) = _; rw [ite_eq_right one]
        have did : caller.apply () () file n r site a moves = ok (.Ok (),(),file,moves1) := by
          change Std.bind (adds r site moves) _ = _
          rw [added]; exact bind_ok _ _
        exact ⟨file,moves1,by simp [next,number,core.result.Result.Insts.CoreOpsTry.branch,lift,sum,short,apply_fast,did],rfl,grow⟩
    obtain ⟨file',moves',rest⟩ := ih m last' file1 moves1 (fun q mem => by rw [len]; exact here q (.tail _ mem)) (by omega) (by omega)
    exact ⟨file',moves',(loop_cont step).trans rest⟩

theorem listed {T : Type} : ∀ l : List T, IteratorStream.Reads (over (T := T)).next l l
  | [] => .nil (j := []) rfl
  | _::l => .cons rfl (listed l)

/-- **The list has the three places that need a base relocation, each with its type.** -/
theorem three_listed : ∃ file' moves, fields.apply_fields caller over () () file relocs 0x1000#u64 (alloc.vec.Vec.new _) = ok (.Ok (),(),file',moves) ∧
    ∀ e, e ∈ sites moves ↔ e ∈ [(0x1000,10),(0x1008,10),(0x1010,3)] := by
  obtain ⟨file',moves,run⟩ := loop_runs relocs 0#usize none file (alloc.vec.Vec.new _) (by
    intro r mem
    simp only [relocs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [file]) (by simp [relocs]; scalar_tac) (by simp [relocs]; scalar_tac)
  have run : fields.apply_fields caller over () () file relocs 0x1000#u64 (alloc.vec.Vec.new _) = ok (.Ok (),(),file',moves) := by
    unfold fields.apply_fields
    exact (bind_ok _ _).trans run
  have counts : ∀ i : List bald_coff_types.Reloc, (over (T := bald_coff_types.Reloc)).enumerate i = ok ⟨i,0#usize⟩ := fun _ => rfl
  obtain ⟨more,are,which⟩ := fields_moves (good := fun _ => True) (ready := Ready) (want := want) caller () over counts
    (by
      intro s r s' a _ found
      cases LoopTurns.ok_inj found
      exact ⟨trivial,wide _⟩)
    (fun _ r r' a _ kind h => by unfold Ready at *; rw [kind]; exact h)
    (by
      intro s r a f _ is short no site
      have short := LoopTurns.ok_inj short
      by_cases one : a.val = 1
      · rw [ite_eq_left one] at short
        subst short
        have : r.rtype = 1#u16 := UScalar.eq_of_val_eq (by unfold Ready at is; rw [← is,one]; rfl)
        simp [moved,want,this]
      · rw [ite_eq_right one] at short
        exact absurd short.symm no)
    (by
      intro s r s' a n site file moves file' moves' _ is run
      obtain ⟨w,added,run⟩ := LoopTurns.bound (show Std.bind (adds r site moves) _ = _ from run)
      cases LoopTurns.ok_inj run
      exact ⟨trivial,fun _ _ h => h,adds_want added⟩)
    (listed relocs) trivial run
  refine ⟨file',moves,run,fun e => ?_⟩
  have are : moves.val = more := by simpa using are
  unfold sites
  rw [are,List.mem_map]
  constructor
  · rintro ⟨m,mem,rfl⟩
    obtain ⟨r,here,site,at_,wanted⟩ := (which m).mp mem
    simp only [relocs,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl <;> simp [want] at wanted <;> subst wanted <;> simp at at_ ⊢ <;> simp [at_]
  · intro mem
    have of (r : bald_coff_types.Reloc) (site : Std.U64) (kind : Std.U16) (here : r ∈ relocs) (at_ : site.val = 0x1000+r.virtual_address.val)
        (wanted : (site,kind) ∈ want r site) : ∃ m ∈ more, (m.1.val,m.2.val) = (site.val,kind.val) := ⟨_,(which _).mpr ⟨r,here,site,at_,wanted⟩,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact of ⟨0#u32,(5#u32 : Std.U32),1#u16⟩ 0x1000#u64 10#u16 (by simp [relocs]) (by simp) (by simp [want])
    · exact of ⟨8#u32,(5#u32 : Std.U32),1#u16⟩ 0x1008#u64 10#u16 (by simp [relocs]) (by simp) (by simp [want])
    · exact of ⟨16#u32,(5#u32 : Std.U32),2#u16⟩ 0x1010#u64 3#u16 (by simp [relocs]) (by simp) (by simp [want])

#print axioms three_listed
end FieldLoopExample
