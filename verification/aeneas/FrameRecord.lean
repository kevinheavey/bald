import CieSymbols
import QuietScan

/-! What GC's scan notes for one record of .eh_frame. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows ScanFrames CieSymbols QuietScan
namespace FrameRecord
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S R : Type}

/-- The symbols of the file among the relocations in this range. -/
def own (count : Nat) (rs : List bald_elf_abi.Rela) (start stop : Nat) : List Nat := (symbols rs start stop).filter (· < count)

/-- A CIE hands its symbols to the table. -/
private theorem cie_exact (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words)
    (obj : bald_input_types.ObjectFile) (first : Std.Usize) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs)
    (stop offset : Std.Usize) :
    ∀ (n : Nat) (index : Std.Usize) (p p' : Personalities) (g : Groups) (s s' : S), stop.val - index.val = n → Holds p g →
      (∀ c ∈ g, c.1 ≤ offset.val) → p.symbols.val.length + (stop.val - index.val) < 2^32 →
      scan_cie_loop row sink obj first rows stop offset p s index = ok (p',s') →
      ∃ g', Holds p' g' ∧ (∀ c ∈ g', c.1 ≤ offset.val) ∧ words s' = words s ∧
        p'.symbols.val.length ≤ p.symbols.val.length + (stop.val - index.val) ∧
        ∀ m, find g' m = if m = offset.val then find g m ++ own obj.symbols.val.length rs index.val stop.val else find g m
  | n,index,p,p',g,s,s',left,holds,later,few,run => by
    unfold scan_cie_loop at run
    have limit : stop.val ≤ Std.Usize.max := by scalar_tac
    have size : (Slice.len obj.symbols).val = obj.symbols.val.length := by simp
    by_cases more : index.val < stop.val
    · obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
      rcases ScanFrames.round run with ⟨⟨p2,s2,i2⟩,body,rest⟩ | body
      all_goals
        simp only [scan_cie_loop.body,UScalar.lt_equiv,more,ite_true] at body
        obtain ⟨x,here,body⟩ := ScanFrames.split body
        obtain ⟨r,reads,body⟩ := ScanFrames.split body
        obtain ⟨r',at_,reads'⟩ := row_at row all (ScanFrames.indexed here)
        rw [reads] at reads'
        obtain rfl := ok_injective reads'
        obtain ⟨k,sym,is⟩ := sym_exact r
        have wide : (UScalar.cast .Usize k : Std.Usize).val = symbolOf r := by rw [← is]; simp
        rw [sym,bind_ok] at body
        simp only [lift,bind_ok,size,wide] at body
        obtain ⟨⟨p1,s1⟩,noted,body⟩ := ScanFrames.split body
        simp only [uncurry,plus,wrap,lift,bind_ok] at body
      · obtain ⟨rfl,both⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
        have step : ∃ g1, Holds p1 g1 ∧ (∀ c ∈ g1, c.1 ≤ offset.val) ∧ words s1 = words s ∧
            p1.symbols.val.length ≤ p.symbols.val.length + 1 ∧ ∀ m, find g1 m = if m = offset.val then
              find g m ++ (if symbolOf r < obj.symbols.val.length then [symbolOf r] else []) else find g m := by
          by_cases known : symbolOf r < obj.symbols.val.length
          · simp only [known,ite_true] at noted ⊢
            obtain ⟨t1,ref,noted⟩ := ScanFrames.split noted
            obtain ⟨p3,add,noted⟩ := ScanFrames.split noted
            obtain ⟨t2,person,noted⟩ := ScanFrames.split noted
            simp only [ok.injEq,Prod.mk.injEq] at noted
            obtain ⟨rfl,rfl⟩ := noted
            obtain ⟨g1,holds1,later1,finds⟩ := add_exact holds offset k later (by omega) add
            refine ⟨g1,holds1,later1,?_,(add_length add).le,fun m => by rw [finds,is]⟩
            rw [stream.personality _ _ _ person]
            split at ref
            · exact stream.referenced _ _ _ ref
            · rw [ok_injective ref]
          · simp only [known,ite_false,ok.injEq,Prod.mk.injEq] at noted ⊢
            obtain ⟨rfl,rfl⟩ := noted
            exact ⟨g,holds,later,rfl,by omega,fun m => by simp⟩
        obtain ⟨g1,holds1,later1,words1,length1,finds1⟩ := step
        obtain ⟨g2,holds2,later2,words2,length2,finds2⟩ := cie_exact row stream obj first rows rs all stop offset (n-1) up p1 p' g1 s1 s'
          (by omega) holds1 later1 (by omega) (by unfold scan_cie_loop; exact rest)
        refine ⟨g2,holds2,later2,words2.trans words1,by omega,fun m => ?_⟩
        rw [finds2,finds1,value,own,own,symbols_next at_ more]
        by_cases same : m = offset.val
        · by_cases known : symbolOf r < obj.symbols.val.length <;> simp [same,known]
        · simp [same]
      · cases ok_injective body
    · have body : scan_cie_loop.body row sink obj first rows stop offset p s index = ok (.done (p,s)) := by
        simp only [scan_cie_loop.body,UScalar.lt_equiv,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      simp only [ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨g,holds,later,rfl,by omega,fun m => by simp [own,symbols,show stop.val - index.val = 0 by omega]⟩
  termination_by n => n
  decreasing_by omega

/-- The relocations from `start` on up to `stop` are those below `limit` that come next. -/
structure Next (rs : List bald_elf_abi.Rela) (start stop limit : Nat) : Prop where
  order : start ≤ stop
  inside : stop ≤ rs.length
  below : ∀ j r, start ≤ j → j < stop → rs[j]? = some r → r.r_offset.val < limit
  above : ∀ r, rs[stop]? = some r → limit ≤ r.r_offset.val

/-- The offset of the CIE that an FDE names. -/
def owner (record : bald_eh_frame_read.Record) : Option Nat :=
  if record.id.val ≤ record.id_offset.val then some (record.id_offset.val - record.id.val) else none

/-- Where the scan starts to look for the relocations of a record. In an FDE that is the address of its function, since
SH's assembler can put a marker in front of it. -/
def fields (record : bald_eh_frame_read.Record) : Nat :=
  if record.id.val = 0 then record.offset.val else record.id_offset.val + 4

/-- What an FDE adds to the words. -/
def words_ (firstGlobal : Nat) (rs : List bald_elf_abi.Rela) (start stop : Nat) (personality : List Nat) : List Nat :=
  match rs[start]? with
  | some r =>
    if start < stop then
      if stop = start + 1 ∧ personality.length = 0 ∧ symbolOf r < firstGlobal then []
      else symbolOf r :: (stop - start - 1 + personality.length) :: symbols rs (start+1) stop ++ personality
    else []
  | none => []

private theorem of_exact {p : Personalities} {g : Groups} (holds : Holds p g) (record : bald_eh_frame_read.Record) {a b : Std.Usize}
    (run : Personalities.of p record = ok (a,b)) : a.val ≤ b.val ∧ b.val ≤ p.symbols.val.length ∧
      ((p.symbols.val.drop a.val).take (b.val - a.val)).map (·.val) = ((owner record).map (find g)).getD [] := by
  unfold Personalities.of at run
  have wide : (UScalar.cast .U64 record.id_offset : Std.U64).val = record.id_offset.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (record.id_offset.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by
      change System.Platform.numBits ≤ 64; have := System.Platform.numBits_eq; omega)))
  simp only [bald_eh_frame_read.Record.impl.id_offset,bald_eh_frame_read.Record.impl.id,bind_ok,lift] at run
  have spec := U64.checked_sub_bv_spec (UScalar.cast .U64 record.id_offset) record.id
  cases found : U64.checked_sub (UScalar.cast .U64 record.id_offset) record.id with
  | none =>
    rw [found] at spec run
    simp only [wide] at spec
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨le_rfl,Nat.zero_le _,?_⟩
    rw [owner,ite_eq_right (by omega)]
    simp
  | some cie =>
    rw [found] at spec run
    simp only [wide] at spec
    dsimp only at run
    have narrow : (UScalar.cast .Usize cie : Std.Usize).val = record.id_offset.val - record.id.val := by
      rw [UScalar.cast_val_eq]
      have top := record.id_offset.hBounds
      refine (Nat.mod_eq_of_lt ?_).trans (by omega)
      omega
    obtain ⟨le,top,is⟩ := range_exact holds _ run
    refine ⟨le,top,?_⟩
    rw [is,narrow,owner,ite_eq_left (by omega)]
    rfl

theorem record_exact (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words) (obj : bald_input_types.ObjectFile)
    (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (few : rows.val.length < 2^31)
    (record : bald_eh_frame_read.Record) (fits : record.offset.val + record.bytes.val.length ≤ Std.Usize.max ∧ record.id_offset.val + 4 ≤ Std.Usize.max)
    {cursor cursor' : Std.Usize} {p p' : Personalities} {g : Groups} {s s' : S} (holds : Holds p g)
    (later : ∀ c ∈ g, c.1 ≤ record.offset.val) (room : p.symbols.val.length ≤ cursor.val) (inside : cursor.val ≤ rows.val.length)
    (run : scan_record row sink obj record rows cursor p s = ok (cursor',p',s')) :
    ∃ start g', Next rs cursor.val start (fields record) ∧ Next rs start cursor'.val (record.offset.val + record.bytes.val.length) ∧
      Holds p' g' ∧ (∀ c ∈ g', c.1 ≤ record.offset.val) ∧ p'.symbols.val.length ≤ cursor'.val ∧
      if record.id.val = 0 then words s' = words s ∧ ∀ m, find g' m =
        if m = record.offset.val then find g m ++ own obj.symbols.val.length rs start cursor'.val else find g m
      else g' = g ∧ words s' = words s ++ words_ obj.first_global.val rs start cursor'.val (((owner record).map (find g)).getD []) := by
  have length : rs.length = rows.val.length := all.length_eq.symm
  unfold scan_record at run
  obtain ⟨b,isFde,run⟩ := ScanFrames.split run
  obtain ⟨f,from_,run⟩ := ScanFrames.split run
  simp only [bald_eh_frame_read.Record.impl.offset,bind_ok] at run from_
  have at_f : f.val = fields record := by
    obtain ⟨z,add,wadd,is⟩ := Straight.plusSize record.id_offset 4#usize (by simpa using fits.2)
    simp only [bald_eh_frame_read.Record.is_fde,ok.injEq] at isFde
    unfold fields
    by_cases cie : record.id.val = 0
    · have zero : record.id = 0#u64 := UScalar.eq_of_val_eq cie
      rw [← isFde,zero] at from_
      simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,ok.injEq] at from_
      rw [ite_eq_left cie,from_]
    · have other : ¬record.id = 0#u64 := fun h => cie (by rw [h]; rfl)
      rw [← isFde] at from_
      simp only [bne_iff_ne,ne_eq,other,not_false_eq_true,ite_true,bald_eh_frame_read.Record.impl.id_offset,bind_ok,add,wadd,lift,
        ok.injEq] at from_
      rw [ite_eq_right cie,← from_,is]
      simp
  obtain ⟨start,low,run⟩ := ScanFrames.split run
  obtain ⟨e,stop_,run⟩ := ScanFrames.split run
  obtain ⟨to_,high,run⟩ := ScanFrames.split run
  have ends : e.val = record.offset.val + record.bytes.val.length := by
    have size : (Slice.len record.bytes).val = record.bytes.val.length := by simp
    obtain ⟨z,add,wadd,is⟩ := Straight.plusSize record.offset (Slice.len record.bytes) (by have := fits.1; omega)
    simp only [bald_eh_frame_read.Record.end,add,wadd,lift,ok.injEq] at stop_
    rw [← stop_]; omega
  obtain ⟨a1,b1,c1,d1⟩ := first_exact row rows rs all f _ cursor start rfl inside low
  obtain ⟨a2,b2,c2,d2⟩ := first_exact row rows rs all e _ start to_ rfl b1 high
  have firsts : Next rs cursor.val start.val (fields record) := at_f ▸ ⟨a1,by omega,c1,d1⟩
  have seconds : Next rs start.val to_.val (record.offset.val + record.bytes.val.length) := ⟨a2,by omega,ends ▸ c2,ends ▸ d2⟩
  simp only [bald_eh_frame_read.Record.is_cie,bind_ok] at run
  by_cases cie : record.id.val = 0
  · have zero : record.id = 0#u64 := UScalar.eq_of_val_eq cie
    simp only [zero,decide_true,ite_true] at run
    obtain ⟨⟨p1,s1⟩,scan,run⟩ := ScanFrames.split run
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    obtain ⟨g',holds',later',same,longer,finds⟩ := cie_exact row stream obj _ rows rs all to_ record.offset _ start p p1 g s s1 rfl holds later
      (by omega) scan
    exact ⟨start.val,g',firsts,seconds,holds',later',by omega,by rw [ite_eq_left cie]; exact ⟨same,finds⟩⟩
  · have other : ¬ record.id = 0#u64 := fun h => cie (by rw [h]; rfl)
    simp only [other,decide_false,Bool.false_eq_true,ite_false,UScalar.lt_equiv] at run
    by_cases some_ : start.val < to_.val
    · simp only [some_,ite_true] at run
      obtain ⟨⟨a,b⟩,named,run⟩ := ScanFrames.split run
      obtain ⟨personality,taken,run⟩ := ScanFrames.split run
      obtain ⟨s1,fde,run⟩ := ScanFrames.split run
      simp only [ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      obtain ⟨le,top,is⟩ := of_exact holds record named
      obtain ⟨q,go,slice,-⟩ := Straight.result (alloc.vec.Vec.index_Range_spec p.symbols ⟨a,b⟩ le top)
      rw [go] at taken
      obtain rfl := ok_injective taken
      have content : q.val.map (·.val) = ((owner record).map (find g)).getD [] := by
        rw [← is,slice]
        simp [List.slice]
      have size : q.val.length = (((owner record).map (find g)).getD []).length := by rw [← content,List.length_map]
      have short : q.val.length ≤ p.symbols.val.length := by
        rw [slice]; simp [List.slice]
      obtain ⟨r,at_,added⟩ := fde_exact row stream obj rows rs all start to_ q some_ (by omega) fde
      refine ⟨start.val,g,firsts,seconds,holds,later,by omega,?_⟩
      rw [ite_eq_right cie]
      refine ⟨rfl,?_⟩
      rw [added,words_,at_]
      simp only [some_,ite_true,content,size]
      split <;> simp
    · simp only [some_,ite_false,ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      refine ⟨start.val,g,firsts,seconds,holds,later,by omega,?_⟩
      rw [ite_eq_right cie]
      refine ⟨rfl,?_⟩
      unfold words_
      split <;> simp [some_]

/-- The records that the reader gives, and the offset of the terminator, if it stops at one. A malformed record ends them. -/
inductive Listed : bald_eh_frame_read.Records → List bald_eh_frame_read.Record → Option Std.Usize → Prop
  | record {it it' r rs t} : bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next it =
      ok (some (.Ok (.Record r)),it') → Listed it' rs t → Listed it (r::rs) t
  | stop {it it' o} : bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next it =
      ok (some (.Ok (.Terminator o)),it') → Listed it [] (some o)
  | bad {it it' e} : bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next it =
      ok (some (.Err e),it') → Listed it [] none
  | done {it it'} : bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next it = ok (none,it') → Listed it [] none

/-- From relocation `c` on, with these symbols of earlier CIEs, the records give these words and leave the relocations from the last number on. -/
inductive Walk (count firstGlobal : Nat) (rs : List bald_elf_abi.Rela) : Nat → Groups → List bald_eh_frame_read.Record → List Nat → Nat → Prop
  | nil {c g} : Walk count firstGlobal rs c g [] [] c
  | cie {c start c' last g g' r records ws} : r.id.val = 0 → Next rs c start (fields r) →
      Next rs start c' (r.offset.val + r.bytes.val.length) →
      (∀ m, find g' m = if m = r.offset.val then find g m ++ own count rs start c' else find g m) →
      Walk count firstGlobal rs c' g' records ws last → Walk count firstGlobal rs c g (r::records) ws last
  | fde {c start c' last g r records ws} : r.id.val ≠ 0 → Next rs c start (fields r) →
      Next rs start c' (r.offset.val + r.bytes.val.length) → Walk count firstGlobal rs c' g records ws last →
      Walk count firstGlobal rs c g (r::records) (words_ firstGlobal rs start c' (((owner r).map (find g)).getD []) ++ ws) last

/-- What the calls for a record leave alone, they leave alone between these two sinks. -/
def Quiet (sink : Sink S) (s s' : S) : Prop :=
  ∀ P, Keep sink.referenced P → Keep sink.personality P → Keep sink.fde P → Keep sink.fdes P → P s → P s'

/-- The reader goes forward and stays inside the section. -/
def Forward (records : List bald_eh_frame_read.Record) : Prop :=
  records.Pairwise (fun a b => a.offset.val ≤ b.offset.val) ∧ ∀ r ∈ records, r.offset.val + r.bytes.val.length ≤ Std.Usize.max ∧ r.id_offset.val + 4 ≤ Std.Usize.max

private theorem walk (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words) (obj : bald_input_types.ObjectFile)
    (si : Std.Usize) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (few : rows.val.length < 2^31)
    {records : List bald_eh_frame_read.Record} {t : Option Std.Usize} {it : bald_eh_frame_read.Records} (listed : Listed it records t) :
    ∀ {cursor : Std.Usize} {p : Personalities} {g : Groups} {s s' : S}, Forward records → Holds p g →
      (∀ r ∈ records, ∀ c ∈ g, c.1 ≤ r.offset.val) → p.symbols.val.length ≤ cursor.val → cursor.val ≤ rows.val.length →
      loop (fun (x : bald_eh_frame_read.Records × S × Std.Usize × Personalities) => scan_records_loop.body row sink obj obj.cache_record
        obj.e_machine obj.elf32 obj.big_endian obj.e_flags obj.origin obj.name_flags obj.section_features obj.common_storage obj.has_deplibs
        obj.attributes_section obj.first_global obj.local_frames obj.relas obj.alloc_rela_count obj.copied_bytes obj.section_sizes obj.merge_bytes
        obj.versioned_globals obj.symbol_features obj.has_merge_symbol obj.may_have_link_order obj.unknown_alloc_type obj.nonalloc_relocations
        obj.decompressed si rows x.1 x.2.1 x.2.2.1 x.2.2.2) (it,s,cursor,p) = ok s' →
      ∃ ws last s1, Walk obj.symbols.val.length obj.first_global.val rs cursor.val g records ws last.val ∧ words s1 = words s ++ ws ∧ Quiet sink s s1 ∧
        match t with
        | none => s' = s1
        | some o => terminator_edges row sink obj si o rows last s1 = ok s' := by
  induction listed with
  | @record it it' r records t next _ ih =>
    intro cursor p g s s' forward holds later room inside run
    obtain ⟨sorted,fits⟩ := forward
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    rcases ScanFrames.round run with ⟨⟨it2,s2,c2,p2⟩,body,rest⟩ | body
    all_goals
      simp only [scan_records_loop.body,next,bind_ok,uncurry] at body
      obtain ⟨⟨c1,p1,s1⟩,step,body⟩ := ScanFrames.split body
      simp only [uncurry] at body
    · have both := ControlFlow.cont.inj (ok_injective body)
      simp only [Prod.mk.injEq] at both
      obtain ⟨rfl,rfl,rfl,rfl⟩ := both
      obtain ⟨start,g1,a,b,holds1,later1,room1,what⟩ := record_exact row stream obj rows rs all few r (fits r List.mem_cons_self) holds
        (later r List.mem_cons_self) room inside step
      have top : c1.val ≤ rows.val.length := by have := b.inside; rw [all.length_eq]; exact this
      obtain ⟨ws,last,s3,walked,said,quiet,ends⟩ := ih ⟨sorted,fun q m => fits q (List.mem_cons_of_mem _ m)⟩ holds1
        (fun q m c mem => (later1 c mem).trans (first q m)) room1 top rest
      have quiet : Quiet sink s s3 := fun P a b c d now => quiet P a b c d (record_still row a b c d obj r rows cursor p now _ step)
      by_cases cie : r.id.val = 0
      · rw [ite_eq_left cie] at what
        exact ⟨ws,last,s3,.cie cie a b what.2 walked,by rw [said,what.1],quiet,ends⟩
      · rw [ite_eq_right cie] at what
        obtain ⟨rfl,more⟩ := what
        exact ⟨_,last,s3,.fde cie a b walked,by rw [said,more,List.append_assoc],quiet,ends⟩
    · cases ok_injective body
  | @stop it it' o next =>
    intro cursor p g s s' _ _ _ _ _ run
    rcases ScanFrames.round run with ⟨x,body,rest⟩ | body
    all_goals
      simp only [scan_records_loop.body,next,bind_ok,uncurry] at body
      obtain ⟨s1,step,body⟩ := ScanFrames.split body
    · cases ok_injective body
    · obtain rfl := ControlFlow.done.inj (ok_injective body)
      exact ⟨[],cursor,s,.nil,by simp,fun _ _ _ _ _ now => now,step⟩
  | @bad it it' e next =>
    intro cursor p g s s' _ _ _ _ _ run
    rcases ScanFrames.round run with ⟨x,body,rest⟩ | body
    all_goals simp only [scan_records_loop.body,next,bind_ok,uncurry] at body
    · cases ok_injective body
    · obtain rfl := ControlFlow.done.inj (ok_injective body)
      exact ⟨[],cursor,s,.nil,by simp,fun _ _ _ _ _ now => now,rfl⟩
  | @done it it' next =>
    intro cursor p g s s' _ _ _ _ _ run
    rcases ScanFrames.round run with ⟨x,body,rest⟩ | body
    all_goals simp only [scan_records_loop.body,next,bind_ok,uncurry] at body
    · cases ok_injective body
    · obtain rfl := ControlFlow.done.inj (ok_injective body)
      exact ⟨[],cursor,s,.nil,by simp,fun _ _ _ _ _ now => now,rfl⟩

/-- The scan of .eh_frame notes the FDEs that carry a global PC or a dependency, in record order.
Relocations of a terminator go to `terminator_edges`. -/
theorem records_exact (row : Row R) {sink : Sink S} {words : S → List Nat} (stream : Stream sink words) (obj : bald_input_types.ObjectFile)
    (si : Std.Usize) (rows : Slice R) (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (few : rows.val.length < 2^31)
    {records : List bald_eh_frame_read.Record} {t : Option Std.Usize} {it : bald_eh_frame_read.Records} (listed : Listed it records t)
    (forward : Forward records) {s s' : S} (run : scan_records row sink obj si it rows s = ok s') :
    ∃ ws last s1, Walk obj.symbols.val.length obj.first_global.val rs 0 [] records ws last.val ∧ words s1 = words s ++ ws ∧ Quiet sink s s1 ∧
      match t with
      | none => s' = s1
      | some o => terminator_edges row sink obj si o rows last s1 = ok s' := by
  unfold scan_records at run
  obtain ⟨p,fresh,run⟩ := ScanFrames.split run
  have empty : p = ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ := by
    simp only [Personalities.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok] at fresh
    exact (ok_injective fresh).symm
  subst empty
  exact walk row stream obj si rows rs all few listed (cursor := 0#usize) forward starts (fun _ _ _ h => absurd h List.not_mem_nil) (by simp) (Nat.zero_le _) (by unfold scan_records_loop at run; exact run)

#print axioms record_exact
#print axioms records_exact
end FrameRecord
