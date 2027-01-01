import FrameLocal
import FrameEdges

/-! What GC's scan of one section adds to a file's tables, for each kind of section. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open GcEdgeWord SymbolEdge ScanRows ScanFrames CieSymbols FrameRecord FrameEdges QuietScan
namespace ScanSection
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {S R : Type}

/-- What the scan has noted so far: edges, globals that the file refers to, sections that GC can collect, pins, and the words of the FDEs. -/
@[ext] structure Findings where
  (edges seen free pins : Set Nat)
  words : List Nat

/-- A sink that keeps what it is told. What it does with personalities is left open. -/
structure Records (sink : Sink S) (look : S → Findings) : Prop where
  edge : ∀ s e s', sink.edge s e = ok s' → look s' = {look s with edges := insert (Edge.raw e) (look s).edges}
  referenced : ∀ s n s', sink.referenced s n = ok s' → look s' = {look s with seen := insert n.val (look s).seen}
  collectable : ∀ s n s', sink.collectable s n = ok s' → look s' = {look s with free := insert n.val (look s).free}
  pin : ∀ s n s', sink.pin s n = ok s' → look s' = {look s with pins := insert n.val (look s).pins}
  fde : ∀ s w s', sink.fde s w = ok s' → look s' = {look s with words := (look s).words ++ [w.val]}
  fdes : ∀ s ws s', sink.fdes s ws = ok s' → look s' = {look s with words := (look s).words ++ ws.val.map (·.val)}
  personality : ∀ s n s', sink.personality s n = ok s' → look s' = look s

/-- Each global that an edge names is noted as one that the file refers to. The table of targets has a row for those. -/
def Covered (obj : bald_input_types.ObjectFile) (f : Findings) : Prop :=
  ∀ k n, obj.first_global.val ≤ k → SymbolEdge.target obj k = some n → n ∈ f.edges → k ∈ f.seen

variable {sink : Sink S} {look : S → Findings}

namespace Records
variable (records : Records sink look)
include records

theorem keeps : Keeps sink fun s => (look s).edges :=
  ⟨fun _ _ _ ran => by rw [records.edge _ _ _ ran],fun _ _ _ ran => by rw [records.referenced _ _ _ ran]⟩

theorem notes : Notes sink (fun s => (look s).edges) fun s => (look s).pins :=
  ⟨fun _ _ _ ran => by rw [records.edge _ _ _ ran]; exact ⟨rfl,rfl⟩,fun _ _ _ ran => by rw [records.referenced _ _ _ ran]; exact ⟨rfl,rfl⟩,
    fun _ _ _ ran => by rw [records.pin _ _ _ ran]; exact ⟨rfl,rfl⟩⟩

theorem marks : Marks sink (fun s => (look s).pins) fun s => (look s).free :=
  ⟨fun _ _ _ ran => by rw [records.pin _ _ _ ran]; exact ⟨rfl,rfl⟩,fun _ _ _ ran => by rw [records.collectable _ _ _ ran]; exact ⟨rfl,rfl⟩⟩

theorem stream : Stream sink fun s => (look s).words :=
  ⟨fun _ _ _ ran => by rw [records.fde _ _ _ ran],fun _ _ _ ran => by rw [records.fdes _ _ _ ran],
    fun _ _ _ ran => by rw [records.referenced _ _ _ ran],fun _ _ _ ran => by rw [records.personality _ _ _ ran]⟩

/-- An edge to a global goes in after the note about it. -/
theorem covers {obj : bald_input_types.ObjectFile} (sound : Sound obj) : Edges sink obj fun s => Covered obj (look s) := by
  intro k e s s1 s2 leads ref put now k' n global is mem
  obtain ⟨o,run,same⟩ := edge_exact obj k sound.few (sound.row _) (sound.sections _)
  rw [leads] at run
  obtain rfl := ok_injective run
  have wide : (UScalar.cast .Usize k : Std.Usize).val = k.val := by simp
  rw [records.edge _ _ _ put] at mem ⊢
  have far (k n) (is : SymbolEdge.target obj k = some n) (global : obj.first_global.val ≤ k) : n = 2^31 + k := by
    unfold SymbolEdge.target at is
    split at is
    · cases is
    · exact (Option.some.inj (by simpa only [global,ite_true] using is)).symm
  have before (s1 : S) (h : (look s1).edges = (look s).edges ∧ ((look s).seen ⊆ (look s1).seen) ∧
      (obj.first_global.val ≤ k.val → k.val ∈ (look s1).seen)) (mem : n ∈ insert (Edge.raw e) (look s1).edges) : k' ∈ (look s1).seen := by
    rcases mem with new | old
    · by_cases mine : obj.first_global.val ≤ k.val
      · have := far k _ same.symm mine
        have := far k' n is global
        exact (show k.val = k' by omega) ▸ h.2.2 mine
      · have home := same.symm
        unfold SymbolEdge.target at home
        split at home
        · cases home
        · have := sound.sections k.val (Edge.raw e) home
          have := far k' n is global
          omega
    · exact h.2.1 (now k' n global is (h.1 ▸ old))
  refine before s1 ?_ mem
  by_cases mine : obj.first_global.val ≤ k.val
  · rw [ite_eq_left (by rw [ge_iff_le,UScalar.le_equiv,wide]; exact mine)] at ref
    rw [records.referenced _ _ _ ref,wide]
    exact ⟨rfl,Set.subset_insert _ _,fun _ => .inl rfl⟩
  · rw [ite_eq_right (by rw [ge_iff_le,UScalar.le_equiv,wide]; exact mine)] at ref
    obtain rfl := ok_injective ref
    exact ⟨rfl,subset_rfl,fun h => absurd h mine⟩

end Records

/-- The decoded records of a table in either format. -/
def Reads : bald_reloc_records.Relocations → List bald_elf_abi.Rela → Prop
  | .Full rows,rs => Rows bald_elf_abi.Rela.Insts.Bald_gc_section_scanRow rows.val rs
  | .Compact rows,rs => Rows bald_reloc_records.CompactRela.Insts.Bald_gc_section_scanRow rows.val rs

private theorem decode_total (r : bald_reloc_records.CompactRela) : ∃ x, bald_reloc_records.CompactRela.decode r = ok x := by
  obtain ⟨i,one⟩ : ∃ i, r.info >>> 12#u32 = ok i := ⟨_,Straight.shrBy r.info 12#u32 (by decide)⟩
  obtain ⟨j,two⟩ : ∃ j, core.convert.num.FromU64U32.from i <<< 32#i32 = ok j := ⟨_,Straight.shl (core.convert.num.FromU64U32.from i) 32#i32 (by decide)⟩
  have three : (1#u32 <<< 12#u32 : Result Std.U32) = ok 4096#u32 := by rw [Straight.shlBy _ _ (by decide)]; rfl
  have four : (4096#u32 - 1#u32 : Result Std.U32) = ok 4095#u32 := by rw [Straight.sub _ _ (by decide)]; rfl
  exact ⟨_,by simp only [bald_reloc_records.CompactRela.decode,bald_reloc_records.KIND_BITS,one,two,three,four,lift,bind_ok]; rfl⟩

theorem reads (table : bald_reloc_records.Relocations) : ∃ rs, Reads table rs := by
  have all {R : Type} (row : Row R) (total : ∀ x, ∃ r, row.rela x = ok r) (rows : List R) : ∃ rs, Rows row rows rs := by
    induction rows with
    | nil => exact ⟨[],.nil⟩
    | cons x rows ih => obtain ⟨r,is⟩ := total x; obtain ⟨rs,rest⟩ := ih; exact ⟨r::rs,.cons is rest⟩
  cases table with
  | Full rows => exact all _ (fun x => ⟨x,rfl⟩) _
  | Compact rows => exact all _ (fun x => decode_total x) _

/-- The reader of .eh_frame at the start of a section. -/
def reader (obj : bald_input_types.ObjectFile) (data : Slice Std.U8) : bald_eh_frame_read.Records := ⟨data,0#usize,false,obj.big_endian⟩

/-- What an .eh_frame section with these relocations adds, in the order of their offsets. The records give words. The zero
terminator, if the reader stops at one, gives edges and pins the section. -/
def Frames (obj : bald_input_types.ObjectFile) (si : Nat) (data : Slice Std.U8) (rs : List bald_elf_abi.Rela) (f f' : Findings) : Prop :=
  ∃ records t ws last, Listed (reader obj data) records t ∧ Walk obj.symbols.val.length obj.first_global.val rs 0 [] records ws last ∧
    f'.words = f.words ++ ws ∧ f'.free = f.free ∧
    let ends := match t with
      | none => []
      | some o => head rs last (o.val + 4)
    f'.edges = f.edges ∪ {n | ∃ r ∈ ends, fires obj r = some n} ∧ f'.pins = f.pins ∪ {n | n = si ∧ ∃ r ∈ ends, fires obj r ≠ none}

/-- The reader goes forward and stays inside the section. -/
def Reader (obj : bald_input_types.ObjectFile) (data : Slice Std.U8) : Prop :=
  ∃ records t, Listed (reader obj data) records t ∧ Forward records ∧ ∀ o ∈ t, o.val + 4 ≤ Std.Usize.max

private theorem records_part (row : Row R) (records : Records sink look) {obj : bald_input_types.ObjectFile} (sound : Sound obj)
    (si : Std.Usize) (small : si.val < 2^32) {data : Slice Std.U8} (reader_ : Reader obj data) (rows : Slice R)
    (rs : List bald_elf_abi.Rela) (all : Rows row rows.val rs) (few : rs.length < 2^31) {s s' : S}
    (run : scan_records row sink obj si (reader obj data) rows s = ok s') :
    Frames obj si.val data rs (look s) (look s') ∧ (Covered obj (look s) → Covered obj (look s')) := by
  obtain ⟨list,t,listed,forward,room⟩ := reader_
  obtain ⟨ws,last,s1,walked,said,quiet,ends⟩ := records_exact row records.stream obj si rows rs all
    (by rw [all.length_eq]; exact few) listed forward run
  have still {α : Type} (part : Findings → α) (seen : ∀ f n, part {f with seen := insert n f.seen} = part f)
      (words : ∀ f w, part {f with words := w} = part f) : part (look s1) = part (look s) := by
    refine quiet (fun x => part (look x) = part (look s)) ?_ ?_ ?_ ?_ rfl
    · intro a n b ran now; rw [records.referenced _ _ _ ran,seen]; exact now
    · intro a n b ran now; rw [records.personality _ _ _ ran]; exact now
    · intro a n b ran now; rw [records.fde _ _ _ ran,words]; exact now
    · intro a n b ran now; rw [records.fdes _ _ _ ran,words]; exact now
  have edges := still Findings.edges (fun _ _ => rfl) fun _ _ => rfl
  have free := still Findings.free (fun _ _ => rfl) fun _ _ => rfl
  have pins := still Findings.pins (fun _ _ => rfl) fun _ _ => rfl
  have covered (now : Covered obj (look s)) : Covered obj (look s1) := by
    refine quiet (fun x => Covered obj (look x)) ?_ ?_ ?_ ?_ now
    · intro a m b ran now k n global is mem
      rw [records.referenced _ _ _ ran] at mem ⊢
      exact .inr (now k n global is mem)
    · intro a n b ran now; rw [records.personality _ _ _ ran]; exact now
    · intro a n b ran now; rw [records.fde _ _ _ ran]; exact now
    · intro a n b ran now; rw [records.fdes _ _ _ ran]; exact now
  cases t with
  | none =>
    dsimp only at ends
    subst ends
    exact ⟨⟨list,none,ws,last.val,listed,walked,said,free,by simp [edges],by simp [pins]⟩,covered⟩
  | some o =>
    dsimp only at ends
    obtain ⟨more,marks⟩ := terminator_exact row records.notes sound si o small (room o rfl) rows rs all last ends
    have words : (look s').words = (look s1).words := by
      refine terminator_still row (P := fun x => (look x).words = (look s1).words) (.of ?_ ?_ obj) ?_ si o rows last rfl _ ends
      · intro a n b ran now; rw [records.referenced _ _ _ ran]; exact now
      · intro a n b ran now; rw [records.edge _ _ _ ran]; exact now
      · intro a n b ran now; rw [records.pin _ _ _ ran]; exact now
    have free' : (look s').free = (look s1).free := by
      refine terminator_still row (P := fun x => (look x).free = (look s1).free) (.of ?_ ?_ obj) ?_ si o rows last rfl _ ends
      · intro a n b ran now; rw [records.referenced _ _ _ ran]; exact now
      · intro a n b ran now; rw [records.edge _ _ _ ran]; exact now
      · intro a n b ran now; rw [records.pin _ _ _ ran]; exact now
    refine ⟨⟨list,some o,ws,last.val,listed,walked,words.trans said,free'.trans free,by rw [more,edges],by rw [marks,pins]⟩,fun now => ?_⟩
    refine terminator_still row (records.covers sound) ?_ si o rows last (covered now) _ ends
    intro a n b ran now; rw [records.pin _ _ _ ran]; exact now

/-- What a table of ordinary relocations adds: the edge of each. -/
private theorem rows_part (row : Row R) (records : Records sink look) {obj : bald_input_types.ObjectFile} (sound : Sound obj)
    (rows : Slice R) {s s' : S} {maxima} (run : scan_rows row sink obj rows s = ok (maxima,s')) :
    (∃ rs seen, Rows row rows.val rs ∧
      look s' = {look s with edges := (look s).edges ∪ {n | ∃ r ∈ rs, wanted obj r = some n}, seen := seen}) ∧
      (Covered obj (look s) → Covered obj (look s')) := by
  obtain ⟨rs,all,edges⟩ := rows_exact row records.keeps sound rows run
  have still {α : Type} (part : Findings → α) (edge : ∀ f e, part {f with edges := e} = part f)
      (seen : ∀ f n, part {f with seen := n} = part f) : part (look s') = part (look s) := by
    refine rows_still row (P := fun x => part (look x) = part (look s)) (.of ?_ ?_ obj) rows rfl _ run
    · intro a n b ran now; rw [records.referenced _ _ _ ran,seen]; exact now
    · intro a n b ran now; rw [records.edge _ _ _ ran,edge]; exact now
  refine ⟨⟨rs,(look s').seen,all,?_⟩,fun now => rows_still row (records.covers sound) rows now _ run⟩
  ext1
  · dsimp only; rw [edges]
  · rfl
  · exact still Findings.free (fun _ _ => rfl) fun _ _ => rfl
  · exact still Findings.pins (fun _ _ => rfl) fun _ _ => rfl
  · exact still Findings.words (fun _ _ => rfl) fun _ _ => rfl

/-- `?` hands on an error. -/
private theorem handed {U E : Type} {e : E} {x : U} {s s' : S}
    (run : (do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (E := E) (F := E) U
          (core.convert.FromSame E) (core.result.Result.Err e)
        ok (r,s)) = ok (core.result.Result.Ok x,s')) : False := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from] at run

private theorem goes_on {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = ok (.Continue v) := rfl

private theorem stops {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl

/-- Reduces the test of a `?` whose result is known. -/
local macro "branch_" "at" h:ident : tactic => `(tactic| focus
  try dsimp only [uncurry] at $h:ident
  first
    | rw [goes_on,bind_ok] at $h:ident
    | rw [stops,bind_ok] at $h:ident
  try dsimp only at $h:ident)

open core.result.Result.Insts in
/-- The scan proper of a section. The check of the table after it notes nothing. -/
private theorem walked [Calls σ] {obj : bald_input_types.ObjectFile} {si : Std.Usize} {s s' : S}
    (run : scan_section sink obj si s = ok (.Ok (),s')) : ∃ o, scan_section_walk sink obj si s = ok (.Ok o,s') := by
  unfold scan_section at run
  obtain ⟨⟨r,s1⟩,walk,run⟩ := ScanFrames.split run
  dsimp only at run
  cases r with
  | Err e =>
    branch_ at run
    exact (handed run).elim
  | Ok o =>
    refine ⟨o,?_⟩
    branch_ at run
    suffices s1 = s' by rw [← this]; exact walk
    have rest (r2 : core.result.Result Unit anyhow.Error) (run : (do
        let cf ← CoreOpsTry.branch r2
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), s1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ← CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
          ok (r3, s1)) = ok (core.result.Result.Ok (),s')) : s1 = s' := by
      cases r2 with
      | Err e => branch_ at run; exact (handed run).elim
      | Ok _ => branch_ at run; exact (Prod.mk.inj (ok_injective run)).2
    obtain ⟨header,_,run⟩ := ScanFrames.split run
    obtain ⟨b,_,run⟩ := ScanFrames.split run
    split at run
    · obtain ⟨_,_,run⟩ := ScanFrames.split run
      obtain ⟨_,_,run⟩ := ScanFrames.split run
      split at run
      · cases o with
        | none =>
          obtain ⟨r1,_,run⟩ := ScanFrames.split run
          cases r1 with
          | Err e => branch_ at run; exact (handed run).elim
          | Ok table =>
            branch_ at run
            obtain ⟨e,_,run⟩ := ScanFrames.split run
            split at run
            · exact (Prod.mk.inj (ok_injective run)).2
            · obtain ⟨_,_,run⟩ := ScanFrames.split run
              obtain ⟨r2,_,run⟩ := ScanFrames.split run
              exact rest r2 run
        | some w =>
          obtain ⟨r2,_,run⟩ := ScanFrames.split run
          exact rest r2 run
      · exact (Prod.mk.inj (ok_injective run)).2
    · exact (Prod.mk.inj (ok_injective run)).2

/-- What the scan needs from the functions under it: tables of less than 2^31 rows, a sort that sorts, and a reader of
.eh_frame that goes forward. -/
structure Under [Calls σ] (obj : bald_input_types.ObjectFile) (si : Std.Usize) : Prop where
  few : ∀ t rs, bald_input_types.ObjectFile.relas_for obj si = ok (.Ok t) → Reads t rs → rs.length < 2^31
  sorts : ∀ t t' v v' rs, bald_reloc_records.Relocations.in_offset_order t v = ok (t',v') → Reads t rs →
    ∃ rs', Reads t' rs' ∧ rs'.Perm rs ∧ rs'.Pairwise fun a b => a.r_offset.val ≤ b.r_offset.val
  /-- A cached run agrees with the local PC-relative scan of the same bytes and relocations. -/
  cached : ∀ data table run, bald_input_types.ObjectFile.frame_run obj si data table = ok (some run) →
    (match table with
     | .Full rows => local_pc_run bald_elf_abi.Rela.Insts.Bald_gc_section_scanRow (reader obj data) rows obj.first_global
     | .Compact rows => local_pc_run bald_reloc_records.CompactRela.Insts.Bald_gc_section_scanRow (reader obj data) rows obj.first_global)
        = ok (some run.bounds)
  reader : ∀ data, (∃ a, section_facts obj si = ok (a,true,false)) → bald_input_types.ObjectFile.section_bytes obj si = ok (.Ok data) →
    Reader obj data

/-- What a section with these facts adds, once its pin and its own number are noted. -/
def Adds [Calls σ] (obj : bald_input_types.ObjectFile) (si : Std.Usize) (f : Facts) (g g' : Findings) : Prop :=
  if f.sframe then g' = g
  else if f.frames then ∃ table data rs rs', bald_input_types.ObjectFile.relas_for obj si = ok (.Ok table) ∧ Reads table rs ∧
    bald_input_types.ObjectFile.section_bytes obj si = ok (.Ok data) ∧ rs'.Perm rs ∧
    rs'.Pairwise (fun a b => a.r_offset.val ≤ b.r_offset.val) ∧ Frames obj si.val data rs' g g'
  else ∃ table rs seen, bald_input_types.ObjectFile.relas_for obj si = ok (.Ok table) ∧ Reads table rs ∧
    g' = {g with edges := g.edges ∪ {n | ∃ r ∈ rs, wanted obj r = some n}, seen := seen}

open core.result.Result.Insts in
private theorem frames_part [Calls σ] (records : Records sink look) {obj : bald_input_types.ObjectFile} (sound : Sound obj)
    {si : Std.Usize} (small : si.val < 2^32) (under : Under (σ := σ) obj si) {a : Bool} (facts : section_facts obj si = ok (a,true,false))
    {table : bald_reloc_records.Relocations} (loaded : bald_input_types.ObjectFile.relas_for obj si = ok (.Ok table)) {s s' : S} {m}
    (run : scan_frames sink obj si table s = ok (.Ok m,s')) :
    Adds obj si ⟨a,true,false⟩ (look s) (look s') ∧ (Covered obj (look s) → Covered obj (look s')) := by
  unfold scan_frames at run
  obtain ⟨r,bytes,run⟩ := ScanFrames.split run
  cases r with
  | Err e => branch_ at run; exact (handed run).elim
  | Ok data =>
    branch_ at run
    obtain ⟨cached,found,run⟩ := ScanFrames.split run
    obtain ⟨rs,all⟩ := reads table
    cases cached with
    | some saved =>
      have test := under.cached data table saved found
      obtain rfl := (Prod.mk.inj (ok_injective run)).2
      obtain ⟨list,t,listed,forward,_⟩ := under.reader data ⟨a,facts⟩ bytes
      have empty : t = none ∧ Walk obj.symbols.val.length obj.first_global.val rs 0 [] list [] rs.length ∧
          rs.Pairwise (fun a b => a.r_offset.val ≤ b.r_offset.val) := by
        cases table <;> exact FrameLocal.local_run_exact _ _ _ all _ _ listed forward test
      obtain ⟨rfl,walk,order⟩ := empty
      refine ⟨⟨table,data,rs,rs,loaded,all,bytes,.refl _,order, list,none,[],rs.length,listed,walk,?_⟩,id⟩
      simp
    | none =>
      obtain ⟨endian,which,run⟩ := ScanFrames.split run
      obtain ⟨it,start,run⟩ := ScanFrames.split run
      obtain ⟨early,test,run⟩ := ScanFrames.split run
      have it_ : it = reader obj data := by
        unfold byte_order at which
        cases big : obj.big_endian <;> rw [big] at which <;> simp only [ite_true,Bool.false_eq_true,ite_false] at which <;>
          obtain rfl := ok_injective which <;> simp only [bald_eh_frame_read.records] at start <;> rw [← ok_injective start,reader,big]
      subst it_
      cases early with
      | some result =>
        obtain rfl := (Prod.mk.inj (ok_injective run)).2
        obtain ⟨list,t,listed,forward,_⟩ := under.reader data ⟨a,facts⟩ bytes
        have empty : t = none ∧ Walk obj.symbols.val.length obj.first_global.val rs 0 [] list [] rs.length ∧
            rs.Pairwise (fun a b => a.r_offset.val ≤ b.r_offset.val) := by
          cases table <;> exact FrameLocal.local_run_exact _ _ _ all _ _ listed forward test
        obtain ⟨rfl,walk,order⟩ := empty
        refine ⟨⟨table,data,rs,rs,loaded,all,bytes,.refl _,order, list,none,[],rs.length,listed,walk,?_⟩,id⟩
        simp
      | none =>
        obtain ⟨_,_,run⟩ := ScanFrames.split run
        obtain ⟨⟨table',v'⟩,sorted,run⟩ := ScanFrames.split run
        obtain ⟨again,next,run⟩ := ScanFrames.split run
        rw [start] at next
        obtain rfl := ok_injective next
        obtain ⟨rs',all',perm,order⟩ := under.sorts _ _ _ _ _ sorted all
        have few : rs'.length < 2^31 := by rw [perm.length_eq]; exact under.few _ _ loaded all
        have both : Frames obj si.val data rs' (look s) (look s') ∧ (Covered obj (look s) → Covered obj (look s')) := by
          cases table' with
          | Full rows =>
            obtain ⟨s1,scan,run⟩ := ScanFrames.split run
            obtain rfl := (Prod.mk.inj (ok_injective run)).2
            exact records_part _ records sound si small (under.reader data ⟨a,facts⟩ bytes) rows rs' all' few scan
          | Compact rows =>
            obtain ⟨s1,scan,run⟩ := ScanFrames.split run
            obtain rfl := (Prod.mk.inj (ok_injective run)).2
            exact records_part _ records sound si small (under.reader data ⟨a,facts⟩ bytes) rows rs' all' few scan
        exact ⟨⟨table,data,rs,rs',loaded,all,bytes,perm,order,both.1⟩,both.2⟩

/-- What the scan of one section adds. A section that GC does not read adds nothing. For another one the scan notes the pin and
whether GC can collect it, then what `Adds` says. -/
def Section [Calls σ] (obj : bald_input_types.ObjectFile) (si : Std.Usize) (f f' : Findings) : Prop :=
    ∃ c source alloc root, obj.sec_class.val[si.val]? = some c ∧ bald_section_class.SectionClass.gc_source c = ok source ∧
      bald_section_class.SectionClass.alloc c = ok alloc ∧ bald_section_class.features.NameFlags.binary_root obj.name_flags = ok root ∧
      ((source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0) →
        ∃ k : Facts, section_facts obj si = ok (k.pinned,k.frames,k.sframe) ∧
          Adds obj si k {f with
            pins := if k.pinned ∨ root ∧ alloc then insert si.val f.pins else f.pins
            free := if alloc ∧ ¬k.frames ∧ ¬k.sframe then insert si.val f.free else f.free} f') ∧
      (¬(source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0) →
        f' = f)

private theorem regroup {A B C D : Prop} (w : A → B → D) (h : A ∧ B ∧ C) : D ∧ C := ⟨w h.1 h.2.1,h.2.2⟩

open core.result.Result.Insts in
/-- The scan of one section adds what `Section` says. Each global that an edge names stays among those that the file refers to. -/
theorem section_exact [Calls σ] (records : Records sink look) {obj : bald_input_types.ObjectFile} (sound : Sound obj)
    (si : Std.Usize) (small : si.val < 2^32) (under : Under (σ := σ) obj si) {s s' : S}
    (run : scan_section sink obj si s = ok (.Ok (),s')) :
    Section obj si (look s) (look s') ∧ (Covered obj (look s) → Covered obj (look s')) := by
  obtain ⟨o,proper⟩ := walked run
  clear run
  unfold scan_section_walk at proper
  obtain ⟨⟨walk,s1⟩,begin_,run⟩ := ScanFrames.split proper
  clear proper
  obtain ⟨c,source,alloc,root,h1,h2,h3,h4,reads_,skips⟩ := start_exact records.marks obj si small begin_
  have still {α : Type} (part : Findings → α) (pin : ∀ f n, part {f with pins := n} = part f)
      (free : ∀ f n, part {f with free := n} = part f) : part (look s1) = part (look s) := by
    refine start_still (P := fun x => part (look x) = part (look s)) ?_ ?_ obj si rfl _ begin_
    · intro a n b ran now; rw [records.pin _ _ _ ran,pin]; exact now
    · intro a n b ran now; rw [records.collectable _ _ _ ran,free]; exact now
  have edges := still Findings.edges (fun _ _ => rfl) fun _ _ => rfl
  have seen := still Findings.seen (fun _ _ => rfl) fun _ _ => rfl
  have words := still Findings.words (fun _ _ => rfl) fun _ _ => rfl
  have start_ (now : Covered obj (look s)) : Covered obj (look s1) := fun k n a b c => by rw [seen]; exact now k n a b (edges ▸ c)
  refine regroup (fun a b => ⟨c,source,alloc,root,h1,h2,h3,h4,a,b⟩) ?_
  by_cases reads_it : source = true ∨ obj.may_have_link_order = true ∧ ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags.val &&& 0x80 ≠ 0
  · obtain ⟨f,facts,pins,free,is⟩ := reads_ reads_it
    have g : ({look s with
        pins := if f.pinned ∨ root ∧ alloc then insert si.val (look s).pins else (look s).pins
        free := if alloc ∧ ¬f.frames ∧ ¬f.sframe then insert si.val (look s).free else (look s).free} : Findings) = look s1 := by
      ext1
      · exact edges.symm
      · exact seen.symm
      · exact free.symm
      · exact pins.symm
      · exact words.symm
    suffices Adds obj si f (look s1) (look s') ∧ (Covered obj (look s1) → Covered obj (look s')) from
      ⟨fun _ => ⟨f,facts,g ▸ this.1⟩,fun no => absurd reads_it no,fun now => this.2 (start_ now)⟩
    obtain ⟨pinned,frames,sframe⟩ := f
    cases sframe with
    | true =>
      obtain rfl : walk = .Nothing := by simpa using is
      obtain rfl := (Prod.mk.inj (ok_injective run)).2
      exact ⟨rfl,id⟩
    | false =>
      cases frames with
      | true =>
        obtain rfl : walk = .Frames := by simpa using is
        dsimp only [uncurry] at run
        obtain ⟨r,loaded,run⟩ := ScanFrames.split run
        cases r with
        | Err e => branch_ at run; exact (handed run).elim
        | Ok table =>
          branch_ at run
          obtain ⟨⟨r1,s2⟩,scan,run⟩ := ScanFrames.split run
          cases r1 with
          | Err e => branch_ at run; exact (handed run).elim
          | Ok m =>
            branch_ at run
            obtain ⟨_,_,run⟩ := ScanFrames.split run
            obtain rfl := (Prod.mk.inj (ok_injective run)).2
            exact frames_part records sound small under facts loaded scan
      | false =>
        obtain rfl : walk = .Rows := by simpa using is
        dsimp only [uncurry] at run
        obtain ⟨r,loaded,run⟩ := ScanFrames.split run
        cases r with
        | Err e => branch_ at run; exact (handed run).elim
        | Ok table =>
          branch_ at run
          have none_ {R : Type} (row : Row R) (rows : Slice R) (h : Slice.len rows = 0#usize) : Rows row rows.val [] := by
            have : rows.val.length = 0 := by have := congrArg UScalar.val h; simpa using this
            rw [List.length_eq_zero_iff.mp this]; exact .nil
          have same : look s1 = {look s1 with edges := (look s1).edges ∪ {n | ∃ r ∈ ([] : List bald_elf_abi.Rela), wanted obj r = some n}, seen := (look s1).seen} := by
            ext1 <;> simp
          cases table with
          | Full rows =>
            dsimp only [uncurry] at run
            split at run
            · rename_i empty
              obtain rfl := (Prod.mk.inj (ok_injective run)).2
              exact ⟨⟨_,[],_,loaded,none_ _ rows empty,same⟩,id⟩
            · obtain ⟨⟨m,s2⟩,scan,run⟩ := ScanFrames.split run
              obtain ⟨_,_,run⟩ := ScanFrames.split run
              obtain rfl := (Prod.mk.inj (ok_injective run)).2
              obtain ⟨⟨rs,seen',all,adds⟩,covers⟩ := rows_part _ records sound rows scan
              exact ⟨⟨_,rs,seen',loaded,all,adds⟩,covers⟩
          | Compact rows =>
            dsimp only [uncurry] at run
            split at run
            · rename_i empty
              obtain rfl := (Prod.mk.inj (ok_injective run)).2
              exact ⟨⟨_,[],_,loaded,none_ _ rows empty,same⟩,id⟩
            · obtain ⟨⟨m,s2⟩,scan,run⟩ := ScanFrames.split run
              obtain ⟨_,_,run⟩ := ScanFrames.split run
              obtain rfl := (Prod.mk.inj (ok_injective run)).2
              obtain ⟨⟨rs,seen',all,adds⟩,covers⟩ := rows_part _ records sound rows scan
              exact ⟨⟨_,rs,seen',loaded,all,adds⟩,covers⟩
  · obtain ⟨rfl,rfl⟩ := skips reads_it
    obtain rfl := (Prod.mk.inj (ok_injective run)).2
    exact ⟨fun yes => absurd yes reads_it,fun _ => rfl,id⟩

#print axioms section_exact
end ScanSection
