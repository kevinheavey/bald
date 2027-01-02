import DriverExtentCaller
import DriverExtentSymbols
import DriverSymbolMetadata

/-! Carry a successful tiny symbol_metadata projection through unloaded
placement to the table fields of write_inner. The global record vector
and its local prefix must be decoded together from the opaque layout
field. As in DriverExtentCaller, no later reservation changes the end. -/
open Aeneas Aeneas.Std Result FilePlaces
namespace DriverExtentBridge
open DriverSymbolMetadata DriverProductionExtent DriverExtentCaller
open DriverHeaderTail (requestFrom)
open bald_output_section_headers (TailLayout)

variable {δ : Type} [bald_output_header_layout.Foreign δ]
  (l : HeaderHandover.Layout (σ := δ)) (decode : Decode δ)
  (tail : TailLayout) (strip : Bool) (workers : Nat)

def records := (chunks l decode).flatten ++ (decode.globalRows l.symbols.symtab.global_syms).val.1.val

def symbolName (s : Sym) := s.2.val

def job := direct workers (chunks l decode) (decode.globalRows l.symbols.symtab.global_syms).val.1

def seed := requestFrom l tail (read workers decode) strip

/-- Read dispatch success backwards. In particular, a metadata return
cannot be paired with counts or either byte vector from another run. -/
theorem returned {m : Metadata} (call : job l decode workers = some m) :
    let r := seed l decode tail strip workers
    m = ⟨r.locals,r.localNames,1024,r.globalNames⟩ ∧
    (records l decode).length ≤ 16 := by
  unfold job direct at call
  split at call
  · rename_i tinyJob
    obtain ⟨few,total⟩ := tiny_iff.mp tinyJob
    have actual := (returns l decode tail strip workers few total).2.1
    simp only [direct,tinyJob,ite_true] at actual
    refine ⟨Option.some.inj (call.symm.trans actual),?_⟩
    rw [records,List.length_append,Nat.add_comm]
    exact total
  · contradiction

private theorem localFields (xs : Slice Section) (off : Std.U64) :
    let r := request (seed l decode tail strip workers) xs off
    r.locals = ((chunks l decode).map List.length).sum ∧
    r.localNames = (chunks l decode).map (DriverExtentSymbols.bytes symbolName) := by
  simp only [request,seed,requestFrom,chunks,List.map_map]
  exact ⟨rfl,rfl⟩

/-- The symbol part of Limits holds for arbitrary partitions, including
jobs larger than the direct dispatch. No claim about executing a join. -/
theorem limits (xs : Slice Section) (off : Std.U64)
    (wide : Std.Usize.max = 2^64 - 1)
    (arch : tail.arch = .X86_64) (few : tail.order.val.length < 2^31)
    (sources : tail.emit_relocs.val.length + tail.link_order_targets.val.length ≤ Std.Usize.max)
    (sections : SectionNames.room (xs.val.map forHeader) tail.order.val + 48 < 2^32)
    (data : off.val ≤ 2^61)
    (count : (records l decode).length ≤ 2^24)
    (short : ∀ s ∈ records l decode, (symbolName s).length < 2^26) :
    (request (seed l decode tail strip workers) xs off).Limits := by
  let g := decode.globalRows l.symbols.symtab.global_syms
  let r := request (seed l decode tail strip workers) xs off
  have roomEq : r.tail.outsecs.val = xs.val.map forHeader := Slice.from_val _ _
  obtain ⟨loc,names⟩ := localFields l decode tail strip workers xs off
  obtain ⟨_,_,_,small,machine,index⟩ := DriverExtentSymbols.limits symbolName (chunks l decode)
    g.val.1.val (globals workers g).chunks strip g.val.2 off.val
    (SectionNames.room (xs.val.map forHeader) tail.order.val) tail.order.val.length
    (back workers g) (bounded g) count short data few sections
  change r.Limits
  refine ⟨arch,few,sources,?_,?_,?_,?_⟩
  · rw [roomEq]; exact sections
  · unfold Request.last Request.symbols Request.strings
    rw [loc,names]
    exact small
  · unfold Request.budget Request.last Request.symbols Request.strings
    rw [loc,names,roomEq,wide]
    exact machine
  · unfold Request.first
    rw [loc]
    exact index

/-- The actual returned words measure the gathered records and their
NUL-terminated byte payload, with the reserved entry and leading NUL.
Placement replaces only the sections and data end in the request. -/
theorem measuredTables {ys : Slice Section} {off : Std.U64} {p : Sized}
    (exactPlan : Exact (request (seed l decode tail strip workers) ys off) p) :
    p.tables.symtab_size.val = (if strip then 0 else (1 + (records l decode).length) * 24) ∧
    p.tables.strtab_size.val =
      (if strip then [] else 0#u8 :: DriverExtentSymbols.payload symbolName 0#u8 (records l decode)).length := by
  let g := decode.globalRows l.symbols.symtab.global_syms
  let r := request (seed l decode tail strip workers) ys off
  obtain ⟨loc,names⟩ := localFields l decode tail strip workers ys off
  have glob : r.globals = g.val.1.val.length := congrArg List.length (back workers g)
  change Exact r p at exactPlan
  rw [exactPlan.symbols,exactPlan.names,Request.symbols,Request.strings,loc,names,glob]
  exact DriverExtentSymbols.tables symbolName (chunks l decode) g.val.1.val (globals workers g).chunks
    0#u8 strip (back workers g)

/-- One dispatch return supplies both name vectors and the local count.
The caller still needs the section-side facts, the 64-bit target and a
bound on each input name, even on the stripped branch. -/
theorem placed {m : Metadata} {xs : Slice Section} {z : Std.U64} {a : BaldStage.Addresses}
    (call : job l decode workers = some m)
    (wide : Std.Usize.max = 2^64 - 1) (threads : workers ≤ Std.Usize.max / 2)
    (short : ∀ s ∈ records l decode, (symbolName s).length < 2^26)
    (arch : tail.arch = .X86_64) (few : tail.order.val.length < 2^31)
    (sources : tail.emit_relocs.val.length + tail.link_order_targets.val.length ≤ Std.Usize.max)
    (sections : SectionNames.room (xs.val.map forHeader) tail.order.val + 48 < 2^32)
    (ordered : Order xs tail.order)
    (aligns : ∀ k s, At xs tail.order k s → Past z.val s → ∃ e, s.align.val = 2^e)
    (loaded : ∀ k s, At xs tail.order k s → Loaded s → s.sh_type.val ≠ 8 → pos s + s.size.val ≤ z.val)
    (finish : a.finish = z.val) (files : RelocFiles (seed l decode tail strip workers) xs)
    (data : fileDataEnd xs tail.order z.val ≤ 2^61) :
    ∃ ys off p, bald_layout_unloaded.place xs tail.order z = ok (.Ok (),ys,off) ∧
      off.val = fileDataEnd xs tail.order z.val ∧
      let q := request (seed l decode tail strip workers) ys off
      m = ⟨q.locals,q.localNames,1024,q.globalNames⟩ ∧
      workers * 2 ≤ Std.Usize.max ∧ m.local_bytes.sum + m.global_bytes.sum ≤ 2^30 ∧
      q.Ready (addresses a ys) ∧ DriverHeaderFormation.safe q ∧
      DriverHeaderFormation.form q = ok (p,p.plan.shoff,p.size) ∧ run q = ok p ∧ Exact q p ∧
      extent q = some p.size.val ∧
      p.tables.symtab_size.val = (if strip then 0 else (1 + (records l decode).length) * 24) ∧
      p.tables.strtab_size.val =
        (if strip then [] else 0#u8 :: DriverExtentSymbols.payload symbolName 0#u8 (records l decode)).length := by
  obtain ⟨fields,count⟩ := returned l decode tail strip workers call
  have fits : fileDataEnd xs tail.order z.val < 2^64 := lt_of_le_of_lt data (by decide)
  have lim := limits l decode tail strip workers xs (word (fileDataEnd xs tail.order z.val))
    wide arch few sources sections (by rw [val_word fits]; exact data)
    (le_trans count (by decide)) short
  obtain ⟨ys,off,p,place,end_,ready,safe,form,run,plan,ext,_⟩ :=
    DriverExtentCaller.placed (r := seed l decode tail strip workers) ordered aligns loaded finish files fits lim
  refine ⟨ys,off,p,place,end_,fields,by omega,?_,ready,safe,form,run,plan,ext,
    measuredTables l decode tail strip workers plan⟩
  rw [fields]
  let g := decode.globalRows l.symbols.symtab.global_syms
  have names : (seed l decode tail strip workers).localNames =
      (chunks l decode).map (DriverExtentSymbols.bytes symbolName) :=
    (localFields l decode tail strip workers xs off).2
  simp only [names]
  exact DriverExtentSymbols.gather symbolName (chunks l decode) g.val.1.val (globals workers g).chunks
    (back workers g) short (Nat.mul_le_mul_right (2^26) count)

#print axioms placed
#print axioms returned
#print axioms limits
#print axioms measuredTables
end DriverExtentBridge
