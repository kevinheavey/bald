import DriverNoInterpreterNames

/-! Instantiate the serial binning relation on the six actual PC32
contributions. Check their data against the original selected atoms,
including both zero-sized .bss inputs. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence DriverPositiveExample
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open StoreInput StoreLink StoreGnu
namespace DriverNoInterpreter.Pair
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private def letters (s : String) (short : s.toList.length ≤ 5 := by decide) : Slice Std.U8 :=
  .from (OutputLookup.word s) (by simp [OutputLookup.word]; scalar_tac)

private def item (n : Slice Std.U8) (f : Std.U64) (k : Std.U32) (size : Std.U64) : Item :=
  ⟨n,f,f,k,k,0#u64,1#u64,size,(0,0),0,by decide,rfl⟩

def rows : List Item :=
  [item (letters ".text") 6#u64 1#u32 8#u64, item (letters ".data") 3#u64 1#u32 1#u64,
   item (letters ".bss") 3#u64 8#u32 0#u64, item (letters ".text") 6#u64 1#u32 1#u64,
   item (letters ".data") 3#u64 1#u32 1#u64, item (letters ".bss") 3#u64 8#u32 0#u64]

theorem inputs :
    rows.map (fun i => (OutputNames.bytes i.called,i.flags.val,i.kind.val,i.align.val,i.room.val)) =
    PC.program.atoms.toList.map (fun a =>
      (CoreLink.letters a.data.name,a.data.flags,a.data.kind,a.data.align,a.data.size)) := by kernel_rfl

local instance : bald_layout_bin_names.Foreign Unit where
  function0 := bald_layout_default_names.small_name
  function1 := bald_layout_default_names.gnu_extra_output_name
  function2 := bald_layout_default_names.output_name
  function3 := fun _ => fail .undef

theorem named (i : Item) (m : i ∈ rows) : FromPair i ∧ gnu.Fit i := by
  have p := List.mem_map_of_mem (f := fun i : Item =>
    (OutputNames.bytes i.called,i.flags.val,i.kind.val,i.align.val,i.room.val)) m
  rw [inputs] at p
  obtain ⟨a,h,e⟩ := List.mem_map.mp p
  have eq : OutputNames.bytes i.called = CoreLink.letters a.data.name := (congrArg Prod.fst e).symm
  have okName : ∀ x ∈ rows,
      (∀ n ∈ [".ctors",".dtors"], OutputNames.dotted (LinkReserved.ascii n) (OutputNames.bytes x.called) = false) ∧
      Named.outputName (OutputNames.bytes x.called) = OutputNames.bytes x.called ∧
      x.look = x.flags ∧ x.flags.val &&& 16777216 = 0 := by decide +kernel
  obtain ⟨ordinary,fixed,same,flags⟩ := okName i m
  let policy : bald_layout_bin_names.OrphanNaming := ⟨true,false,false,false,false,false,true⟩
  have linked : OrphanNames.Linked Unit := ⟨rfl,rfl,rfl⟩
  have skip : (∃ n ∈ [".ctors",".dtors"], OutputNames.dotted (LinkReserved.ascii n) (OutputNames.bytes i.called) = true) →
      bald_layout_bin_names.is_crt_list_file (σ := Unit) (Slice.new _) = ok false := by
    rintro ⟨n,mem,yes⟩
    rw [ordinary n mem] at yes
    contradiction
  obtain ⟨s,call,bytes⟩ := OrphanNames.orphan_exact linked (Slice.new _) i.called policy rfl rfl skip
  have sameName : s = i.called := (Slice.eq_iff _ _).mpr
    (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) (bytes.trans fixed))
  subst s
  exact ⟨⟨a,h,Unit,inferInstance,Slice.new _,i.called,policy,linked,rfl,rfl,skip,eq,call⟩,
      ⟨by rw [same]; exact flags,
      by rw [same]; simp,.inr (by rw [same]; simp)⟩⟩

def first : OutSecs := ⟨false,.new _,[],⟨[]⟩⟩
open bald_layout_bin_serial bald_layout_merge_types

private def Small (x : Item) : Prop :=
  x.align.val = 1 ∧ x.room.val ≤ 8 ∧ x.flags.bv[10] = false

private theorem capacity (xs : List Place) (small : ∀ p ∈ xs, Small p.1) (n : Nat) :
    (RunPacking.pack n (xs.map (·.1.item))).2 ≤ n + 8 * xs.length := by
  induction xs generalizing n with
  | nil => simp [RunPacking.pack]
  | cons x xs ih =>
    obtain ⟨unit,space,_⟩ := small x (by simp)
    have bound := ih (fun p m => small p (by simp [m])) (n+x.1.room.val)
    simp [RunPacking.pack,Item.item,RunPacking.up,unit] at bound ⊢
    omega

private theorem tls (xs : List Place) (small : ∀ p ∈ xs, Small p.1)
    (b : BitVec 64) (zero : b[10] = false) :
    ((xs.map (·.1.flags.bv &&& spread.bv)).foldl (· ||| ·) b)[10] = false := by
  induction xs generalizing b with
  | nil => exact zero
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons]
    apply ih (fun p m => small p (by simp [m]))
    simp [zero,(small x (by simp)).2.2]

private theorem spreadTLS : StoreInput.spread.bv[10] = true := by decide +kernel

private theorem put {s : OutputSection} {x : Item} {past : List Place}
    (w : Awaits gnu.kind s past x) (small : ∀ p ∈ past, Small p.1)
    (few : past.length ≤ 6) (h : Small x) : ∃ o t, Serial false s x o t := by
  have size := capacity past small 0
  rw [← w.packed] at size
  change s.size.val ≤ _ at size
  have clear := congrArg (fun a : BitVec 64 => a[10]) w.flags
  simp only [BitVec.getElem_or,BitVec.getElem_and,tls past small (0#64) rfl,h.2.2,
    spreadTLS,Bool.and_true,Bool.or_false] at clear
  have mask : (s.flags ^^^ x.flags) &&& 1024#u64 = 0#u64 := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    show (s.flags.bv ^^^ x.flags.bv) &&& 1024#64 = 0#64
    ext i hi
    by_cases e : i = 10
    · subst i; simp [clear,h.2.2]
    · have z : (1024#64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat,show (1024#64).toNat = 2^10 by decide,Nat.testBit_two_pow]
        simp [Ne.symm e]
      simp [z]
  obtain ⟨mid,add,flagged⟩ := add_exact false s x.flags x.entsize
  have sz : mid.size = s.size := by rw [flagged.rest]
  obtain ⟨r,t,append,good⟩ := SectionAppend.append_exact mid x.kind x.align x.room x.power
  rw [ite_eq_left (by rw [sz,h.1]; simp [RunPacking.up]; have := h.2.1; omega)] at good
  obtain ⟨o,rfl,_⟩ := good
  refine ⟨o,t,?_⟩
  unfold Serial store
  simp only [Item.stored,flag_values.2.2.2.1,lift,bind_ok,mask,bne_self_eq_false,
    Bool.false_eq_true,ite_false,add,append]
  simp [core.result.Result.map_err]

private theorem fill {out : OutSecs} {past : List Place} (st : Stands gnu out past)
    (small : ∀ p ∈ past, Small p.1) (xs : List Item) (room : out.secs.val.length + xs.length < 2^32)
    (few : past.length + xs.length ≤ 6) (okRows : ∀ x ∈ xs, Small x ∧ gnu.Fit x) :
    ∃ last ps, Filled gnu (Serial false) out xs ps last := by
  induction xs generalizing out past with
  | nil => exact ⟨_,_,.nil out⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room few
    obtain ⟨hx,fit⟩ := okRows x (by simp)
    obtain ⟨i,mid,s,get,found⟩ := gnu_rule.finds out past x st (by omega) fit
    obtain ⟨o,t,write⟩ := put found.waits (fun p m => small p (List.mem_filter.mp m).1)
      (le_trans (List.length_filter_le _ _) (by omega)) hx
    let j := UScalar.cast .Usize i
    have idx : OutputSectionId.index i = ok j := rfl
    have at_ : mid.secs.val[j.val]? = some s := by simpa [j] using found.here
    obtain ⟨next,len,_⟩ := next_stands gnu_rule st (by omega) fit get idx at_ (serial_puts _ _ _ _ write)
    obtain ⟨last,ps,rest⟩ := ih next (by
      intro p m
      rcases List.mem_append.mp m with m|m
      · exact small p m
      · obtain rfl := List.mem_singleton.mp m; exact hx)
      (by omega) (by simp; omega) (fun y m => okRows y (by simp [m]))
    exact ⟨last,_,.cons get idx at_ write rest⟩

theorem serial : ∃ last ps, Filled gnu (Serial false) first rows ps last := by
  have start : Start first := ⟨rfl,rfl,rfl⟩
  have small : ∀ x ∈ rows, x.align.val = 1 ∧ x.room.val ≤ 8 ∧ x.flags.bv[10] = false := by decide +kernel
  exact fill (start_stands start) (by simp) rows (by decide) (by decide)
    fun x m => ⟨small x m,(named x m).2⟩

theorem exists_bins : ∃ last ps, Bins last ∧ Filled gnu (Serial false) first rows ps last := by
  obtain ⟨last,ps,run⟩ := serial
  exact ⟨last,ps,⟨first,rows,ps,⟨rfl,rfl,rfl⟩,by decide,named,run⟩,run⟩

#print axioms inputs
#print axioms named
#print axioms serial
#print axioms exists_bins
end DriverNoInterpreter.Pair
