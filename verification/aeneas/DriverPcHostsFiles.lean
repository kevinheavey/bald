import DriverPcHostsPlace
import DriverPcHostsNames

/-! Serial GNU binning on the original contributions. The placement
tables are indexed by the ELF section number, including the gap for
a.o's relocation section. No output indices are passed into lookup. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open OutputLookup StoreInput StoreGnu StoreLink SerialRows
namespace DriverPcHosts
open DriverPcWritable (code datum tail)
open LinkReference.Equivalence.DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def text (size : Std.U64) : Item :=
  ⟨code.name,6#u64,6#u64,1#u32,1#u32,0#u64,1#u64,size,(0,0),0,by decide,rfl⟩
def data : Item := ⟨datum.name,3#u64,3#u64,1#u32,1#u32,0#u64,1#u64,1#u64,(0,0),0,by decide,rfl⟩
def bss : Item := ⟨tail.name,3#u64,3#u64,8#u32,8#u32,0#u64,1#u64,0#u64,(0,0),0,by decide,rfl⟩

def left : List SerialRows.Step := [
  (1#usize,some (text 8#u64,0#u32,0#u64)),(3#usize,some (data,1#u32,0#u64)),(4#usize,some (bss,2#u32,0#u64))]
def right : List SerialRows.Step := [
  (1#usize,some (text 1#u64,0#u32,8#u64)),(2#usize,some (data,1#u32,1#u64)),(3#usize,some (bss,2#u32,0#u64))]

def source (a : SystemLink.Atom) :=
  (a.file,a.data.index,LinkReserved.ascii a.data.name,a.data.flags,a.data.kind,a.data.stride,a.data.align,a.data.size)

def input (file : Nat) (n : Std.Usize) (x : Item) :=
  (file,n.val,OutputNames.bytes x.called,x.flags.val,x.kind.val,x.entsize.val,x.align.val,x.room.val)

def inputs (file : Nat) (es : List SerialRows.Step) :=
  es.filterMap fun e => e.2.map fun s => input file e.1 s.1

/-- The source side of every call, including zero lengths. -/
theorem feed : PC.program.atoms.toList.map source = inputs 0 left ++ inputs 1 right := by
  kernel_rfl

theorem ordinaryInputs : ∀ e ∈ [left,right].flatMap stored,
    e.1.look = e.1.flags ∧ e.1.seen = e.1.kind ∧ e.1.flags.val &&& 16 = 0 ∧
    e.1.flags.val &&& 16777216 = 0 ∧ e.1.flags.val &&& 128 = 0 ∧ gnu.Fit e.1 := by
  simp only [left,right,stored,List.flatMap_cons,List.flatMap_nil,List.filterMap_cons,
    List.filterMap_nil,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq]
  unfold StoreGnu.gnu
  decide +kernel

def added (x : Item) := changed (fresh x) x
def aText := added (text 8#u64)
def aData := added data
def aBss := added bss
def firstRows := [aText,aData,aBss]
def finalRows := [changed aText (text 1#u64),changed aData data,changed aBss bss]

/-- Consecutive actual calls, with the output of each fed to its successor. -/
inductive Walk : OutSecs → Slice Placement → List SerialRows.Step → OutSecs → Slice Placement → Prop
  | nil (out rows) : Walk out rows [] out rows
  | cons {out rows n x i o mid temp es last final} :
      Call out rows n x i o mid temp → Walk mid temp es last final →
      Walk out rows ((n,some (x,i,o)) :: es) last final

theorem Walk.filed {out rows es last final} (h : Walk out rows es last final) :
    Filed gnu out rows es last final := by
  induction h with
  | nil => exact .nil _ _
  | cons c _ ih => exact c.then_ ih

theorem fileA (rows : Slice Placement) (room : 4 < rows.val.length) :
    ∃ out after, State out firstRows ∧ Walk initial rows left out after := by
  have a := first start (text 8#u64) 0#u32 (.inr rfl) rfl (by decide) (by decide) rfl rfl
  obtain ⟨m,u,s,lu,c⟩ := put (rows := rows) (old := fresh (text 8#u64)) a rfl (.inr rfl)
    rfl rfl rfl rfl rfl rfl (by decide) 1#usize (by change 1 < _; omega)
  change State m [aText] at s
  have b := first s data 1#u32 (.inl rfl) rfl (by decide) (by decide) (by decide) rfl
  obtain ⟨p,v,t,lv,d⟩ := put (rows := u) (old := fresh data) b rfl (.inl rfl)
    rfl rfl rfl rfl rfl rfl (by decide) 3#usize (by change 3 < _; omega)
  change State p [aText,aData] at t
  have e := first t bss 2#u32 (.inl rfl) rfl (by decide) (by decide) (by decide) rfl
  obtain ⟨q,w,r,_,f⟩ := put (rows := v) (old := fresh bss) e rfl (.inl rfl)
    rfl rfl rfl rfl rfl rfl (by decide) 4#usize (by change 4 < _; omega)
  exact ⟨q,w,r,.cons c (.cons d (.cons f (.nil ..)))⟩

theorem fileB {out} (st : State out firstRows) (rows : Slice Placement) (room : 3 < rows.val.length) :
    ∃ last after, State last finalRows ∧ Walk out rows right last after := by
  have a := again st (text 1#u64) 0#u32 rfl (by decide) (by decide)
  obtain ⟨m,u,s,lu,c⟩ := put (rows := rows) (old := aText) a rfl (.inr rfl)
    rfl rfl rfl rfl rfl rfl (by decide) 1#usize (by change 1 < _; omega)
  have b := again s data 1#u32 rfl (by decide) (by decide)
  obtain ⟨p,v,t,lv,d⟩ := put (rows := u) (old := aData) b rfl (.inl rfl)
    rfl rfl rfl rfl rfl rfl (by decide) 2#usize (by change 2 < _; omega)
  have e := again t bss 2#u32 rfl (by decide) (by decide)
  obtain ⟨q,w,r,_,f⟩ := put (rows := v) (old := aBss) e rfl (.inl rfl)
    rfl rfl rfl rfl rfl rfl (by decide) 3#usize (by change 3 < _; omega)
  exact ⟨q,w,r,.cons c (.cons d (.cons f (.nil ..)))⟩

#print axioms feed
#print axioms ordinaryInputs
#print axioms Walk.filed
#print axioms fileA
#print axioms fileB
end DriverPcHosts
