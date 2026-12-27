import DriverPcHostsFiles

/-! The projected interface of bin_impl after classification. No choice of
output id, host or placement offset occurs in the input projection. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open StoreInput StoreGnu StoreLink SerialRows
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcHosts
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem Call.unique {out rows n x i o mid temp n' x' i' o' mid' temp'}
    (a : Call out rows n x i o mid temp) (b : Call out rows n' x' i' o' mid' temp')
    {file} (same : input file n x = input file n' x') :
    mid = mid' ∧ temp = temp' ∧ i = i' ∧ o = o' := by
  simp only [input,Prod.mk.injEq,true_and] at same
  obtain ⟨num,nm,flags,kind,stride,alignment,size⟩ := same
  have names : x.called = x'.called := (Slice.eq_iff _ _).mpr
    (List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) nm)
  have fl : x.flags = x'.flags := UScalar.eq_of_val_eq flags
  have ty : x.kind = x'.kind := UScalar.eq_of_val_eq kind
  have st : x.stored = x'.stored := by
    unfold Item.stored
    rw [fl,ty,show x.entsize = x'.entsize from UScalar.eq_of_val_eq stride,
      show x.align = x'.align from UScalar.eq_of_val_eq alignment,
      show x.room = x'.room from UScalar.eq_of_val_eq size]
  obtain ⟨m,j,s,t,get,idx,at_,put,w,em⟩ := a.actual
  obtain ⟨m',j',s',t',get',idx',at',put',w',em'⟩ := b.actual
  rw [names,fl,ty] at get
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (DefaultStage.inj (get.symm.trans get'))
  obtain rfl := DefaultStage.inj (idx.symm.trans idx')
  obtain rfl := Option.some.inj (at_.symm.trans at')
  rw [st] at put
  obtain ⟨eo,rfl⟩ := Prod.mk.inj (DefaultStage.inj (put.symm.trans put'))
  obtain rfl := core.result.Result.Ok.inj eo
  rw [show n = n' from UScalar.eq_of_val_eq num] at w
  exact ⟨em.trans em'.symm,DefaultStage.inj (w.symm.trans w'),rfl,rfl⟩

theorem Walk.unique {out rows es last final es' last' final'}
    (a : Walk out rows es last final) (b : Walk out rows es' last' final')
    {file} (same : inputs file es = inputs file es') : last = last' ∧ final = final' := by
  induction a generalizing es' last' final' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp [inputs] at same
  | cons c _ ih =>
    cases b with
    | nil => simp [inputs] at same
    | cons d rest =>
      simp only [inputs,List.filterMap_cons,Option.map_some,List.cons.injEq] at same
      obtain ⟨rfl,rfl,_,_⟩ := c.unique d same.1
      exact ih rest same.2

def blank (n : Std.Usize) : Slice Placement :=
  .from (List.replicate n.val ⟨bald_layout_placement.DROPPED,0#u64⟩)
    (by rw [List.length_replicate]; scalar_tac)

theorem counts : Relr.Elf.number PC.first 60 2 = 8 ∧ Relr.Elf.number LinkShared.second 60 2 = 6 ∧
    Relr.Elf.number PC.first 60 2 + Relr.Elf.number LinkShared.second 60 2 < 8192 := by decide +kernel

/-- The original ELF section counts, and precisely the selected input
fields supplied to the six serial operations. -/
def Run (p : SystemLink.Meaning.Selection) (last : OutSecs) (tables : List (Slice Placement)) : Prop :=
  ∃ es fs mid u v, inputs 0 es = ((p.atoms.toList.filter (·.file == 0)).map source) ∧
    inputs 1 fs = ((p.atoms.toList.filter (·.file == 1)).map source) ∧
    p.atoms.toList.map source = inputs 0 es ++ inputs 1 fs ∧
    Walk initial (blank 8#usize) es mid u ∧ Walk mid (blank 6#usize) fs last v ∧ tables = [u,v]

theorem Run.unique {p a b rows rows'} (h : Run p a rows) (k : Run p b rows') :
    a = b ∧ rows = rows' := by
  obtain ⟨_,_,_,_,_,l,r,_,x,y,rfl⟩ := h
  obtain ⟨_,_,_,_,_,l',r',_,x',y',rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := x.unique x' (l.trans l'.symm)
  obtain ⟨rfl,rfl⟩ := y.unique y' (r.trans r'.symm)
  exact ⟨rfl,rfl⟩

def Tables (last : OutSecs) (tables : List (Slice Placement)) : Prop :=
  Files gnu initial [left,right] last tables ∧
  Laid gnu last (([left,right].flatMap stored).map fun e => (e.1,e.2.1.val,e.2.2.val)) ∧
  ∀ (file : Nat) es, [left,right][file]? = some es → ∀ n x i o, (n,some (x,i,o)) ∈ es →
    ∃ rows p, tables[file]? = some rows ∧ rows.val[n.val]? = some p ∧ Says p i o

theorem serial : ∃ last tables, Run PC.program last tables ∧ State last finalRows ∧ Tables last tables := by
  obtain ⟨mid,u,st,a⟩ := fileA (blank 8#usize) (by simp [blank])
  obtain ⟨last,v,end_,b⟩ := fileB st (blank 6#usize) (by simp [blank])
  have runs : Files gnu initial [left,right] last [u,v] := .cons a.filed (.cons b.filed (.nil _))
  refine ⟨last,[u,v],⟨left,right,mid,u,v,by kernel_rfl,by kernel_rfl,feed,a,b,rfl⟩,end_,runs,?_⟩
  exact serial_exact gnu_rule runs ⟨start.secs,rfl,rfl⟩
    (by simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]; decide)
    (by decide) (fun e m => (ordinaryInputs e m).2.2.2.2.2)

theorem Run.exact {out rows} (r : Run PC.program out rows) : State out finalRows ∧ Tables out rows := by
  obtain ⟨_,_,s,t⟩ := serial
  obtain ⟨rfl,rfl⟩ := r.unique s
  exact t

#print axioms Call.unique
#print axioms Walk.unique
#print axioms counts
#print axioms Run.unique
#print axioms serial
#print axioms Run.exact
end DriverPcHosts
