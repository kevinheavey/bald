import LinkKeyRebase
import LinkSlotRows

/-! Read the occurrences in file-slot order, after the owning shard
of each name has published its number. Distinct names can appear in
any order and a name can occur more than once. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types LinkReference.Slots
namespace LinkReference.Keys
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {t : Table} {xs : List Occurrence}

theorem published (valid : ∀ x ∈ xs, ∃ id, Numbered t x id) :
    ∃ ids, xs.mapM (publish t) = ok ids ∧ xs.mapM (lookup t) = ok (ids.map some) ∧
      ids.length = xs.length ∧
      ∀ (off : Nat) (x : Occurrence) (id : Std.U32), xs[off]? = some x → Numbered t x id → ids[off]? = some id := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨id,num⟩ := valid x List.mem_cons_self
    obtain ⟨write,read⟩ := agreement num
    obtain ⟨ids,rest,more,len,atIdx⟩ := ih (fun y m => valid y (List.mem_cons_of_mem _ m))
    refine ⟨id :: ids,?_,?_,by simp [len],?_⟩
    · simp only [List.mapM_cons,write,rest,bind_tc_ok]
      rfl
    · simp only [List.mapM_cons,read,more,bind_tc_ok,List.map_cons]
      rfl
    intro off y j hit spec
    cases off with
    | zero =>
      simp at hit
      subst y
      have same : id = j := by simpa using write.symm.trans (agreement spec).1
      simp [same]
    | succ off => exact atIdx off y j (by simpa using hit) spec

def install (c : FileSymbolContext) (f : Std.Usize) (row : Slice GlobalId) : FileSymbolContext :=
  { c with resolution := { c.resolution with file_globals := c.resolution.file_globals.set f row } }

def Supplies (wide : Bool) (c : FileSymbolContext) (o : ObjectFile) (f i : Std.Usize)
    (id : GlobalId) (ty : Std.U8) (want : Pair) : Prop :=
  (swept c id = true ∧ want = (0#u64,2#u8)) ∨
  ∃ g v flags, Live c id g v ∧ ty ≠ 6#u8 ∧ LinkReference.Slots.Static c o f i g.def v flags ∧ want = (v,wideFlag wide v flags)

structure Ready (wide : Bool) (t : Table) (c : FileSymbolContext) (o : ObjectFile) (f : Std.Usize)
    (xs : List Occurrence) (want : Nat → Pair) : Prop where
  length : o.first_global.val + xs.length = o.symbols.val.length
  entry : ∀ (off : Nat) (x : Occurrence), xs[off]? = some x →
    ∃ a id, o.symbols.val[o.first_global.val + off]? = some a ∧
      a.st_info &&& 15#u8 ≠ 3#u8 ∧ Numbered t x id ∧
      ∀ i : Std.Usize, i.val = o.first_global.val + off →
        Supplies wide c o f i id (a.st_info &&& 15#u8) (want i.val)

private theorem supplied {c : FileSymbolContext} {o : ObjectFile} {wide : Bool} {i : Std.Usize}
    {id : GlobalId} {ty : Std.U8} {want : Pair} (f : Std.Usize) (row : Slice GlobalId)
    (h : Supplies wide c o f i id ty want) :
    global_slot wide false (install c f row) (f,o) i id (ty,false) = ok want := by
  change global_slot wide false c (f,o) i id (ty,false) = ok want
  rcases h with ⟨dead,rfl⟩ | ⟨g,v,flags,live,ty,normal,rfl⟩
  · exact discarded wide dead
  · exact assign wide live ty normal

theorem rows {wide : Bool} {c : FileSymbolContext} {o : ObjectFile} {f : Std.Usize}
    {want : Nat → Pair} (ready : Ready wide t c o f xs want)
    (file : f.val < c.resolution.file_globals.val.length) :
    ∃ row : Slice GlobalId, xs.mapM (publish t) = ok row.val ∧
      xs.mapM (lookup t) = ok (row.val.map some) ∧ Rows wide (install c f row) f o row want := by
  have length := ready.length
  have valid : ∀ x ∈ xs, ∃ id, Numbered t x id := by
    intro x m
    obtain ⟨off,h⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,id,_,_,num,_⟩ := ready.entry off x h
    exact ⟨id,num⟩
  obtain ⟨ids,run,read,len,atIdx⟩ := published valid
  let row : Slice GlobalId := .from ids (by have := o.symbols.property; omega)
  have view : row.val = ids := Slice.from_val ..
  refine ⟨row,by rw [view,run],by rw [view,read],?_,?_⟩
  · simp [install,file]
  intro i first inside
  let off := i.val - o.first_global.val
  have within : off < xs.length := by unfold off; omega
  have pos : i.val = o.first_global.val + off := by unfold off; omega
  have hit := List.getElem?_eq_getElem within
  obtain ⟨a,id,sym,ty,num,h⟩ := ready.entry off _ hit
  exact ⟨a,id,by rw [pos,sym],by rw [view]; exact atIdx off _ id hit num,ty,supplied f row (h i pos)⟩

theorem assigned {wide : Bool} {c : FileSymbolContext} {o : ObjectFile} {f : Std.Usize}
    {want : Nat → Pair} (ready : Ready wide t c o f xs want)
    (file : f.val < c.resolution.file_globals.val.length)
    (vs : Slice SymbolValue) (fs : Slice (Option Std.U8))
    (vl : vs.val.length = o.symbols.val.length) (fl : fs.val.length = o.symbols.val.length) :
    ∃ row : Slice GlobalId, ∃ vs' fs', xs.mapM (publish t) = ok row.val ∧
      xs.mapM (lookup t) = ok (row.val.map some) ∧
      assign_globals wide false (BuiltinFn _ _) (install c f row) (f,o) o.first_global
        vs fs (fun _ => ok ()) = ok (vs',fs') ∧
      Written vs vs' o.first_global.val (fun i => (want i).1) ∧
      Written fs fs' o.first_global.val (fun i => some (want i).2) := by
  obtain ⟨row,run,read,route⟩ := rows ready file
  obtain ⟨vs',fs',call,values,flags⟩ := fill route (by have := ready.length; omega) vs fs vl fl
  exact ⟨row,vs',fs',run,read,call,values,flags⟩

end LinkReference.Keys
