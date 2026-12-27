import StoreGnu
import SerialRows

/-! The scriptless branch of bin_impl calls get_default_sec. Recover the
entire record created on a miss, including the bits absent from Fresh. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_script_types (OutSecs)
open OutputLookup StoreInput StoreGnu
namespace DriverPcHosts

def initial : OutSecs := ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩

structure State (out : OutSecs) (ss : List OutputSection) : Prop where
  plain : out.append_descriptions = false
  table : Table out
  secs : out.secs.val = ss

theorem start : State initial [] := by
  refine ⟨rfl,⟨fun n => ?_,?_⟩,?_⟩ <;> simp [initial,bound]

def fresh (x : Item) : OutputSection :=
  ⟨x.called,x.flags,x.kind,none,1#u64,0#u64,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,true,0#u8,0#u8⟩

theorem init (x : Item) :
    bald_layout_section_init.empty_section x.called x.flags x.kind = ok (fresh x) := by
  unfold bald_layout_section_init.empty_section bald_layout_section_init.empty_section_owned
  simp only [core.convert.IntoFrom.into,BoxSlice.Insts.CoreConvertFromShared0Slice.from,bald_address_domains.Lma.new,
    bald_address_domains.FileOffset.new,bind_ok,bald_output_section_bits.HostedInputs.NONE,
    bald_output_section_bits.BackendMetadata.NONE,bald_output_section_bits.ScriptInputPolicy.NONE]
  rfl

private theorem mask : bald_layout_script_types.NAMED_FLAGS = ok 2415920135#u64 := by
  unfold bald_layout_script_types.NAMED_FLAGS bald_elf_types.SHF_ALLOC bald_elf_types.SHF_WRITE bald_elf_types.SHF_EXECINSTR bald_elf_types.SHF_TLS
  rw [Straight.shl _ 0#i32 (by decide),Straight.shl _ 1#i32 (by decide),Straight.shl _ 2#i32 (by decide),Straight.shl _ 10#i32 (by decide)]
  simp only [lift,bind_ok,show bald_elf_types.SHF_EXCLUDE = 2147483648#u64 by simp [global_simps]]
  rfl

variable {out : OutSecs} {ss : List OutputSection}

def Look (out : OutSecs) (x : Item) (i : Std.U32) (ts : List OutputSection) : Prop :=
  ∃ mid, out.get_default_sec x.called x.flags x.kind = ok (i,mid) ∧
    gnu.get out x = ok (i,mid) ∧ State mid ts

theorem first (st : State out ss) (x : Item) (i : Std.U32)
    (flags : x.flags = 3#u64 ∨ x.flags = 6#u64) (look : x.look = x.flags)
    (kind : typed x.called x.kind = x.kind) (room : ss.length + 1 < 2^32)
    (missing : ss.findIdx? (named x.called) = none) (idx : i.val = ss.length) :
    Look out x i (ss ++ [fresh x]) := by
  rw [← st.secs] at room idx missing ⊢
  have gone : bound out x.called = none := by
    have h := st.table.first x.called
    rw [missing] at h
    simpa using h
  obtain ⟨a,isA,av⟩ := next_id out.secs (by omega)
  have ai : a = i := UScalar.eq_of_val_eq (av.trans idx.symm)
  subst a
  have f : out.by_name.find? (·.1 = x.called) = none := by simpa [bound] using gone
  have fl : x.flags &&& 2415920135#u64 = x.flags := by rcases flags with e|e <;> rw [e] <;> decide
  obtain ⟨v,isV,vv⟩ := Straight.result (alloc.vec.Vec.push_spec out.secs (fresh x) (by scalar_tac))
  let mid := {out with secs := v, by_name := (x.called,i) :: out.by_name}
  have add : out.bound_or_added x.called x.flags x.kind = ok ((i,true),mid) := by
    unfold OutSecs.bound_or_added
    simp only [isA,bind_ok,bald_layout_script_types.bound_or,OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq,f]
    simp [mask,fl,init,isV,lift,mid]
  obtain ⟨j,t,call,h⟩ := bound_new out _ x.flags x.kind st.table room gone
  obtain ⟨_,rfl⟩ := Prod.mk.inj (show ((j,true),t) = ((i,true),mid) by simpa using call.symm.trans add)
  have run : out.get_or_add true x.called x.flags x.kind = ok (i,mid) := by
    unfold OutSecs.get_or_add
    simp only [typed_run,kind,bind_ok,hashbrown_1.map.HashMap.len,OutSecs.primary_section,f,
      Option.map_none,add,ite_true,ite_self]
    rfl
  exact ⟨mid,by simpa only [OutSecs.get_default_sec,st.plain,Bool.false_eq_true,ite_false] using run,
    by change out.get_or_add true x.called x.look x.kind = _; rwa [look],st.plain,h.table,vv⟩

theorem again (st : State out ss) (x : Item) (i : Std.U32)
    (look : x.look = x.flags) (room : ss.length + 1 < 2^32)
    (hit : ss.findIdx? (takes true x.called (cls x.flags (typed x.called x.kind))) = some i.val) :
    Look out x i ss := by
  rw [← st.secs] at room hit
  have p := get_exact true out x.called x.flags x.kind st.table room
  unfold Picks at p
  rw [hit] at p
  obtain ⟨j,run,eq⟩ := p
  have ji : j = i := UScalar.eq_of_val_eq eq
  subst j
  exact ⟨out,by simpa only [OutSecs.get_default_sec,st.plain,Bool.false_eq_true,ite_false] using run,
    by change out.get_or_add true x.called x.look x.kind = _; rwa [look],st⟩

#print axioms start
#print axioms init
#print axioms first
#print axioms again
end DriverPcHosts
