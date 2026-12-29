import DriverIpltRelaRecords
import DriverRelaResolversOrder
import IpltSlots
import LoopRounds
import SharedTypes

/-! The active x86-64 write_iplt path, up to the operands of put.
The loop is a projection of the Rust source. Its slice iterator, enumerate
adapter and Igot.record are the Aeneas operations. -/
open Aeneas Aeneas.Std Result bald_iplt_table bald_got_key
open Relr.Dynamic DriverIpltRela
namespace DriverRelaResolvers

abbrev Items := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U64)
abbrev Rows := List bald_elf_abi.Rela

def next := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorSliceIter Std.U64)

def step (g : Igot) (state : Items × Rows) :
    Result (ControlFlow (Items × Rows) Rows) := do
  let (item,it) ← next state.1
  match item with
  | none => ok (.done state.2.reverse)
  | some (i,r) =>
    let row ← g.record i 37#u32 r
    ok (.cont (it,row :: state.2))

def writer (g : Igot) (rs : Slice Std.U64) : Result Rows := do
  let iter ← core.slice.Slice.iter rs
  let it ← core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.traits.iterator.IteratorSliceIter Std.U64) iter
  Aeneas.Std.loop (step g) (it,[])

private theorem rounds (g : Igot) (word : g.word.val = 8) (s : Slice Std.U64)
    (room : g.address.val + 8*s.val.length ≤ 2^64)
    (rs : List Std.U64) (i : Std.Usize) (acc : Rows) (rest : s.val.drop i.val = rs) :
    ∃ rows, Aeneas.Std.loop (step g) (⟨⟨s,i.val⟩,i⟩,acc) = ok rows ∧
      rows.map fields = acc.reverse.map fields ++
        (rs.zipIdx i.val).map fun (r,j) => Emit.Mir.fields (.iplt g.address.val j r.val) := by
  induction rs generalizing i acc with
  | nil =>
    refine ⟨acc.reverse,LoopRounds.last ?_,by simp⟩
    simp only [step,next,core.iter.adapters.enumerate.IteratorEnumerate.next,
      LoopRounds.noItem s i.val rest,bind_ok,uncurry]
  | cons r rs ih =>
    obtain ⟨item,tail,_⟩ := LoopRounds.item s i.val r rs rest
    have lt : i.val < s.val.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at rest
      contradiction
    have wide := s.property
    obtain ⟨j,add,_,inc⟩ := Straight.plusSize i 1#usize (by simp; omega)
    change j.val = i.val + 1 at inc
    have fits : g.address.val+i.val*g.word.val < 2^64 := by rw [word]; omega
    obtain ⟨row,a,run,slot,offset,info,addend⟩ := IpltRecords.record_exact g i 37#u32 r fits
    obtain ⟨a',slot',addr⟩ := IpltRecords.slot_exact g i fits
    obtain rfl : a = a' := by simpa using slot.symm.trans slot'
    have bytes : fields row = Emit.Mir.fields (.iplt g.address.val i.val r.val) := by
      rw [fields,offset,addr,word,info,addend]
      rfl
    obtain ⟨rows,ran,eq⟩ := ih j (row :: acc) (by rw [inc]; exact tail)
    refine ⟨rows,Eq.trans (LoopRounds.more ?_) ran,?_⟩
    · simp only [step,next,core.iter.adapters.enumerate.IteratorEnumerate.next,
        item,bind_ok,uncurry,add,run,inc]
    · simp only [eq,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.singleton_append,bytes,inc,List.zipIdx_cons]

theorem enumerated (g : Igot) (word : g.word.val = 8) (s : Slice Std.U64)
    (room : g.address.val + 8*s.val.length ≤ 2^64) :
    ∃ rows, writer g s = ok rows ∧
      rows.map fields = (DriverIpltRela.requests g.address.val (s.val.map (·.val))).map Emit.Mir.fields := by
  obtain ⟨rows,ran,eq⟩ := rounds g word s room s.val 0#usize [] (by simp)
  refine ⟨rows,?_,?_⟩
  · simp [writer,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] at ran ⊢
    exact ran
  simpa [DriverIpltRela.requests,List.indexed,List.indexedFrom,List.zipIdx_map,Function.comp_def] using eq

#print axioms enumerated
end DriverRelaResolvers
