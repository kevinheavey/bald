import LinkLocalCells

/-! Compute a target for a reference to a local definition, using the
original input symbol number and the generated symbol and value readers.
The address and size come from the same decoded record. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkPlan LinkObjects LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Extracted
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private def destination (address size : Std.U64) : Destination :=
  ⟨address,size,false,none,none,none,false,false,false,false,false,none,none⟩

def find (j : Job) (l : Layout) (idx : Nat) (b : ByteArray) (f : FileInfo) (i : Nat) :
    Result Destination := do
  let obj := source b f
  let n : Std.Usize := scalar i
  let s ← Slice.index_usize obj.symbols n
  let v ← Locals.value (fileLayout j l idx f) 0#usize obj n
  ok (destination v s.st_size)

variable {r : Request} {j : Job} {out b : ByteArray} {ms : List ByteArray}
  {idx : Nat} {f : FileInfo} {l : Layout} {a : Site}

theorem read_value {i : Std.Usize} {v : Std.U64} {sym}
    (row : (source b f).symbols.val[i.val]? = some sym)
    (run : Locals.value (fileLayout j l idx f) 0#usize (source b f) i = ok v) :
    ∃ t, find j l idx b f i.val = ok t ∧ t.address = v := by
  have ix : (scalar i.val : Std.Usize) = i := by
    apply UScalar.eq_of_val_eq
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt i.bv.isLt)
  refine ⟨destination v sym.st_size,?_,rfl⟩
  simp [find,ix,Slice.index_usize,row,run]

theorem found (ready : prepare r = .ok j) (image : Implements j l out)
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    {n : Std.U32} {sym : Objects.Symbol} (valid : n.val < Batch.count f)
    (slot : f.symbols[n.val]? = some sym) (loc : sym.binding = 0)
    (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some (localKey idx n.val)) (weak : a.weakUndef = weakZero sym) :
    ∃ t, find j l idx b f n.val = ok t ∧
      Addressed t a.kind (place l (oracle j.source.input) a).target := by
  obtain ⟨_,win,assigned⟩ := local_address ready image archive member read slot loc live named weak
  let d := fromSymbol idx n.val sym
  let ctx := fileLayout j l idx f
  let obj := source b f
  let i : Std.Usize := scalar n.val
  have ix : i.val = n.val := by
    have fits := (Nat.lt_min.mp valid).1
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))
  have rows := tables read
  obtain ⟨s,key,decoded,same,field,_⟩ := Binding.read_projected size read slot
  have row : obj.symbols.val[i.val]? = some (symbol s) := by
    rw [ix]
    exact loaded decoded valid
  have result : ∃ v, Locals.value ctx 0#usize obj i = ok v ∧ v.val = target l d := by
    rcases assigned with ⟨abs,eq⟩ | ⟨nz,inside,range⟩
    · change target l d = _ at eq
      rw [eq]
      exact absoluteRead same row rfl abs (by decide) (by rw [ix]; exact Nat.le_of_lt_succ n.hmax)
    · change (atId l (sym.sect + LinkIndex.stride * idx)).address + sym.value + sym.size < _ at range
      have active : Eager.retained j idx sym.sect := by
        have retained := retains_target ready live named win
        obtain ⟨_,_,_,_,span⟩ := local_winner ready archive member read slot win
        rcases span with abs | ⟨sec,atSec,within⟩
        · unfold inputAbs at abs
          have limit := rows.2.1
          omega
        obtain ⟨_,p,mem,_,id,_⟩ :=
          section_target ready image archive member read atSec nz within retained
        exact List.any_eq_true.mpr ⟨p,mem,beq_iff_eq.mpr id⟩
      exact ordinary same row rfl (by rw [ix]; exact field) nz (Nat.lt_trans inside rows.2.1)
        (active_placement ready image active inside rows.2.1 (by omega))
        (Nat.lt_of_le_of_lt (Nat.le_add_right ..) range)
  obtain ⟨v,run,addr⟩ := result
  have lookup : Slice.index_usize obj.symbols i = ok (symbol s) := by simp [Slice.index_usize,row]
  refine ⟨destination v s.size,?_,by simp [destination],rfl,?_⟩
  · unfold find
    dsimp only
    rw [lookup,bind_ok,run,bind_ok]
    rfl
  · rw [lookup_oracle] at win
    have result : (place l (oracle j.source.input) a).target = targetFor l a.kind d := by
      simp only [place,named,win,Option.bind_some,Option.map_some,Option.getD_some]
      rfl
    rw [result]
    cases test : a.kind.isSize <;>
      simp [targetFor,LinkRepair.Extracted.operandValue,destination,test,addr,same.size,d,fromSymbol]

end LinkReference.LocalValue
