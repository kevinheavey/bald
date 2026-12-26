import BinRows
import DynOrderInputs

/-! Stage 83 gives distinct keys even when different classes share a name. -/
open Aeneas Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection)
open StoreInput StoreLink StoreGnu OutputLookup
namespace BinRows

def orderKey (s : OutputSection) := OrderInputs.key (bytes s.name) s.flags.val s.sh_type.val

theorem orderKeys {last : OutSecs} {all : List Place} (laid : Laid gnu last all) :
    (last.secs.val.map orderKey).Nodup := by
  have distinct : (last.secs.val.map (keyOf true)).Nodup := laid_nodup laid
  rw [List.Nodup,List.pairwise_map] at distinct ⊢
  refine distinct.imp fun {s t} ne same => ne ?_
  change orderKey s = orderKey t at same
  simp only [orderKey,OrderInputs.key,Prod.mk.injEq] at same
  have flags : s.flags &&& apart = t.flags &&& apart := by
    rw [UScalar.eq_equiv,UScalar.val_and,UScalar.val_and]
    exact same.2.1
  have kind : cls s.flags s.sh_type = cls t.flags t.sh_type := by
    have eq {x y k : Nat} (e : (x == k) = (y == k)) : decide (x = k) = decide (y = k) := by
      rw [decide_eq_decide]
      simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp e
    rw [cls,cls,Class.mk.injEq]
    exact ⟨flags,eq same.2.2.1,eq same.2.2.2⟩
  unfold keyOf
  rw [bytes_inj same.1,kind]

theorem orderBins {last : OutSecs} {all : List Place} (laid : Laid gnu last all) :
    OrderInputs.Bins (last.secs.val.map orderKey) (last.secs.val.map (·.align.val)) := by
  refine ⟨orderKeys laid,fun a mem => ?_⟩
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
  rw [(laid.holds k s f).align]
  refine OrderInputs.maxPower Nat.isPowerOfTwo_one fun x h => ?_
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,e⟩ := p.1.power
  exact ⟨i,e⟩

#print axioms orderBins
#print axioms orderKeys
end BinRows
