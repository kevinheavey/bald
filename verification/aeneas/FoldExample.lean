import PeFolds

/-! Three sections, of which the first two are equal. The second is the more aligned one. -/
open Aeneas Aeneas.Std Result bald_pe_icf_refine bald_par
namespace FoldExample

def node (i : Std.U32) : bald_pe_icf_types.Node := ⟨⟨i,0#u32⟩,⟨0#u32,0#u32⟩⟩
def nodes : Slice bald_pe_icf_types.Node := .from [node 0#u32,node 1#u32,node 2#u32] (by simp; scalar_tac)
def classes : Slice Std.U32 := .from [0#u32,0#u32,2#u32] (by simp; scalar_tac)
def word (w : Std.U64) : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64) := (w,id)

def align : Nat → Nat
  | 0 => 1
  | 1 => 17
  | _ => 4

/-- The first class has the alignment 17 and the member 1. The third section is alone in its class. -/
def best : Slice (core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)) := .from [word 77309411326#u64,word 0#u64,word 0#u64] (by simp; scalar_tac)

theorem strongest : PeFolds.Strongest align classes.val (best.val.map (·.1)) := by
  have member (i c : Nat) (h : (classes.val[i]?).map (·.val) = some c) : (i = 0 ∧ c = 0) ∨ (i = 1 ∧ c = 0) ∨ (i = 2 ∧ c = 2) := by
    match i with
    | 0 | 1 | 2 => simp [classes] at h; omega
    | i+3 => simp [classes] at h
  intro c w hw
  match c with
  | 0 =>
    obtain rfl : 77309411326#u64 = w := by simpa [best,word] using hw
    rw [ite_eq_right (by decide)]
    refine ⟨1,by decide,by simp [classes],by decide,fun i hi => ?_⟩
    rcases member i 0 hi with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,e⟩
    · decide
    · decide
    · cases e
  | 1 =>
    obtain rfl : 0#u64 = w := by simpa [best,word] using hw
    rw [ite_eq_left rfl]
    exact fun i hi => by have := member i 1 hi; omega
  | 2 =>
    obtain rfl : 0#u64 = w := by simpa [best,word] using hw
    rw [ite_eq_left rfl]
    exact fun i hi => by have := member i 2 hi; omega
  | c+3 => simp [best] at hw

/-- The first section goes where the second is. -/
theorem folded (par : Par) : ∃ again, represent par classes best = ok again ∧ PartialLoop.Gives (rows par nodes again) fun r => ∀ p ∈ r.val, p = ((⟨0#u32,0#u32⟩ : bald_pe_write_types.InputSectionRef),(⟨1#u32,0#u32⟩ : bald_pe_write_types.InputSectionRef)) := by
  obtain ⟨again,run,each_⟩ := PeFolds.folds_ok par nodes classes best align (by simp [classes,best]) strongest
  refine ⟨again,run,each_.imp fun r h p hp => ?_⟩
  obtain ⟨i,j,n,m,c,hn,hm,ci,cj,le,ne,rfl⟩ := h p hp
  match i, j with
  | 0, 1 => cases hn; cases hm; rfl
  | 0, 0 | 1, 1 | 2, 2 => cases hn.symm.trans hm; exact absurd rfl ne
  | 1, 0 => exact absurd le (by decide)
  | 0, 2 | 1, 2 | 2, 0 | 2, 1 => simp [classes] at ci cj; subst ci; simp at cj
  | i+3, _ => simp [nodes] at hn
  | 0, j+3 | 1, j+3 | 2, j+3 => simp [nodes] at hm

#print axioms folded
end FoldExample
