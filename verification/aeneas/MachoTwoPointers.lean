import MachoLinkBaldStage
import MachoLinkBaldPointers

/-! A link of one object with two pointers: to a name of a library, and to its own section. What the claim about Mach-O links asks for them. See clanker-docs/macho-link-claim.md. -/
open MachoLink MachoLink.Meaning MachoLink.Bald
namespace MachoTwoPointers

def stored16 : ByteArray := ⟨#[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]⟩
def q0 : Fixup := ⟨0,⟨0,8,false,none⟩,.symbol 0,0⟩
def q1 : Fixup := ⟨8,⟨0,8,false,none⟩,.section_ 0,0⟩
def piece : Piece := ⟨some 0,0,"__DATA","__data",0,8,0,0x100,16,stored16,#[q0,q1],#[]⟩
def undefined_ : MachoLink.Symbol := ⟨"_other",.undefined,0,true,false,0⟩
def file : MachoLink.ObjectFile := { (default : MachoLink.ObjectFile) with
  arch := .arm64
  sections := #[⟨"__DATA","__data",0,8,0x100,16,stored16,#[q0,q1],0,0⟩]
  symbols := #[undefined_] }
def library_ : Provider := ⟨.library 0,false,false⟩
def link : Link := { (default : Link) with
  job := { (default : MachoLink.Job) with arch := .arm64, resolved := { files := #[file], offered := ({} : Std.HashMap String Offered).insert "_other" ⟨library_,0⟩ } }
  pieces := { all := #[piece], first := #[#[some 0]], atoms := #[#[#[⟨0,0,16,#[],#[q0,q1]⟩]]] } }
def placed : MachoLink.Meaning.Image := ⟨#[some 0x8010],#[],#[]⟩
def x : Selected := ⟨fun f => if f = 0 then some 0 else none,fun o k => if o = 0 ∧ k = 0 then some 0 else none,fun n => if n = "_other" then some (.import_ (.library 0)) else none,fun _ => False⟩

theorem none_ (n : String) : link.job.resolved.chosen n = none := by
  have : link.job.resolved.table.find? n = none := by
    unfold CoreLink.Table.find?
    rw [show link.job.resolved.table.index = {} from rfl]; simp
  unfold Resolved.chosen; rw [this]; rfl
theorem follows (n : String) : link.job.resolved.follow n = n := rfl
theorem referent_ : link.job.resolved.referent 0 0 = .global "_other" := rfl
theorem home_ : link.job.resolved.home (.global "_other") = .outside library_ := by
  unfold Resolved.home
  simp only [none_]
  rw [ite_eq_right (by decide),show link.job.resolved.offered = ({} : Std.HashMap String Offered).insert "_other" ⟨library_,0⟩ from rfl]
  simp
theorem shares_ (n : String) : shares link n = false := by unfold shares; rw [none_]; rfl

theorem fits : x.Fits link where
  apart f g o a b := by simp only [x] at a b; split at a <;> split at b <;> simp_all
  all f p h none := by
    cases f with
    | zero => cases none
    | succ f => cases h
  rows f o p h at_ := by
    simp only [x] at h
    split at h <;> cases h
    rename_i e; subst e
    cases at_
    refine ⟨1,Nat.le_refl _,fun i => ⟨fun lt => ⟨0,congrArg some (Nat.lt_one_iff.mp lt).symm⟩,fun ⟨k,h⟩ => ?_⟩,fun i s le at_ => ?_⟩
    · simp only [x] at h; split at h <;> cases h; decide
    · rw [Array.getElem?_eq_none (by exact le)] at at_; cases at_
  names f o p i s h at_ sym _ _ := by
    simp only [x] at h
    split at h <;> cases h
    rename_i e; subst e
    cases at_
    cases i with
    | succ i => cases sym
    | zero =>
      cases sym
      exact .inr ⟨_,rfl,library_,home_,rfl⟩

theorem sees (base : Nat) (c : Choice) : link.resolve placed base c (.global "_other") none = some { home := .outside, coalesced := link.job.shared "_other", stub := c.stub.map Int.ofNat, slot := c.slot.map Int.ofNat, thread := c.thread.map Int.ofNat, descriptor := false } := by
  unfold Link.resolve
  rw [home_]; rfl

theorem field0 (s : Seen) (a c) : link.field s placed piece 0 a q0 c = .ok (.pointer ⟨0,.bound 0 0,none⟩) := by
  have sym : (link.context s placed 0 c (piece.behind link.files[0]! q0)).symbol 0 = link.resolve placed s.view.base c (.global "_other") (link.aliased c 0 0) := rfl
  have no : link.aliased c 0 0 = none := by
    have : link.itself "_other" = none := by
      unfold Link.itself Resolved.aliased
      simp only [none_]; rfl
    have : link.via 0 0 = none := by
      unfold Link.via
      change (if (true && link.job.resolved.referent 0 0 == link.job.resolved.named "_other") = true then link.itself "_other" else none) = none
      rw [this]; split <;> rfl
    unfold Link.aliased; rw [this]; split <;> rfl
  rw [no,sees] at sym
  have stored : CoreLink.field piece.data q0.offset q0.kind.width = .ok 0 := by with_unfolding_all rfl
  unfold Link.field Reloc.apply
  rw [show CoreLink.field piece.data q0.offset q0.kind.width = .ok 0 from stored]
  simp only [Reloc.aim,sym,show q0.target = .symbol 0 from rfl,show q0.kind.minus = none from rfl]
  rfl
set_option maxRecDepth 20000 in
theorem field1 (s : Seen) (c) : link.field s placed piece 0 0x8010 q1 c = .ok (.pointer ⟨8,.here 0x8010,none⟩) := by
  have stored : CoreLink.field piece.data q1.offset q1.kind.width = .ok 256 := by with_unfolding_all rfl
  unfold Link.field Reloc.apply
  rw [show CoreLink.field piece.data q1.offset q1.kind.width = .ok 256 from stored]
  with_unfolding_all rfl

theorem stored0 : CoreLink.field piece.data 0 8 = .ok 0 := by with_unfolding_all rfl
theorem stored8 : CoreLink.field piece.data 8 8 = .ok 256 := by with_unfolding_all rfl

/-- The two pointers that the claim asks for. -/
inductive Asked (z : Nat) (q : Fixup) (s : Nat) : Prop where
  | far (at_ : z = 0x8010) (is : q = q0) (stored : s = 0)
  | near (at_ : z = 0x8018) (is : q = q1) (stored : s = 256)

theorem field_is {s : Seen} {i z f q y stored} (h : Field link s placed i z f q y stored) : i = 0 ∧ f = 0 ∧ Asked z q stored := by
  obtain ⟨⟨a,at_,rfl,k,c,mem,_,run⟩,own,stored⟩ := h
  have zero : i = 0 ∧ a = 0x8010 := by
    cases i with
    | zero => exact ⟨rfl,(Option.some.inj (at_ : some 0x8010 = some a)).symm⟩
    | succ i => cases at_
  obtain ⟨rfl,rfl⟩ := zero
  cases (own : some 0 = some f)
  replace mem : (q,k) ∈ [(q0,0),(q1,1)] := mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  refine ⟨rfl,rfl,?_⟩
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .far rfl rfl (Except.ok.inj (stored0.symm.trans stored)).symm
  · exact .near rfl rfl (Except.ok.inj (stored8.symm.trans stored)).symm

theorem far_field (s : Seen) : Field link s placed 0 0x8010 0 q0 ⟨0,.bound 0 0,none⟩ 0 :=
  ⟨⟨0x8010,rfl,rfl,0,_,List.mem_cons_self,rfl,field0 s _ _⟩,rfl,stored0⟩
theorem near_field (s : Seen) : Field link s placed 0 0x8018 0 q1 ⟨8,.here 0x8010,none⟩ 256 :=
  ⟨⟨0x8010,rfl,rfl,1,_,.tail _ List.mem_cons_self,rfl,field1 s _⟩,rfl,stored8⟩

end MachoTwoPointers
