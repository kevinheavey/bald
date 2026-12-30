import SystemLinkOpened
import SystemExportView

/-! The reader accepts a real shared library with a thread-local variable, a list of constructors and versions: all parts that `opened` asks for are right. -/
namespace SystemLink.OpenedExample
open SystemLink View Relr Relr.Elf SystemExport
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def dynamic : Mapping.Segment := ⟨2,8208,8208,288,288⟩

noncomputable def parts : Parts file none where
  tags := view.tags
  direct := none
  packed := none
  main := some ⟨728,728,48⟩
  plt := none
  sites := []
  versions := []
  optional := []
  own := [(2,[86])]
  first := ⟨by decide_cbv,by decide_cbv,by decide_cbv,by decide_cbv⟩
  heads := by decide_cbv
  layout := by decide_cbv
  dynamic := .inl ⟨dynamic,by decide_cbv,rfl,by decide_cbv,by cbv,rfl⟩
  relr := by cbv
  words := by decide_cbv
  there := nofun
  rela := by cbv
  plt_ := by cbv
  names_ := by cbv
  sections := .inr (by decide_cbv)

/-- The loader writes the address of the constructor and the offset of the variable. -/
theorem opens : ∃ f, Meaning.File.open file none = .ok f ∧ f.view.tags = view.tags ∧ f.view.entries = view.entries := by
  have writes : parts.view.writes file = view.writes file := by decide_cbv
  obtain ⟨f,run,is⟩ := parts.opened (by rw [writes]; decide_cbv) (by rw [writes]; decide_cbv)
  exact ⟨f,run,by rw [is]; rfl,by rw [is]; decide_cbv⟩

def fits (b : ByteArray) (ts : Tags) (address size row : Nat) : Bool := match ts.lookup address, ts.lookup size with
  | some p, some n => n % row == 0 && (Mapping.mapRange (segments_ b) b.size p n).isSome
  | _, _ => true
theorem fits_ {b : ByteArray} {ts : Tags} {address size row : Nat} (h : fits b ts address size row = true) : Fits b ts address size row := by
  intro p n x y
  simpa [fits,x,y] using h

/-- The same file by the names of its tables. Its packed relocations and those of its PLT are missing. -/
theorem accepts : ∃ f, Meaning.File.open file none = .ok f ∧ f.view.tags = view.tags ∧ f.view.segments = segments_ file := by
  refine accepted (d := dynamic) parts.first parts.heads parts.layout ⟨by decide_cbv,by decide_cbv,by cbv⟩ ⟨.inr ⟨728,48,by decide_cbv,by decide_cbv,by decide_cbv⟩,fits_ (by decide_cbv)⟩
    ⟨.inl ⟨by decide_cbv,by decide_cbv,by decide_cbv⟩,fits_ (by decide_cbv)⟩ ⟨.inl ⟨by decide_cbv,by decide_cbv,by decide_cbv⟩,fits_ (by decide_cbv)⟩ (fun t is => ?_) ⟨_,parts.names_⟩ parts.sections
    fun p same => ?_
  · cases parts.relr.symm.trans is
    exact ⟨[],parts.words,nofun⟩
  · have packed : p.packed = none := by have a := p.relr; rw [same] at a; exact Except.ok.inj (a.symm.trans parts.relr)
    have main : p.main = some ⟨728,728,48⟩ := by have a := p.rela; rw [same] at a; exact Except.ok.inj (a.symm.trans parts.rela)
    have direct : p.direct = none := by
      rcases p.dynamic with ⟨_,_,_,_,_,is⟩ | ⟨_,_,_,no,_⟩
      · exact is
      · cases no
    have plt : p.plt = none := by have a := p.plt_; rw [same,direct] at a; exact Except.ok.inj (a.symm.trans parts.plt_)
    have sites : p.sites = [] := by have a := p.words; rw [packed] at a; exact Option.some.inj (a.symm.trans parts.words)
    have writes : p.view.writes file = view.writes file := by
      have : p.view.writes file = parts.view.writes file := by
        unfold View.writes View.eager View.written Parts.view
        simp only [same,sites,main,plt]
        rfl
      rw [this]; decide_cbv
    rw [writes]
    exact ⟨by decide_cbv,by decide_cbv⟩

#print axioms opens
#print axioms accepts
end SystemLink.OpenedExample
