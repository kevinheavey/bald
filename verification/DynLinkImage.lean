import DynLinkInput

namespace Relr.Dynamic.Link
open Elf Flow.Input

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

structure Planned (c : Cmd) (x : Input) (p : Plan) : Prop where
  members : (population c x).Perm (extract c x).chosen
  chosen : units c x = .ok p.os
  base : c.config.base < 2^64
  valid : Merge.valid false 0 (group c p.os)
  placement : position c p.os = some ([p.row],p.endState)
  records : sites c.imports p.os (slots c p.os) p.row = .ok p.files
  committed :
    let raw := Merge.payload x.bodies c.lld false sectionName (group c p.os)
    let f := fun i => raw.getD i 0
    let ws := writes c p.row p.files
    Store.commit raw.length f ws = (Store.queue f ws,true) ∧
    p.payload = Store.read (Store.queue f ws) 0 raw.length

theorem planned {c : Cmd} {x : Input} {p : Plan} (ok : plan c x = .ok p) : Planned c x p := by
  unfold plan at ok
  obtain ⟨_,ha,ok⟩ := Dir.bound ok
  obtain ⟨os,ho,ok⟩ := Dir.bound ok
  dsimp only at ok
  obtain ⟨_,hg,ok⟩ := Dir.bound ok
  split at ok
  · rename_i row last pos
    obtain ⟨fs,hs,ok⟩ := Dir.bound ok
    obtain ⟨_,hw,ok⟩ := Dir.bound ok
    cases ok
    have facts := passed hg
    simp only [Bool.and_eq_true,decide_eq_true_eq] at facts
    refine ⟨population_perm c x (passed ha),ho,facts.1.1.1,facts.1.2,pos,hs,?_⟩
    have h := passed hw
    dsimp only [Store.commit] at h ⊢
    split at h <;> simp_all
  · contradiction

def verify (c : Cmd) (x : Input) (disk : ByteArray) :
    Except String (Plan × Portable.Image × List Parity.Request) := do
  let p ← plan c x
  let sections ← sections disk false
  let d ← find sections ".data" 1
  need (d.addr == p.row.v && d.off == p.row.f && d.size == p.payload.length &&
    Merge.alignAt disk d == Merge.alignment (group c p.os) &&
    Merge.flagsAt disk d == Merge.flags (group c p.os) &&
    Store.read (bytes disk) d.off d.size == p.payload) "data layout or contents differ"
  let img ← Parity.parseObject ⟨disk,0,none⟩
  let requests ← accepts .X86_64 c.options c.mode img p.files
  return (p,img,requests)

theorem verified {c : Cmd} {x : Input} {disk : ByteArray} {p : Plan}
    {img : Portable.Image} {qs : List Parity.Request}
    (ok : verify c x disk = .ok (p,img,qs)) :
    let r := extract c x
    let ordered := rows .X86_64 c.options c.mode img p.files
    Archive.Trace c.policy (Archive.initial c.forced) x.candidates r.chosen r.rest r.state ∧
    Planned c x p ∧
    (∀ y ∈ group c p.os, ∃ s ∈ pieces p.os,
      Gc.Reach (Gc.derive p.os c.gc) (node s) ∧ Merge.route c.lld [] s = some y) ∧
    (∀ t ∈ slots c p.os, (p.row.v+t.start) % t.claim.input.align = 0 ∧
      p.row.v+t.start+t.claim.len < 2^64) ∧
    (∃ ss d, sections disk false = .ok ss ∧ find ss ".data" 1 = .ok d ∧
      d.addr = p.row.v ∧ d.off = p.row.f ∧ d.size = p.payload.length ∧
      Store.read (bytes disk) d.off d.size = p.payload) ∧
    Parity.parseObject ⟨disk,0,none⟩ = .ok img ∧
    ordered.Perm ((Backend.runs .X86_64 c.options p.files).flatten.map Prod.snd) ∧
    qs.length = ordered.length ∧ ∀ i rec, ordered[i]? = some rec →
      Origin .X86_64 c.options p.files rec ∧
      ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧
        Wire.Decoded (Wire.layout .X86_64).t rec q := by
  unfold verify at ok
  obtain ⟨p',hp,ok⟩ := Dir.bound ok
  obtain ⟨ss,hss,ok⟩ := Dir.bound ok
  obtain ⟨d,hd,ok⟩ := Dir.bound ok
  obtain ⟨_,tests,ok⟩ := Dir.bound ok
  obtain ⟨img',hi,ok⟩ := Dir.bound ok
  obtain ⟨qs',hr,ok⟩ := Dir.bound ok
  cases ok
  have h := planned hp
  have t := passed tests
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  obtain ⟨⟨⟨⟨⟨addr,off⟩,len⟩,_⟩,_⟩,data⟩ := t
  refine ⟨(extraction c x).1,h,fun y hy => ((contribution ..).mp hy).2,?_,
    ⟨ss,d,hss,hd,addr,off,len,data⟩,hi,publication hr⟩
  intro s hs
  have bounds := aligned h.base h.placement h.valid s hs
  exact ⟨bounds.1,bounds.2.1⟩

end Relr.Dynamic.Link
