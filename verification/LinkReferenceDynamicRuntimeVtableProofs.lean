import LinkReferenceDynamicRuntimeHandlerProofs

/-! Relocations can move a table and its pointees independently. Each
word still supplies the same offset, original label plus addend, or
interposable request, including one-past-the-end VTT address points. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ds : Classes s} {ref : Bool}
  {bias : Nat} {resolve : Import → Nat} {lookup : Export → Nat}

structure TableBindings (s : Scan x b) (m : File) (bias : Nat) (resolve : Import → Nat)
    (lookup : Export → Nat) : Prop extends Bindings s m bias resolve where
  symbolic : ∀ {e v i p a}, Exported s.obj e v i → Record.mk p 1 i a false ∈ s.rows →
    peek 8 m p = lookup e+a

def Vword.Value (ds : Classes s) (ref : Bool) (bias : Nat) (lookup : Export → Nat) (v : Nat) :
    Vword → Prop
  | .constant n => v = n
  | .relative l a => ∃ q ∈ tablePosition s ref l, q.label = l ∧ Pointee ds ref q ∧
      v = bias+(q.address+a)
  | .symbolic l a e => ∃ q ∈ tablePosition s ref l, q.label = l ∧ Pointee ds ref q ∧
      v = lookup e+a

theorem loadedWord (u : Schedule s) (history : List Call)
    (bind : TableBindings s (u.mem history) bias resolve lookup) {p : Nat} {w : Vword}
    (ok : Vword.Installed ds ref p w) :
    Vword.Value ds ref bias lookup (peek 8 (u.mem history) p) w := by
  cases w with
  | constant n =>
    exact (congrArg Relr.value (preserved u history ok.1.2.2 (Nat.le_refl _) (Nat.le_refl _))).trans ok.2
  | relative l a =>
    obtain ⟨q,atQ,name,dst,row⟩ := ok
    exact ⟨q,atQ,name,dst,bind.relative row⟩
  | symbolic l a e =>
    obtain ⟨q,atQ,name,dst,r,member,row,exported⟩ := ok
    rw [row] at member
    exact ⟨q,atQ,name,dst,bind.symbolic exported member⟩

theorem sameWord (p : Agreement x b) {f : RuntimeLabel} (live : f ∈ tables x)
    {i : Nat} (bound : i < f.size/8)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call)
    {lb rb : Nat} {le re : Import → Nat} {ll rl : Export → Nat}
    (left : TableBindings p.left (l.mem lc) lb le ll)
    (right : TableBindings p.right (r.mem rc) rb re rl) :
    ∃ q ∈ tablePosition p.left true f, ∃ z ∈ tablePosition p.right false f,
      ∃ w ∈ vword x f i,
        Vword.Value p.referenceTypes true lb ll (peek 8 (l.mem lc) (q.address+8*i)) w ∧
        Vword.Value p.otherTypes false rb rl (peek 8 (r.mem rc) (z.address+8*i)) w := by
  obtain ⟨_,q,hq,_,_,_,first⟩ := p.firstTables.2 f live
  obtain ⟨_,z,hz,_,_,_,second⟩ := p.secondTables.2 f live
  obtain ⟨w,hw,one⟩ := first i (List.mem_range.mpr bound)
  obtain ⟨v,hv,two⟩ := second i (List.mem_range.mpr bound)
  have eq := Option.some.inj ((Option.mem_def.mp hw).symm.trans (Option.mem_def.mp hv))
  subst v
  exact ⟨q,hq,z,hz,w,hw,loadedWord l lc left one,loadedWord r rc right two⟩

def loadAddress (m : File) (bias p rex modrm : Nat) :=
  let v := rip (bias+(p+4)) (peek 4 m p)
  if read m (p-3) 3 = [rex,0x8b,modrm] then some (peek 8 m (v-bias))
  else if read m (p-3) 3 = [rex,0x8d,modrm] then some v else none

theorem loadedAddress (ok : InstalledTables ds ref) (u : Schedule s) (history : List Call)
    (bind : Bindings s (u.mem history) bias resolve)
    {f : Position} (caller : Caller s ref f) {r : FixedAccess} (site : r ∈ fixedCode x)
    {l : RuntimeLabel} (mem : l ∈ anchors x r) (abi : classData l = true)
    {rex modrm : Nat} (op : r.operand = .load rex modrm)
    (hit : covers f.label (extent r).1 ((extent r).2-(extent r).1) = true) :
    ∃ q ∈ tablePosition s ref l, q.label = l ∧ Pointee ds ref q ∧
      loadAddress (u.mem history) bias (f.pc r.offset) rex modrm = some (bias+q.address) := by
  obtain ⟨unique,q,atQ,label,found,valid⟩ := ok.1 r site l mem abi
  obtain ⟨width,v,live,source,off,z,atZ,_,path⟩ := caller.2.2.1 r site hit
  have matchLabel : v ∈ anchors x r := List.mem_filter.mpr ⟨live,by simp [source,off]⟩
  rw [unique,List.mem_singleton] at matchLabel
  subst v
  have same := Option.some.inj ((Option.mem_def.mp atQ).symm.trans (Option.mem_def.mp atZ))
  subst z
  refine ⟨q,found,label,valid,?_⟩
  simp only [extent,op,GotOperand.opcode,List.length_cons,List.length_nil,
    covers,Bool.and_eq_true,decide_eq_true_eq] at hit width path
  have stable := caller.1.2.2.2.1.2.2.2.2
  have code := preserved u history stable (q := f.pc r.offset-3) (k := 3)
    (by unfold Position.pc; omega) (by unfold Position.pc; omega)
  have addr {v : Nat} := relative u history bias (q := f.pc r.offset) (v := v) stable
    (by unfold Position.pc; omega) (by unfold Position.pc; omega)
  unfold loadAddress
  rw [code]
  rcases path with ⟨bytes,target,row⟩ | relaxed
  · rw [bytes,ite_eq_left rfl,addr target,Nat.add_sub_cancel_left,bind.relative row]
  · obtain ⟨bytes,target⟩ := relaxed
    rw [bytes,ite_eq_right (by simp),ite_eq_left rfl,addr target]

end LinkReference.Dynamic.RuntimeCompare.Unwind
