import LinkReferenceDynamicRuntimeRelax
import LinkReferenceDynamicRuntimeEntryProofs
import LinkReferenceDynamicTlsRuntimeProofs

/-! Interpret the actual immediate or dereference the loaded word.
The loader supplies only the module placement and the semantics of
its physical TPOFF64 requests. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call Record word)
open TlsCompare (initial)
open ExecTls (Use)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : Template} {ref : Bool}

/-- A schedule can include arbitrary other actions. For a local
TPOFF64 request, use this executable's aligned static placement. -/
structure Load (s : Scan x b) (v : Template) extends Schedule s where
  safe : Relr.Dynamic.Runtime.valid cells
  installed : ∀ r ∈ s.rows, r.kind = 18 → r.addend = 0 →
    ∀ d ∈ s.obj.raw[r.index]?, LocalSymbol v s.obj r.index d →
      Relr.Dynamic.Runtime.Cell.mk r.offset (.data (word (encoded v d.value))) ∈ cells

theorem supplied (t : Load s v) (calls : List Call) {slot : Nat} {value : Int}
    (ok : Supplied v s.obj s.rows slot value) :
    LinkLayout.signed64 (peek 8 (t.mem calls) slot) = value := by
  rcases ok with ⟨mapped,eq⟩ | ⟨r,hr,rfl,k,a,_,d,hd,localDef,eq⟩
  · exact (congrArg (fun xs => LinkLayout.signed64 (Relr.value xs))
      (preserved t.toSchedule calls mapped.2.2 (Nat.le_refl _) (Nat.le_refl _))).trans eq
  · have cell := t.installed r hr k a d hd localDef
    have stored := Relr.Dynamic.Runtime.effect t.safe (initial s.obj) calls _ cell
    change read (t.mem calls) r.offset (word (encoded v d.value)).length = word (encoded v d.value)
      at stored
    rw [Relr.Dynamic.Runtime.width] at stored
    have lt : encoded v d.value < 2^64 := Nat.mod_lt _ (by decide)
    rw [TlsUse.Runtime.fetched stored lt,eq]

theorem operand (t : Load s v) (calls : List Call) (bias : Nat) {op : Operand} {value : Int}
    (ok : op.Installed v s.obj s.rows value) : op.eval (t.mem calls) bias = value := by
  have fixed {p n} (h : Code s.obj s.rows p n) :
      peek n (t.mem calls) p = peek n (initial s.obj) p :=
    congrArg Relr.value (preserved t.toSchedule calls h.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _))
  cases op with
  | immediate p wide =>
    cases wide <;> simp only [Operand.Installed,Operand.eval,Bool.false_eq_true,ite_false,ite_true] at ok ⊢
    all_goals rw [fixed ok.1,ok.2]
  | subtract p =>
    obtain ⟨h,e⟩ := ok
    simpa only [Operand.eval,fixed h] using e
  | got p slot =>
    obtain ⟨code,target,word⟩ := ok
    have addr := relative t.toSchedule calls bias code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) target
    simp only [Operand.eval,addr,Nat.add_sub_cancel_left]
    exact supplied t calls word

theorem body (t : Schedule s) (calls : List Call) {p : Position} (c : Caller s ref p) :
    Body x p (t.mem calls) := by
  obtain ⟨_,_,_,code,_⟩ := c.1
  obtain ⟨text,found,fit,contents⟩ := c.2
  refine ⟨text,found,fit,?_⟩
  intro i hi
  have h := preserved t calls code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _)
  have byte := congrArg (·[i]?) h
  simp [Relr.Store.read,List.mem_range.mp hi] at byte
  rw [byte]
  exact contents i hi

theorem access (c : Locals s v ref) {u : Use} (mem : u ∈ x.tls) :
    ∃ a, (u,a) ∈ c.hits ∧ a.Correct s v ref c.shift u := by
  rw [← c.complete] at mem
  obtain ⟨⟨_,a⟩,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨a,hit,c.checked _ hit⟩

theorem evaluated (c : Locals s v ref) (t : Load s v) (calls : List Call) (bias : Nat)
    {u : Use} {a : Site} (hit : (u,a) ∈ c.hits) :
    Body x a.caller (t.mem calls) ∧ decodeLocal s.obj a.caller u = some a.op ∧
    a.op.eval (t.mem calls) bias = desired x v c.shift u := by
  obtain ⟨_,_,_,caller,_,decoder,installed⟩ := c.checked _ hit
  exact ⟨body t.toSchedule calls caller,decoder,operand t calls bias installed⟩

/-- The instruction returning a module base and the offset field can
be far apart. Pair any two in this image. -/
theorem localDynamic (c : Locals s v ref) (t : Load s v) (calls : List Call) (bias tp : Nat)
    {u w : Use} {a z : Site} (ld : (u,a) ∈ c.hits) (base : isModule u = true)
    (off : (w,z) ∈ c.hits) (dtp : isDtp w = true) :
    (tp : Int) + a.op.eval (t.mem calls) bias + z.op.eval (t.mem calls) bias =
      tp - (v.delta : Int) + withinPart x w := by
  have simple : isModule w = false := by cases w <;> simp_all only [isModule,isDtp,Bool.false_eq_true]
  rw [(evaluated c t calls bias ld).2.2,(evaluated c t calls bias off).2.2]
  simp only [desired,base,simple,dtp,ite_true,Bool.false_eq_true,ite_false]
  omega

end LinkReference.Dynamic.RuntimeCompare
