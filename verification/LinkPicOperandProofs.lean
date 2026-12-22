import LinkPicAgreement

/-! Compare next-RIP operands when one producer removes a GOT slot
that another producer retains. Read the displacement from the emitted
field in either case. Only an indirect use reads loaded memory. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan LinkLayout Relr.Elf

variable {j : Job} {l : Layout} {p : Part} {a : Site} {code : Nat}
  {relax : Bool} {b : ByteArray} {image : Image} {e : Parsed}
  {bias : Nat} {ops : List Relr.Mixed.Action} {got : Base} {keys : List Key}

def operandOffset (j : Job) (l : Layout) (p : Part) (a : Site) (relax : Bool)
    (image : Image) (b : ByteArray) (e : Parsed) (bias : Nat) (ops : List Relr.Mixed.Action) : Int :=
  let pos := (destination image (place l (LinkResolve.lookup j.source.input) a)).toNat
  if keeps (uses j relax p) a then observedOffset j l a.key b e bias ops pos
  else
    let d := a.key.bind (LinkResolve.lookup j.source.input)
    let base := (d.map fun defn => (atId l defn.sectionId).address).getD 0
    let value : Nat := (pos + bias) % 2^64
    ((value : Int) - (if moving j a.key then bias else 0) - base) % modulus

theorem eliminated (site : a ∈ p.block.sites) (row : p.got.lookup a.offset = some code)
    (slot : slotless code = false) (direct : keeps (uses j relax p) a = false) :
    relax = true ∧ moving j a.key = true ∧ relaxAt p a code ≠ [] := by
  have use : Use.mk a (if relax && relaxable j a.key then relaxAt p a code else []) ∈ uses j relax p := by
    refine List.mem_filterMap.mpr ⟨a,site,?_⟩
    simp [row,slot,guard]
  split at use
  · rename_i yes
    obtain ⟨r,m⟩ := Bool.and_eq_true _ _ |>.mp yes
    refine ⟨r,by simp [moving,m],?_⟩
    intro none
    rw [none] at use
    have conflict := (keeps_iff ..).mpr use
    simp [direct] at conflict
  · have conflict := (keeps_iff ..).mpr use
    simp [direct] at conflict

theorem operand_offset (plain : j.threadPointer = none) (live : p ∈ j.parts) (site : a ∈ p.block.sites)
    (row : p.got.lookup a.offset = some code) (slot : slotless code = false)
    (pc : a.kind = .pc32) (addend : a.addend = -4) (valid : Valid image)
    (mem : lowerSite j l got keys p (uses j relax p) a ∈ image.fields)
    (read : a.key ∈ gotKeys j relax →
      LoadedPointer b e bias ops (got.address + 8 * keys.idxOf a.key)
        (slotValue j l a.key) (moving j a.key)) :
    operandOffset j l p a relax image b e bias ops =
      (((a.key.bind (LinkResolve.lookup j.source.input)).map (·.value)).getD 0 : Nat) % modulus := by
  cases kept : keeps (uses j relax p) a with
  | true =>
    have member := (key_iff j relax a.key).mpr
      ⟨p,live,⟨a,[]⟩,(keeps_iff ..).mp kept,rfl,rfl⟩
    have indirectField : indirect l got keys a ∈ image.fields := by
      simpa only [lowerSite,kept,ite_true] using mem
    have dest : destination image (place l (LinkResolve.lookup j.source.input) a) =
        ((got.address + 8 * keys.idxOf a.key : Nat) : Int) := by
      change destination image (indirect l got keys a) = _
      rw [call_ok valid indirectField (.inl pc) addend]
      simp [indirect,pc]
    simp only [operandOffset,kept,ite_true,dest,Int.toNat_natCast]
    exact observed_offset plain (read member)
  | false =>
    have move := (eliminated site row slot kept).2.1
    simp only [slotless,needsBase,Bool.or_eq_false_iff] at slot
    have plain : place l (LinkResolve.lookup j.source.input) a ∈ image.fields := by
      simpa only [lowerSite,kept,pc,show (Kind.pc32 == .literal) = false by rfl,
        row,Option.getD_some,viaBase,slot.1.1,slot.1.2,Bool.false_eq_true,ite_false] using mem
    have dest := call_ok valid plain (.inl pc) addend
    simp only [operandOffset,kept,Bool.false_eq_true,ite_false,dest,move,ite_true,Int.toNat_natCast]
    simp only [place,targetFor,pc,Kind.isSize,Bool.false_eq_true,ite_false]
    cases winner : a.key.bind (LinkResolve.lookup j.source.input) <;>
      simp [target,modulus] <;> omega

/-- Compare the observed offset even when the reference chooses LEA
or a direct branch and the other producer retains the GOT load, or
vice versa. A deleted slot is never a premise of this comparison. -/
theorem operand_agrees {r : Request} {opts : Options} {other : ByteArray}
    {x : Audit.Placement} {pack stripped : Bool}
    (kind : opts.pie) (made : link opts r = .ok b) (source : input r = .ok j)
    (audited : Audit.pie j other relax pack stripped = .ok x) :
    ∃ l actual, ∃ plan : Plan, ∃ e g : Parsed, (actual = opts.relax ∨ actual = false) ∧
      plan.ValidFile b ∧ Relr.Elf.parse b = .ok e ∧ Relr.Elf.parse other = .ok g ∧
      ∀ q ∈ j.parts, ∀ s ∈ q.block.sites, ∀ tag, q.got.lookup s.offset = some tag →
      slotless tag = false → s.kind = .pc32 → s.addend = -4 →
      ∀ a c (left right : List Relr.Mixed.Action), left.Perm e.ops → right.Perm g.ops →
        operandOffset j l q s actual (plan.image b) b e a left =
          operandOffset j x.layout q s relax (Audit.image j other x relax) other g c right := by
  obtain ⟨job,l,actual,plan,e,sel,policy,valid,parsed,included,loaded⟩ := link_rebased kind made
  have eq := Except.ok.inj (sel.symm.trans source)
  subst job
  obtain ⟨mapped,_,g,_,read,_⟩ := Audit.pie_loaded audited
  obtain ⟨_,_,_,_,_,_,_,_,external⟩ := mapped
  refine ⟨l,actual,plan,e,g,policy,valid,parsed,read,?_⟩
  intro q live s site tag row slot pc addend a c left right hl hr
  have linkedField : lowerSite j l (atId l (freshId j)) (gotKeys j actual) q
      (uses j actual q) s ∈ (plan.image b).fields := by
    apply included
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨q,live,List.mem_map_of_mem site⟩
  have otherField : lowerSite j x.layout (x.slot s.key) [] q (uses j relax q) s ∈
      (Audit.image j other x relax).fields := by
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨q,live,List.mem_map.mpr ⟨s,site,?_⟩⟩
    simp only [slotless,Bool.or_eq_false_iff] at slot
    simp [Audit.lowered,Audit.offsetKind,pc,row,slot.1]
  have first := operand_offset (input_plain source) live site row slot pc addend valid.2 linkedField
    (fun member => loaded a left hl s.key member)
  refine first.trans (operand_offset (input_plain source) live site row slot pc addend external otherField ?_).symm
  intro member
  simpa only [List.idxOf_nil,Nat.mul_zero,Nat.add_zero] using
    Audit.pie_slot audited member read c right hr

end LinkReference.Pic
