import LinkPicImageProofs

/-! From a successful static PIE link to a shared slot after loading.
The file supplies both the instruction operands and the relocation
actions. No manifest or layout is supplied as a hypothesis. -/
namespace LinkReference.Pic
open LinkLayout LinkObjects LinkPlan Relr.Elf

variable {j : Job} {l : Layout} {got : Base} {relax pack : Bool}
  {fs : Manifest} {k : Key} {b : ByteArray} {e : Parsed} {image : Image}

theorem manifest_slot (spec : manifest j l got relax pack = .ok fs)
    (member : k ∈ gotKeys j relax) :
    wordSpec pack (moving j k) (pointer j l got (gotKeys j relax) k) ∈ fs := by
  obtain ⟨words,_,same⟩ := bind_read spec
  simp only [pure,Except.pure,Except.ok.injEq] at same
  subst fs
  rw [List.mem_mergeSort]
  exact List.mem_append_right _ (List.mem_map_of_mem (f := fun key =>
    wordSpec pack (moving j key) (pointer j l got (gotKeys j relax) key))
    (List.mem_append_left _ member))

/-- Loader memory uses image-relative indices. The pointer value is a
runtime address, except for fixed definitions and missing weak names. -/
def LoadedPointer (b : ByteArray) (e : Parsed) (bias : Nat) (ops : List Relr.Mixed.Action)
    (addr value : Nat) (relative : Bool) :=
  let mem := ops.foldl (Relr.Mixed.eval 8 bias) fun p => (field b e p).getD 0
  (field b e addr).isSome ∧
  Relr.Mixed.visits ops addr = (if relative then 1 else 0) ∧
  mem addr = (if relative then (value + bias) % 2^64 else value)

theorem loaded_pointer {f : Field} {relative : Bool}
    (valid : Valid image) (ptr : f ∈ image.fields) (wide : f.kind = .abs64) (zero : f.addend = 0)
    (declared : wordSpec pack relative f ∈ fs) {bias : Nat} {ops : List Relr.Mixed.Action}
    (exactLoad : Relr.Mixed.Exact 8 bias (field b e) fs ops) :
    LoadedPointer b e bias ops f.place f.target relative := by
  have bits := raw_ok valid ptr
  simp only [Field.width,wide,Kind.form,Form.width,pointer_ok valid ptr wide zero] at bits
  have h := exactLoad.1 _ declared
  cases relative <;>
    simp only [LoadedPointer,wordSpec,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false,← bits,Relr.Mixed.intended,Relr.History.modulus] at h ⊢
  · exact h
  · split at h <;> exact h

def Rebased (j : Job) (l : Layout) (got : Base) (relax : Bool) (b : ByteArray)
    (e : Parsed) (bias : Nat) (ops : List Relr.Mixed.Action) :=
  ∀ k ∈ gotKeys j relax,
    LoadedPointer b e bias ops (pointer j l got (gotKeys j relax) k).place
      (symbolValue j l k) (moving j k)

theorem rebased (spec : manifest j l got relax pack = .ok fs)
    (valid : Valid image) (included : fields j l got relax ⊆ image.fields)
    {bias : Nat} {ops : List Relr.Mixed.Action}
    (exactLoad : Relr.Mixed.Exact 8 bias (field b e) fs ops) :
    Rebased j l got relax b e bias ops := by
  intro key member
  have ptr : pointer j l got (gotKeys j relax) key ∈ image.fields :=
    included (List.mem_append_right _ (List.mem_map_of_mem (f := pointer j l got (gotKeys j relax))
      (List.mem_append_left _ member)))
  exact loaded_pointer valid ptr rfl rfl (manifest_slot spec member) exactLoad

/-- The slot read by any unrelaxed next-RIP use has the winner's
value after every load bias and any ordering of the actual actions. -/
theorem link_rebased {opts : Options} {r : Request} (pie : opts.pie)
    (ok : link opts r = .ok b) :
    ∃ j l relax, ∃ plan : Plan, ∃ e : Parsed, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      plan.ValidFile b ∧ Relr.Elf.parse b = .ok e ∧
      fields j l (atId l (freshId j)) relax ⊆ (plan.image b).fields ∧
      ∀ bias (ops : List Relr.Mixed.Action), ops.Perm e.ops → Rebased j l (atId l (freshId j)) relax b e bias ops := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  obtain ⟨j,relax,inputs,mode,made⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,placed,same⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at same
  subst x
  obtain ⟨l,included,spec⟩ := pie_fields placed
  obtain ⟨valid,e,parsed,exactLoad⟩ := link_loaded ready ok
  refine ⟨j,l,relax,plan,e,inputs,mode,valid,parsed,included,?_⟩
  intro bias ops perm
  exact rebased spec valid.2 included (exactLoad bias ops perm)

private theorem distinct (ks : List Key) : ks.eraseDups.Nodup := by
  cases ks with
  | nil => simp
  | cons k ks =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by ks.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- All retained next-RIP uses of one key reach the same runtime
address. The allocation has one entry for that key and the loader
visits it once for a moving target, zero times for a fixed one. -/
theorem shared_after_load {plan : Plan} {bias : Nat} {ops : List Relr.Mixed.Action}
    (valid : plan.ValidFile b) (included : fields j l got relax ⊆ (plan.image b).fields)
    (loaded : Rebased j l got relax b e bias ops) (member : k ∈ gotKeys j relax) :
    let keys := gotKeys j relax
    keys.count k = 1 ∧ ∃ addr,
      LoadedPointer b e bias ops addr (symbolValue j l k) (moving j k) ∧
      ∀ p ∈ j.parts, ∀ a ∈ p.block.sites, Use.mk a [] ∈ uses j relax p →
        a.kind = .pc32 → a.addend = -4 → a.key = k →
        let f := indirect l got keys a
        ((bias : Int) + f.place + 4 + Form.signed.extend
          (Relr.value (Relr.Store.read (bytes b) f.file 4))) % modulus =
          ((bias : Int) + addr) % modulus := by
  have unique : (gotKeys j relax).Nodup := distinct _
  refine ⟨unique.count_of_mem member,_,loaded k member,?_⟩
  intro p live a site kept pc addend key
  have dest := (shared_slot valid.2 included live site kept pc addend).2.1
  rw [key] at dest
  unfold destination at dest
  dsimp only [Plan.image] at dest ⊢
  rw [Int.add_assoc (bias : Int) _ 4, Int.add_assoc, ← Int.add_emod_emod, dest]

end LinkReference.Pic
