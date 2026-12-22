import LinkReferenceRuntimeImage
import DynTlsLayout

/-! From packed contributions to template bytes and local-exec fields. -/
namespace LinkReference.Tls
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Dynamic.TlsLayout

theorem aligned (x a : Nat) (pos : 0 < a) :
    x ≤ align x a ∧ align x a < x+a ∧ align x a % a = 0 := by
  obtain ⟨lo,eq,hi⟩ := Packing.rounded pos x
  exact ⟨lo,hi,eq⟩

theorem packed (pos file cursor : Nat) (ps : List Part) :
    (pack pos file cursor ps).map Slot.part = ps ∧
    (∀ s ∈ pack pos file cursor ps, pos+cursor ≤ s.pos ∧
      s.file + pos = file + s.pos ∧ (s.pos-pos) % max 1 s.part.alignment = 0) ∧
    (pack pos file cursor ps).Pairwise (fun s t => s.stop ≤ t.pos) := by
  induction ps generalizing cursor with
  | nil => simp [pack]
  | cons p ps ih =>
    let x := align cursor (max 1 p.alignment)
    have a := aligned cursor (max 1 p.alignment) (by omega)
    obtain ⟨same,each,order⟩ := ih (x+p.size)
    rw [pack,List.map_cons,List.pairwise_cons,List.forall_mem_cons]
    refine ⟨congrArg (p :: ·) same,⟨⟨Nat.add_le_add_left a.1 _,?_,?_⟩,?_⟩,?_,order⟩
    · simp only; omega
    · simpa only [Nat.add_sub_cancel_left] using a.2.2
    · intro s m
      obtain ⟨lo,line,ok⟩ := each s m
      exact ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_trans a.1 (Nat.le_add_right ..)) _) lo,line,ok⟩
    · intro t m
      simpa only [Slot.stop,Nat.add_assoc] using (each t m).1

theorem ordered (body : Nat) (ps : List Part) :
    (template body ps).map Slot.part =
      ps.filter (fun p => !p.zeroFill) ++ ps.filter Part.zeroFill ∧
    (template body ps).Pairwise (fun s t => s.stop ≤ t.pos) ∧
    (template body ps).Pairwise (fun s t => s.part.zeroFill → t.part.zeroFill) := by
  unfold template
  refine ⟨(packed ..).1,(packed ..).2.2,?_⟩
  let rel := fun (p q : Part) => p.zeroFill = true → q.zeroFill = true
  apply (List.pairwise_map (R := rel) (f := Slot.part)).mp
  rw [(packed ..).1,List.pairwise_append]
  refine ⟨List.pairwise_of_forall_mem_list ?_,List.pairwise_of_forall_mem_list ?_,?_⟩
  · intro p hp q _ h
    simpa [h] using (List.mem_filter.mp hp).2
  · exact fun _ _ q hq _ => (List.mem_filter.mp hq).2
  · exact fun _ _ q hq _ => (List.mem_filter.mp hq).2

variable {body : Nat} {ps : List Part} {h : Mir.Header} {s : Slot}

private theorem minimum (out : header (template body ps) = some h) :
    ∃ s ∈ template body ps, (view s).addr = h.vaddr ∧ (view s).offset = h.offset := by
  obtain ⟨a,ok,rfl,_⟩ := envelope out
  obtain ⟨pre,x,post,eq,addr,_,off,_⟩ := ok.first
  have m : x ∈ (template body ps).map view :=
    (List.mem_filter.mp (show x ∈ ((template body ps).map view).filter (Mir.chosen false) by
      rw [eq]; simp)).1
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  exact ⟨t,mt,addr,off⟩

theorem linear (out : header (template body ps) = some h) (mem : s ∈ template body ps)
    (yes : eligible false (view s)) :
    (view s).offset = h.offset + ((view s).addr-h.vaddr) := by
  have lo := (ranges out (List.mem_map_of_mem mem) yes).1
  obtain ⟨t,mt,addr,off⟩ := minimum out
  have ls := ((packed ..).2.1 s mem).2.1
  have lt := ((packed ..).2.1 t mt).2.1
  simp only [view,Slot.base] at lo addr off ⊢
  omega

private theorem header_max (out : header (template body ps) = some h)
    (used : ∀ s ∈ template body ps, eligible false (view s)) :
    ∃ p ∈ ps, h.align = max 1 p.alignment ∧ granularity ps = max page h.align := by
  have nonempty : ps.map Part.alignment ≠ [] := by
    intro empty
    have eq := List.map_eq_nil_iff.mp empty
    simp [eq,header,template,arranged,pack,Mir.layout] at out
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp (List.max_mem nonempty)
  have parts (q : Part) : q ∈ ps ↔ q ∈ (template body ps).map Slot.part := by
    rw [(ordered body ps).1]
    cases z : q.zeroFill <;> simp [z]
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp ((parts p).mp mem)
  have lo := (ranges out (List.mem_map_of_mem ms) (used s ms)).2.2.1
  obtain ⟨a,ok,rfl,_⟩ := envelope out
  have hi := (ok.tight _ _ (max 1 s.part.alignment) (by omega) (by
    intro x mx
    have r := ok.ranges x mx
    refine ⟨r.2.1,?_,r.2.2.2⟩
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mx).1
    have le := List.le_max_of_mem (List.mem_map_of_mem (f := Part.alignment)
      ((parts t.part).mpr (List.mem_map_of_mem mt)))
    simp only [view]
    omega)).2.2
  simp only [view,Mir.finish] at lo
  refine ⟨s.part,mem,Nat.le_antisymm hi lo,?_⟩
  rw [granularity,List.foldl_max_eq_max nonempty,← eq]
  change _ = max page a.align
  rw [Nat.le_antisymm hi lo]
  simp [← Nat.max_assoc,page]

private theorem divides_load {a : Nat} {n : Nat} (pow : a = 2^n) :
    a ∣ max page a := by
  rw [Nat.max_def]
  split
  · exact Nat.dvd_refl _
  · rw [pow,show page = 2^12 by decide]
    apply (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr
    rw [← pow]
    exact Nat.le_of_not_ge (by assumption)

private theorem first_offset {pos file : Nat} {parts : List Part}
    (out : header (pack pos file 0 parts) = some h) :
    ∃ s ∈ pack pos file 0 parts, (view s).addr = origin+pos ∧ (view s).offset = file := by
  cases parts with
  | nil => simp [pack,header,Mir.layout] at out
  | cons q qs =>
    refine ⟨_,List.mem_cons_self,?_⟩
    have zero : align 0 (max 1 q.alignment) = 0 := by
      simp [align,Packing.roundTo,Nat.div_eq_of_lt (show max 1 q.alignment-1 < max 1 q.alignment by omega)]
    simp only [view,Slot.base,zero,Nat.add_zero,and_self]

private theorem beginning (out : header (template body ps) = some h)
    (used : ∀ s ∈ template body ps, eligible false (view s))
    (va : origin + body ≤ align (origin+body) (granularity ps)) :
    h.vaddr = align (origin+body) (granularity ps) ∧
    h.offset = align (if ps.all Part.zeroFill then 0 else body) (granularity ps) := by
  obtain ⟨s,ms,addr,off⟩ := first_offset out
  rw [Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right ..) va)] at addr
  have line := linear out ms (used s ms)
  have upper := (ranges out (List.mem_map_of_mem ms) (used s ms)).1
  have lower : align (origin+body) (granularity ps) ≤ h.vaddr := by
    obtain ⟨t,mt,atStart,_⟩ := minimum out
    have bound := ((packed ..).2.1 t mt).1
    change origin + t.pos = h.vaddr at atStart
    rw [← atStart,Nat.add_comm origin t.pos]
    rw [Nat.add_zero] at bound
    exact Nat.sub_le_iff_le_add.mp bound
  rw [addr] at upper line
  have eq := Nat.le_antisymm upper lower
  rw [eq,Nat.sub_self,Nat.add_zero,off] at line
  exact ⟨eq,line.symm⟩

/-- PT_TLS and its writable PT_LOAD begin at aligned addresses and
file offsets. The first input can request less alignment than a later
NOBITS section, and the image origin need not be a multiple of either. -/
theorem header_alignment (out : header (template body ps) = some h)
    (used : ∀ s ∈ template body ps, eligible false (view s))
    (powers : ∀ p ∈ ps, ∃ n : Nat, max 1 p.alignment = 2^n) :
    h.vaddr % h.align = 0 ∧ h.offset % h.align = 0 ∧
    h.vaddr % max page h.align = 0 ∧ h.offset % max page h.align = 0 := by
  obtain ⟨p,mp,ha,hg⟩ := header_max out used
  obtain ⟨n,pow⟩ := powers p mp
  have div : h.align ∣ granularity ps := by
    rw [hg]
    exact divides_load (ha.trans pow)
  let g := granularity ps
  have positive : 0 < g := by
    rw [show g = max page h.align from hg]
    exact Nat.lt_of_lt_of_le (by decide : 0 < page) (Nat.le_max_left ..)
  have va := aligned (origin+body) g positive
  have ff := aligned (if ps.all Part.zeroFill then 0 else body) g positive
  obtain ⟨start,disk⟩ := beginning out used va.1
  rw [start,disk,← hg]
  exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero va.2.2)),
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero ff.2.2)),va.2.2,ff.2.2⟩

theorem tail (out : header (template body ps) = some h) (mem : s ∈ template body ps)
    (yes : eligible false (view s)) (zero : s.part.zeroFill) :
    h.vaddr+h.filesz ≤ (view s).addr := by
  have lo := (ranges out (List.mem_map_of_mem mem) yes).1
  obtain ⟨a,ok,rfl,_⟩ := envelope out
  have cap := ok.tight a.memEnd (view s).addr a.align ok.align (by
    intro x mx
    have bound := ok.ranges x mx
    refine ⟨bound.2.1,bound.2.2.1,?_⟩
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mx).1
    intro data
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mt
    have order := (ordered body ps).2
    rcases Nat.lt_or_ge j i with lt | le
    · have before := List.pairwise_iff_getElem.mp order.1 j i hj hi lt
      simp only [Slot.stop,view,Slot.base] at before ⊢
      omega
    · have z : (template body ps)[j].part.zeroFill := by
        rcases Nat.eq_or_lt_of_le le with rfl | lt
        · exact zero
        · exact List.pairwise_iff_getElem.mp order.2 i j hi hj lt zero
      simp [view,z] at data)
  simp only [Mir.finish] at lo ⊢
  omega

/-- For every live TLS contribution the loader reads the file bytes
or supplies zeros, including in the presence of alignment gaps. -/
theorem template_bytes (out : header (template body ps) = some h)
    (mem : s ∈ template body ps) (yes : eligible false (view s))
    (file : ByteArray) (i : Nat) (lt : i < s.part.size) :
    (Relr.Dynamic.Tls.template file (segment h))[s.base.address-h.vaddr+i]? =
      some (if s.part.zeroFill then 0 else Relr.Elf.bytes file (s.file+i)) := by
  cases z : s.part.zeroFill with
  | true => exact (zero_fill out (List.mem_map_of_mem mem) yes (tail out mem yes z)
      file (fun _ => 0) 0 i lt).2.2.1
  | false => exact (initialized out (List.mem_map_of_mem mem) yes z (linear out mem yes)
      file (fun _ => 0) 0 i lt).2.1

/-- Read back the actual field in the emitted file. Adding the installed
TP recovers the target at the corresponding offset in any thread block. -/
theorem local_exec {x : Runtime.Image} {b : ByteArray} (ok : x.encode = some b)
    {a : Site} {d : Defn} {tp : Nat}
    (winner : a.key.bind (oracle x.source.input) = some d) (tls : d.kind = 6)
    (address : a.kind.isSize = false)
    (live : lower (lookup x.source.input) tp a ∈ sites x.source (oracle x.source.input))
    (actual : Nat) :
    let f := place x.placement (oracle x.source.input) (lower (lookup x.source.input) tp a)
    (loaded (observed x.source x.placement b).image f + actual) % modulus =
      ((target x.placement d : Int) + a.addend + actual - tp) % modulus := by
  intro f
  have cert := (Runtime.Image.correct ok).2
  have m : f ∈ (observed x.source x.placement b).image.fields :=
    List.mem_map_of_mem (f := place x.placement (oracle x.source.input)) live
  rw [loaded_ok cert.valid m]
  simp [f,lower,lookup_oracle,winner,tls,address,place,targetFor,signed64,modulus]
  split <;> omega

end LinkReference.Tls
