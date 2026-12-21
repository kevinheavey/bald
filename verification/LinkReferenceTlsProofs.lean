import LinkReferenceRuntimeImage
import DynTlsLayout

/-! From packed contributions to template bytes and local-exec fields. -/
namespace LinkReference.Tls
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Dynamic.TlsLayout

theorem aligned (x a : Nat) (pos : 0 < a) :
    x ≤ align x a ∧ align x a < x+a ∧ align x a % a = 0 := by
  have eq := Nat.div_add_mod (x+a-1) a
  have lt := Nat.mod_lt (x+a-1) pos
  unfold align
  exact ⟨by omega,by omega,Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩⟩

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

theorem linear (out : header (template body ps) = some h) (mem : s ∈ template body ps)
    (yes : eligible false (view s)) :
    (view s).offset = h.offset + ((view s).addr-h.vaddr) := by
  have lo := (ranges out (List.mem_map_of_mem mem) yes).1
  obtain ⟨a,ok,rfl,_⟩ := envelope out
  obtain ⟨pre,x,post,eq,addr,_,off,_⟩ := ok.first
  have m : x ∈ (template body ps).map view :=
    (List.mem_filter.mp (show x ∈ ((template body ps).map view).filter (Mir.chosen false) by
      rw [eq]; simp)).1
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  have ls := ((packed ..).2.1 s mem).2.1
  have lt := ((packed ..).2.1 t mt).2.1
  simp only [view,Slot.base,Mir.finish] at lo addr off ⊢
  omega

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
