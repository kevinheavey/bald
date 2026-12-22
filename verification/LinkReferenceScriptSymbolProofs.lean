import LinkReferenceScriptSymbols
import LinkReferenceBoundaryProofs
import LinkReferenceScriptProofs

/-! Connect the chosen symbols to the interpreter, the output symbol
table, and the bytes loaded at every use. -/
namespace LinkReference.ScriptSymbols
open LinkResolve LinkPlan LinkLayout LinkObjects Relr.Elf Relr.Elf.Objects Relr.Dynamic Packing
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable {opt : LinkOptions} {external : Option Nat} {build : LinkOptions → ResultOf α}
  {observe : α → ResultOf Job} {result : α} {ds : List Declaration} {xs : List Assignment}
  {j : Job} {r : Request} {b : ByteArray} {a : Assignment}

/-- A DEFINED test on a referenced object name sees exactly the
resolver's selected winners, even before allocating their storage. -/
theorem declared {cs n} (size : Nat) :
    n ∈ ((ScriptLayout.globals j cs).start size).declared ↔
      n ∈ ScriptLayout.imports cs false ∧
      (lookup j.source.input (key (n.toList.map Char.toNat))).isSome := by
  constructor
  · intro m
    obtain ⟨⟨s,d⟩,win,rfl⟩ := List.mem_map.mp m
    have w := ScriptLayout.winner win
    exact ⟨w.1,Option.isSome_iff_exists.mpr ⟨d,w.2⟩⟩
  · rintro ⟨m,found⟩
    obtain ⟨d,win⟩ := Option.isSome_iff_exists.mp found
    exact List.mem_map.mpr ⟨(n,d),List.mem_filterMap.mpr ⟨n,m,by simp [win]⟩,rfl⟩

/-- Installing an input's winning label at emission supplies precisely
the target address used by the relocation engine. -/
theorem object_value {cs n d} {s : Slot} (file : Executable j b)
    (mem : s ∈ slots j) (used : n ∈ ScriptLayout.imports cs false)
    (win : lookup j.source.input (key (n.toList.map Char.toNat)) = some d)
    (id : d.sectionId = s.part.block.id) (e : Script.Env) :
    (n,target (layout j) d,e.body) ∈
      ((ScriptLayout.globals j cs).insert e s.part s.base.address).symbols := by
  rw [target,id,address file.2.placed mem]
  apply ScriptLayout.placed_symbol _ _ _ id
  exact List.mem_filterMap.mpr ⟨n,used,by simp [win]⟩

/-- Selection uses only the provisional names. The values installed
before relocation must be exactly those recomputed on the final job. -/
theorem resolved (ok : resolve opt external build observe = .ok result)
    (decl : declarations opt = .ok ds) (active : ds ≠ []) :
    ∃ trial first xs last, build (supply opt (ds.map placeholder)) = .ok trial ∧
      observe trial = .ok first ∧ measure first ds external = .ok xs ∧
      build (supply opt xs) = .ok result ∧ observe result = .ok last ∧
      stable first last ds xs external := by
  unfold resolve at ok
  obtain ⟨decls,parsed,ok⟩ := bind_read ok
  rw [decl] at parsed
  cases parsed
  rw [ite_eq_right (by simpa using active)] at ok
  obtain ⟨trial,provisional,ok⟩ := bind_read ok
  obtain ⟨first,start,ok⟩ := bind_read ok
  obtain ⟨xs,placed,ok⟩ := bind_read ok
  obtain ⟨final,rebuilt,ok⟩ := bind_read ok
  obtain ⟨last,observed,ok⟩ := bind_read ok
  obtain ⟨_,pass,ok⟩ := bind_read ok
  cases ok
  refine ⟨trial,first,xs,last,provisional,start,placed,rebuilt,observed,?_⟩
  unfold need at pass
  split at pass <;> simp_all

private theorem read_member {ps} {p : Plan ps} (ok : ds.mapM (read p) = .ok xs) (m : a ∈ xs) :
    ∃ d ∈ ds, read p d = .ok a := by
  induction ds generalizing xs with
  | nil => cases ok; contradiction
  | cons d ds ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,h,ok⟩ := bind_read ok
    obtain ⟨ys,tail,ok⟩ := bind_read ok
    cases ok
    rcases List.mem_cons.mp m with rfl | rest
    · exact ⟨d,List.mem_cons_self,h⟩
    obtain ⟨e,em,value⟩ := ih tail rest
    exact ⟨e,List.mem_cons_of_mem _ em,value⟩

theorem evaluated {first : Job} (same : stable first j ds xs external) (m : a ∈ xs) :
    ∃ p, evaluate j external = some p ∧ ∃ d ∈ ds, ∃ k,
      p.symbols.lookup d.spelling = some (a.value,k) ∧ d.name.bytes = a.name.bytes ∧
      owner p.groups p.symbols d k a.value = .ok a.owner := by
  have replay := same.2.2
  cases measured : measure j ds external with
  | error => simp [measured,Except.toOption] at replay
  | ok ys =>
    have eq : ys.map view = xs.map view := by simpa [measured,Except.toOption] using replay
    have hit : view a ∈ ys.map view := eq.symm ▸ List.mem_map_of_mem m
    obtain ⟨x,xm,matchView⟩ := List.mem_map.mp hit
    unfold measure at measured
    split at measured <;> try contradiction
    rename_i p placed
    obtain ⟨d,dm,binding⟩ := read_member measured xm
    unfold read at binding
    split at binding <;> try contradiction
    rename_i value k found
    obtain ⟨o,own,binding⟩ := bind_read binding
    cases binding
    simp only [view,Prod.mk.injEq] at matchView
    obtain ⟨name,value,sect⟩ := matchView
    refine ⟨p,placed,d,dm,k,?_,name,?_⟩
    · rw [← value]; exact found
    · rw [← value,← sect]; exact own

theorem published (ok : prepare r = .ok j) (file : Executable j b)
    (m : a ∈ r.options.definitions) :
    let t := outputTables j
    ∃ i sym, readInfoAs 8 2 b = .ok t.decoded ∧ t.decoded.symbols[i]? = some sym ∧
      t.firstGlobal ≤ i ∧ sym.name = a.name.bytes ∧ sym.sect = a.index ∧
      sym.value = a.value ∧ sym.size = 0 := by
  rw [← options_eq ok] at m
  have label : assignedLabel j a ∈ labels j := List.mem_append_right _ (List.mem_map_of_mem m)
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_tail ((output_labels j).mpr label))
  have row := (directory_correct ok file).2.2.2.2.1 i _ slot
  exact ⟨i,_,readback ok file,row.1,
    Nat.le_of_not_gt (fun h => (by decide : (16:Nat) / 16 ≠ 0) ((global_boundary slot).mp h)),
    rfl,rfl,rfl,rfl⟩

/-- The relocation base stays zero even for a section-associated
assignment. The script has already incorporated the output address. -/
theorem relocated (ok : prepare r = .ok j) {l : Layout} (file : Implements j l b)
    (m : a ∈ r.options.definitions) {x : Site}
    (live : x ∈ sites j.source (oracle j.source.input)) (use : x.key = some (key a.name.bytes)) :
    let pos := (atId l x.owner).address + x.offset
    let base := match x.kind with
      | .pc8 | .pc16 | .pc32 | .pc64 | .plt32 => pos
      | _ => 0
    let v := if x.kind.isSize then 0 else a.value
    memory b pos x.kind.form.width =
      (Relr.octets x.kind.form.width (x.kind.form.bits ((v : Int) + x.addend - base))).map some := by
  have win := assignment_wins ok m
  rw [lookup_oracle] at win
  rw [← options_eq ok] at m
  have addr : target l a.defn = a.value := by
    change (atId l 0).address + a.value = _
    rw [file.1.2.1.1 _ (assignment_base m),Nat.zero_add]
  have length : a.defn.size = 0 := rfl
  have stored := (loaded file (supported ok) live).2
  cases h : x.kind <;>
    simpa [LinkPlan.place,use,win,h,targetFor,LinkLayout.Kind.isSize,addr,length,Field.write,Field.width,
      Field.expression,Field.base,Relr.FileHistory.word,Relr.order] using stored

end LinkReference.ScriptSymbols
