import LinkReferenceDynamicPublication
import LinkReferenceDynamicProofs
import LinkReferenceDynamicDataProofs

/-! A physical record in a fresh Lean link comes from the same input
occurrence as a Bald record. Compare the loaded words independently of
the two ordinals and any calls performed before reading the field. -/
namespace LinkReference.Dynamic.Publication
open Relr.Dynamic Relr.Elf Relr.Store Compare

variable {r : Invocation.Request} {j : Job} {b : ByteArray} {text : String}
  {q : Parity.Request} {i : Nat}

/-- The same input-only prediction and the validated retention loop
account for the freshly generated image, including physical VERSYM words. -/
theorem predicted (a : Certificate r b) (mir : MirExec.validate text) :
    let e := a.native
    let p := e.result.plan
    let o := a.pair.left.main
    ∃ cmd vs ws, Invocation.parse r = .ok cmd ∧ cmd.output = a.name ∧
      Invocation.predict r = .ok ⟨p,o.dir.needed,vs⟩ ∧
      Publish.physical e.result.mixed = some vs ∧ Publish.physical (image o) = some ws ∧
      (indices (image o) e.result.mixed).Perm (List.range e.result.mixed.raw.length) ∧
      VersionWords (image o) e.result.mixed ws vs ∧
      let ds := ProofInput.libs e.providers
      let seq := Demand.marked cmd.job.opts p.os ds
      let xs := Link.slots (Publish.command cmd.job.opts p.os) p.os
      (∃ ids, MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq) = some ids ∧
        MirExec.namesAt seq ids = some o.dir.needed) ∧
      a.rows.length = (p.os.flatMap (Link.references xs)).length := by
  obtain ⟨cmd,vs,hc,hn,plan,words,loop,count,_⟩ := Invocation.publication a.checked mir
  obtain ⟨_,_,⟨needed,slots,_,_,_,_,_,ws,left,ns,right,agree⟩,_,perm,_⟩ := a.matchesPlan
  have physical : Publish.physical (image a.pair.left.main) = some ws := by simpa using left
  rw [words] at right
  simp at right
  subst ns
  have len := perm.length_eq
  simp only [List.length_map] at len
  exact ⟨cmd,vs,ws,hc,hn,by rw [← show a.pair.left.main.dir.needed = _ from needed] at plan; exact plan,
    words,physical,slots,agree,by rw [← show a.pair.left.main.dir.needed = _ from needed] at loop; exact loop,
    len.trans count⟩

private theorem bound {c ds l n a b k} (agree : Tables l n a b)
    (ok : Publish.Bound c ds n k) :
    ∃ i, ordinal l n (i+1) = k.1+1 ∧ Publish.Bound c ds l (i,k.2) := by
  obtain ⟨_,slots,_,perm,_,_,each,_⟩ := agree
  obtain ⟨d,s,t,v,found,order,row,name,info,undef,version,claimed,owner,visible,req⟩ := ok
  have lt := (List.getElem?_eq_some_iff.mp row).choose
  obtain ⟨i,mem,idx⟩ := List.mem_map.mp (slots.mem_iff.mpr (List.mem_range.mpr lt))
  have h := each i mem
  rw [idx] at h
  obtain ⟨zero,entries,_,_,_,u,hu,t',ht,un,ui,_,values⟩ := h
  rw [row] at ht
  simp at ht
  subst t'
  have sh : u.shndx = 0 := by rcases values with e|e <;> simp_all
  cases i with
  | zero => exact False.elim (Nat.succ_ne_zero _ (zero.mp rfl))
  | succ i =>
    exact ⟨i,idx,d,s,u,v,found,order,by simpa using hu,un.trans name,ui.trans info,sh,
      entries.trans version,claimed,owner,visible,perm.mem_iff.mpr req⟩

/-- The version requirement at an import in either root names the
selected provider. Recover the definition from that library's bytes. -/
theorem provider (a : Certificate r b) (mir : MirExec.validate text)
    {cmd : Invocation.Command} (parsed : Invocation.parse r = .ok cmd)
    {name} (row : (Publish.command cmd.job.opts a.native.result.plan.os).imports[i]? = some name) :
    let e := a.native
    let c := cmd.job.opts
    let ds := Demand.scope c e.result.plan.os (ProofInput.libs e.providers)
    ∃ d s img, Select.resolve ds (Demand.query c name) = some (d,s) ∧
      e.providers[d.id]? = some img ∧ img.dir.soname = d.soname ∧ Select.Physical img s ∧
      Publish.Bound c ds e.result.mixed (i,name) ∧
      (∃ k, ordinal (image a.pair.left.main) e.result.mixed (k+1) = i+1 ∧
        Publish.Bound c ds (image a.pair.left.main) (k,name)) ∧
      (∃ k, ordinal (image a.pair.right.main) e.result.mixed (k+1) = i+1 ∧
        Publish.Bound c ds (image a.pair.right.main) (k,name)) := by
  obtain ⟨cmd',same,_,ok,_⟩ := Invocation.inputs a.checked
  rw [parsed] at same
  cases same
  obtain ⟨_,_,_,_,_,each⟩ := ProofInput.publication ok mir
  obtain ⟨d,s,img,res,src,id,physical,h⟩ := each i name row
  obtain ⟨_,_,left,right,_⟩ := a.matchesPlan
  exact ⟨d,s,img,res,src,id,physical,h,bound left h,bound right h⟩

def Installed (g : Group j b) (q : Parity.Request) (v : Nat) :=
  let d := q.row.explicitAddend
  (q.row.raw = 8 ∧ q.index = 0 ∧ v = (g.main.src.bias+d) % 2^64) ∨
  (q.row.raw = 1 ∧ q.index ≠ 0 ∧ ∃ s w, g.main.symbols[q.index]? = some s ∧
    ResolvedWith false (scopeOf g.objects) s w ∧ v = (w+d) % 2^64)

private theorem installed (g : Group j b) (site : AtSite g.main q) (xs : List Request) :
    Installed g q (peek 8 (g.after g.main xs).mem q.row.site) := by
  have h := (((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2 xs).1
  rcases site with ⟨t,k,mem⟩ | ⟨t,k,s,hs,mem⟩
  · exact .inl ⟨t,k,h.rows _ mem⟩
  · obtain ⟨v,hv,val⟩ := h.rows _ mem
    exact .inr ⟨t,k,s,v,by simpa using hs,hv,val⟩

private theorem observed {g : Group j b} {vals : List Nat} {p n : Nat}
    (checked : literals g = .ok vals) (loc : (region j g.main).toOption = some (p,n)) :
    Separate g.main p n ∧ ∀ k < n, touched g.main (p+k) = false → ∀ history,
      vals[k]? = some ((g.after g.main history).mem (p+k)) := by
  unfold literals at checked
  obtain ⟨⟨x,y⟩,hx,checked⟩ := Dir.bound checked
  rw [hx] at loc
  cases loc
  dsimp only at checked
  split at checked
  · rename_i gap
    cases checked
    refine ⟨gap,fun k lt away history => ?_⟩
    have stable : read (g.after g.main history).mem p n = read (g.after g.main []).mem p n :=
      Lazy.stableRange (policy := policy) (o := g.main) _ (.inr (.inr gap)) history
    have h := congrArg (fun xs : List Nat => xs[k]?) stable
    simp [Relr.Store.read,lt] at h
    simp [lt,away,h]
  · contradiction

private theorem steady (g : Group j b) {p n : Nat} (gap : Separate g.main p n)
    (lo : p ≤ q.row.site) (hi : q.row.site+8 ≤ p+n) (xs : List Request) :
    readWord g q xs = readWord g q [] := by
  have away : Separate g.main q.row.site 8 := by
    intro x hx
    have h := gap x hx
    omega
  exact congrArg Relr.value (Lazy.stableRange (policy := policy) (o := g.main)
    (scopeOf g.objects) (.inr (.inr away)) xs)

/-- A literal survives both independent histories. Every other byte is
covered by a reference row checked against a physical native row. -/
theorem coverage (a : Certificate r b) (k : Nat) (lt : k < a.native.result.plan.payload.length)
    (xs ys : List Request) :
    let x := base a.pair + k
    let y := a.native.result.plan.row.v + k
    let g := a.pair.left
    let h := a.pair.right
    (touched g.main x = false ∧ touched h.main y = false ∧
      (g.after g.main xs).mem x = (h.after h.main ys).mem y) ∨
    ∃ q ∈ a.rows, q.row.site ≤ x ∧ x < q.row.site+8 := by
  obtain ⟨l,d,_,_,_,_,_,_,all,_⟩ := a.matchesPlan
  obtain ⟨same,covered⟩ := all k (List.mem_range.mpr lt)
  cases hit : touched a.pair.left.main (base a.pair+k) with
  | true => exact .inr (covered hit)
  | false =>
    have other := same.symm.trans hit
    exact .inl ⟨hit,other,Option.some.inj (((observed a.pair.lean l).2 k lt hit xs).symm.trans
      ((observed a.pair.alternate d).2 k lt other ys))⟩

theorem loaded (a : Certificate r b) (row : a.rows[i]? = some q) (xs ys : List Request) :
    let g := a.pair.left
    let h := a.pair.right
    let u := readWord g q xs
    ∃ z ∈ a.native.result.records, key z = key (translated a.pair a.native q) ∧
      let v := readWord h z ys
      relatedWord (base a.pair) a.native.result.plan.row.v q.row.raw u v ∧
      Installed g q u ∧ Installed h z v := by
  obtain ⟨l,d,_,_,_,_,_,_,_,each⟩ := a.matchesPlan
  obtain ⟨_,_,lo,hi,left,z,mem,keyEq,low,high,right,eq⟩ :=
    each (i,q) (List.mk_mem_indexed_iff_getElem?.mpr row)
  refine ⟨z,mem,keyEq,?_,installed a.pair.left left xs,installed a.pair.right right ys⟩
  rw [steady _ (observed a.pair.lean l).1 lo hi xs,
      steady _ (observed a.pair.alternate d).1 low high ys]
  exact eq

/-- Multiplicities agree in both directions. A native relocation
cannot be ignored just because it lies in another output section. -/
theorem records (a : Certificate r b) :
    (a.rows.map (key ∘ translated a.pair a.native)).Perm (a.native.result.records.map key) ∧
    ∀ z ∈ a.native.result.records, ∃ q ∈ a.rows, key z = key (translated a.pair a.native q) := by
  obtain ⟨_,_,_,_,perm,_⟩ := a.matchesPlan
  refine ⟨perm,fun z hz => ?_⟩
  obtain ⟨q,mem,h⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem (f := key) hz))
  exact ⟨q,mem,h.symm⟩

private theorem live {c : Link.Cmd} {os : List Gc.UnitFile} {n : Nat} {s : Merge.Slot}
    (slot : Link.slotAt (Link.slots c os) n = some s) :
    Gc.Reach (Gc.derive os c.gc) n := by
  have mem : s.claim ∈ Link.group c os := by
    rw [← Merge.origins false 0 (Link.group c os)]
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some slot)
  unfold Link.slotAt at slot
  have selected := List.find?_some slot
  have node : Link.node s.claim.input = n := eq_of_beq selected
  obtain ⟨_,x,_,hx,h⟩ := (Link.contribution ..).mp mem
  have same : s.claim.input = x := by
    simp [Merge.route,Merge.winner] at h
    exact congrArg Merge.Claim.input h.symm
  rw [← node,same]
  exact hx

/-- Locate the source of any Lean RELA record, including an archive
member and a repeated reference to a previously encountered symbol. -/
theorem provenance (a : Certificate r b) (mir : MirExec.validate text)
    (row : a.rows[i]? = some q) :
    let e := a.native
    let p := e.result.plan
    let os := p.os
    ∃ cmd, Invocation.parse r = .ok cmd ∧
      let c := Publish.command cmd.job.opts os
      let xs := Link.slots c os
      ∃ f ∈ (Link.extract c e.inputs).chosen, ∃ (src : ProofInput.Occurrence) (o : Gc.UnitFile),
        (ProofInput.occurrences cmd.job e.groups)[f.id-1]? = some src ∧ o ∈ os ∧
        Gc.readUnit src.b (f.id-1) true = .ok o ∧
        ∃ (t : Link.Source) (s : Backend.Site), t.table ∈ o.headers ∧ t.table.kind = 4 ∧
          t.index < t.table.size/24 ∧ Link.slotAt xs (Gc.node o.id t.table.info) = some t.slot ∧
          Gc.Reach (Gc.derive os c.gc) (Gc.node o.id t.table.info) ∧
          Link.translate c.imports os xs p.row o t = .ok s ∧
          s.address = p.row.v+t.slot.start+(Flow.Input.relAt src.b t.table t.index).offset ∧
          q.ordinal = i ∧ q.plt = false ∧ Wire.Decoded (Wire.layout .X86_64).t
            (Link.Complete.expected s) (translated a.pair e q) ∧
          ∃ k z, e.result.records[k]? = some z ∧ z.ordinal = k ∧ z.plt = false ∧
            key z = key (translated a.pair e q) ∧
            Wire.Decoded (Wire.layout .X86_64).t (Link.Complete.expected s) z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,each⟩ := a.matchesPlan
  obtain ⟨ord,kind,_,_,_,z,mem,same,_⟩ := each (i,q) (List.mk_mem_indexed_iff_getElem?.mpr row)
  obtain ⟨k,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨cmd,parsed,_,ok,_⟩ := Invocation.inputs a.checked
  obtain ⟨f,hf,src,o,occ,inOs,read,t,s,table,rela,lt,slot,site,addr,hk,hp,decoded⟩ :=
    ProofInput.provenance ok mir pos
  refine ⟨cmd,parsed,f,hf,src,o,occ,inOs,read,t,s,table,rela,lt,slot,live slot,site,addr,ord,kind,?_,
    k,z,pos,hk,hp,same,decoded⟩
  simp only [key,Prod.mk.injEq] at same
  unfold Wire.Decoded
  rwa [← same.1,← same.2.1,← same.2.2.1,← same.2.2.2]

end LinkReference.Dynamic.Publication
