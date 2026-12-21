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
    ∃ cmd vs, Invocation.parse r = .ok cmd ∧ cmd.output = a.name ∧
      Invocation.predict r = .ok ⟨p,o.dir.needed,vs⟩ ∧
      Publish.physical (image o) = some vs ∧
      let ds := ProofInput.libs e.providers
      let seq := Demand.marked cmd.job.opts p.os ds
      let xs := Link.slots (Publish.command cmd.job.opts p.os) p.os
      (∃ ids, MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq) = some ids ∧
        MirExec.namesAt seq ids = some o.dir.needed) ∧
      a.rows.length = (p.os.flatMap (Link.references xs)).length := by
  obtain ⟨cmd,vs,hc,hn,plan,words,loop,count,_⟩ := Invocation.publication a.checked mir
  obtain ⟨_,_,⟨needed,phys,_⟩,_,perm,_⟩ := a.matchesPlan
  have len := perm.length_eq
  simp only [List.length_map] at len
  exact ⟨cmd,vs,hc,hn,by rw [← show a.pair.left.main.dir.needed = _ from needed] at plan; exact plan,
    phys.trans words,by rw [← show a.pair.left.main.dir.needed = _ from needed] at loop; exact loop,
    len.trans count⟩

private theorem bound {c ds l n k} (agree : Tables l n)
    (ok : Publish.Bound c ds n k) : Publish.Bound c ds l k := by
  obtain ⟨_,_,syms,perm,ver⟩ := agree
  obtain ⟨d,s,t,v,found,order,row,name,info,undef,version,claimed,owner,visible,req⟩ := ok
  have same := congrArg (fun rs => rs[k.1+1]?) syms
  simp only [List.getElem?_map,row,Option.map_some] at same
  obtain ⟨u,hu,fields⟩ := Option.map_eq_some_iff.mp same
  simp only [symbol,Prod.mk.injEq,undef] at fields
  have entries := congrArg Relr.Dynamic.Versions.entries ver
  change l.ver.entries = n.ver.entries at entries
  exact ⟨d,s,u,v,found,order,hu,fields.1.trans name,fields.2.1.trans info,
    by simpa using fields.2.2.2.1,by rw [entries]; exact version,
    claimed,owner,visible,perm.mem_iff.mpr req⟩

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
      Publish.Bound c ds (image a.pair.left.main) (i,name) ∧
      Publish.Bound c ds (image a.pair.right.main) (i,name) := by
  obtain ⟨cmd',same,_,ok,_⟩ := Invocation.inputs a.checked
  rw [parsed] at same
  cases same
  obtain ⟨_,_,_,_,_,each⟩ := ProofInput.publication ok mir
  obtain ⟨d,s,img,res,src,id,physical,h⟩ := each i name row
  obtain ⟨_,_,left,right,_⟩ := a.matchesPlan
  exact ⟨d,s,img,res,src,id,physical,bound left h,bound right h⟩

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

private theorem word {x y : File} {base n pos : Nat} (lo : base ≤ pos) (hi : pos+8 ≤ base+n)
    (eq : read x base n = read y base n) : peek 8 x pos = peek 8 y pos := by
  apply congrArg Relr.value
  apply List.map_congr_left
  intro k hk
  have lt := List.mem_range.mp hk
  have bounds : pos+k-base < n := by omega
  have same := congrArg (fun z : List Nat => z[pos+k-base]?) eq
  simpa [Relr.Store.read,bounds,show base+(pos+k-base) = pos+k by omega] using same

theorem loaded (a : Certificate r b) (row : a.rows[i]? = some q) (xs ys : List Request) :
    let g := a.pair.left
    let h := a.pair.right
    let v := peek 8 (g.after g.main xs).mem q.row.site
    v = peek 8 (h.after h.main ys).mem q.row.site ∧ Installed g q v ∧ Installed h q v := by
  obtain ⟨l,d,_,_,_,_,_,_,each⟩ := a.matchesPlan
  obtain ⟨_,_,lo,hi,left,right⟩ := each (i,q) (List.mk_mem_indexed_iff_getElem?.mpr row)
  obtain ⟨⟨x,n,hx,_,lx⟩,⟨y,m,hy,_,ly⟩⟩ := sameData a.pair
  rw [hx] at l
  rw [hy] at d
  cases l
  cases d
  have same := word lo hi ((lx xs).trans (ly ys).symm)
  exact ⟨same,installed a.pair.left left xs,same.symm ▸ installed a.pair.right right ys⟩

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
          Link.translate c.imports os xs p.row o t = .ok s ∧
          s.address = p.row.v+t.slot.start+(Flow.Input.relAt src.b t.table t.index).offset ∧
          q.ordinal = i ∧ q.plt = false ∧ Wire.Decoded (Wire.layout .X86_64).t
            (Link.Complete.expected s) q ∧
          ∃ k z, e.result.records[k]? = some z ∧ z.ordinal = k ∧ z.plt = false ∧ key z = key q := by
  obtain ⟨_,_,_,_,perm,_,_,_,each⟩ := a.matchesPlan
  obtain ⟨ord,kind,_⟩ := each (i,q) (List.mk_mem_indexed_iff_getElem?.mpr row)
  have hit := perm.mem_iff.mp (List.mem_map_of_mem (f := key) (List.mem_of_getElem? row))
  obtain ⟨z,mem,same⟩ := List.mem_map.mp hit
  obtain ⟨k,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨cmd,parsed,_,ok,_⟩ := Invocation.inputs a.checked
  obtain ⟨f,hf,src,o,occ,inOs,read,t,s,table,rela,lt,slot,site,addr,hk,hp,decoded⟩ :=
    ProofInput.provenance ok mir pos
  refine ⟨cmd,parsed,f,hf,src,o,occ,inOs,read,t,s,table,rela,lt,slot,site,addr,ord,kind,?_,
    k,z,pos,hk,hp,same⟩
  simp only [key,Prod.mk.injEq] at same
  unfold Wire.Decoded
  rwa [← same.1,← same.2.1,← same.2.2.1,← same.2.2.2]

end LinkReference.Dynamic.Publication
