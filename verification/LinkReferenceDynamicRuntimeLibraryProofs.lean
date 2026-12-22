import LinkReferenceDynamicRuntimeBindings

/-! Read an ordinary import from a dependency's own dynamic tables.
Establish the winning definition or the unresolved weak case, and
the cell actually installed by that dependency's relocation batch. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Library
open Relr.Dynamic
open TlsUse.Dependencies

variable {x y : TlsUse.Image} {a b : Object} {s : Site} {k : Binding}

def Winner (os : List Object) (d : Runtime.Entry) (w : Option Runtime.Entry) :=
  let scope := (Runtime.entries os).map Runtime.Entry.sym
  match w with
  | none => search false scope d.sym = none
  | some t => t ∈ Runtime.entries os ∧ SelectedWith false scope d.sym t.sym

private theorem winner {os : List Object} {d : Runtime.Entry} {w}
    (hit : Runtime.choose false (Runtime.entries os) d.sym = .ok w) : Winner os d w := by
  cases w with
  | some t => exact Runtime.chosen hit
  | none =>
    unfold Runtime.choose at hit
    split at hit
    · exact ‹search false _ _ = none›
    · split at hit <;> cases hit

private theorem decoded {os : List Object} (ok : key os s = some k) :
    ∃ d w c, Runtime.atIndex s.obj s.row.index = some d ∧ Winner os d w ∧
      lower os s = .ok c ∧ Writes s d w c ∧ binding s d w = k := by
  cases read : Runtime.atIndex s.obj s.row.index with
  | none => simp [key,read] at ok
  | some d =>
    cases hit : Runtime.choose false (Runtime.entries os) d.sym with
    | error => simp [key,read,hit,Except.toOption] at ok
    | ok w =>
      cases step : lower os s with
      | error => simp [key,read,step,Except.toOption] at ok
      | ok c =>
        refine ⟨d,w,c,rfl,winner hit,rfl,?_⟩
        by_cases writes : Writes s d w c
        · exact ⟨writes,by simpa [key,read,hit,step,Except.toOption,guard,writes] using ok⟩
        · simp [key,read,hit,step,Except.toOption,guard,writes,failure] at ok

def Installed (g : Group x a) (s : Site) (k : Binding) :=
  s.obj ∈ g.libs ∧ ∃ rs, Runtime.records s.obj = .ok rs ∧ s.row ∈ rs ∧
    ∃ d w, Runtime.atIndex s.obj s.row.index = some d ∧ Winner (a::g.libs) d w ∧
      binding s d w = k ∧ ∃ c ∈ g.batches.flatten, Writes s d w c ∧
        ∀ cs, g.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
          Relr.Store.read (Runtime.loaded mem cs calls) c.site c.size =
            Runtime.content (Runtime.relocated mem cs) calls c

private theorem installed (g : Group x a) (member : s ∈ sites g)
    (ok : key (a::g.libs) s = some k) : Installed g s k := by
  obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp member
  cases records : Runtime.records o with
  | error => simp [records,Except.toOption] at h
  | ok rs =>
    simp only [records,Except.toOption,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil] at h
    obtain ⟨r,row,rfl⟩ := List.mem_map.mp h
    obtain ⟨hr,test⟩ := List.mem_filter.mp row
    simp only [Bool.and_eq_true] at test
    obtain ⟨d,w,c,ref,sel,act,writes,eq⟩ := decoded ok
    obtain ⟨cs,hcs,run⟩ := LinkObjects.read_all g.lowered o ho
    simp only [batch,records] at run
    obtain ⟨_,_,run⟩ := LinkObjects.bind_read run
    obtain ⟨_,read,run⟩ := LinkObjects.bind_read run
    cases read
    obtain ⟨out,hout,run⟩ := LinkObjects.bind_read run
    obtain ⟨_,_,run⟩ := LinkObjects.bind_read run
    cases run
    obtain ⟨cell,hcell,lowered⟩ := LinkObjects.read_all hout r
      (List.mem_filter.mpr ⟨hr,test.1.1⟩)
    have same : cell = c := Except.ok.inj (lowered.symm.trans act)
    subst cell
    have live := List.mem_flatten.mpr ⟨_,hcs,hcell⟩
    exact ⟨ho,rs,records,hr,d,w,ref,sel,eq,c,live,writes,
      fun _ sub safe mem calls => Runtime.effect safe mem calls _ (sub live)⟩

def Matches (l : Group x a) (r : Group y b) :=
  ∀ u ∈ sites l, ∃ v ∈ sites r, ∃ key, Installed l u key ∧ Installed r v key

theorem matched (l : Group x a) (r : Group y b) (cover : Covers l r) : Matches l r := by
  intro u hu
  obtain ⟨k,hk,v,hv,eq⟩ := cover u hu
  exact ⟨v,hv,k,installed l hu hk,installed r hv eq⟩

/-- The check covers every physical import in the library batch.
A missing counterpart requires an unresolved weak CRT slot and the
startup routines which account for it. -/
theorem accounted {o : Object} {rs : List Runtime.Record} {r : Runtime.Record}
    (l : Group x a) (other : Group y b) (cover : Covers l other) (member : o ∈ l.libs)
    (decoded : Runtime.records o = .ok rs) (row : r ∈ rs)
    (app : appRow x a o r) (request : imported o r) :
    Extra l o rs r ∨ ∃ t ∈ sites other, ∃ key,
      Installed l ⟨o,r⟩ key ∧ Installed other t key := by
  by_cases crt : Extra l o rs r
  · exact .inl crt
  right
  apply matched l other cover
  apply List.mem_flatMap.mpr
  refine ⟨o,member,?_⟩
  simp only [decoded,Except.toOption,Option.toList_some,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨row,by simp [app,request,crt]⟩,rfl⟩

theorem sameImports {z : Subject} {data : ByteArray} {p : Pair z data} (h : Agreement p) :
    Matches h.left h.right ∧ Matches h.right h.left :=
  ⟨matched _ _ h.imports.1,matched _ _ h.imports.2⟩

end LinkReference.Dynamic.RuntimeCompare.Application.Library
