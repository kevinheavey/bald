import LinkReferenceDynamicHost

/-! Publication without an executable records an obligation. Checking
the same bytes against a host supplies a winning, typed definition for
each obligation, and proves its value through every binding history. -/
namespace LinkReference.Dynamic.Host
open Relr.Elf Relr.Dynamic

namespace Scoped
variable {j : Asked} {src : Source} {libraries : List Source} {exe : ByteArray} {i : Import} {k : Nat}

theorem obligation {h : Option ByteArray} (c : Scoped j src libraries h)
    (row : (k,i) ∈ j.rows) (req : required j i) :
    i.version = none ∧ ∃ s, c.obj.symbols[k]? = some s ∧ s.name = i.name ∧
      s.versionName = none ∧ s.defined = false ∧ s.weak = false ∧ s.visibility = 0 ∧
      s.bindLocal = false ∧ (∃ r ∈ c.obj.rs, r.expr.ref = some s) ∧
      (c.hosts ≠ [] → Supplied j (k) i c.hosts c.objects s) := by
  obtain ⟨s,hs,name,needed,supply⟩ := c.requiredRows _ row
  obtain ⟨ver,v,d,w,t,l,r⟩ := needed req
  exact ⟨ver,s,by simpa using hs,name,v,d,w,t,l,r,fun h => supply h (.inl req)⟩

def symbols (c : Scoped j src libraries (some exe)) := scope c.hosts c.objects

def after (c : Scoped j src libraries (some exe)) (calls : List Relr.Dynamic.Request) :=
  calls.foldl (fun st r => (Lazy.invoke policy c.symbols c.obj st r).2)
    (Lazy.start policy c.symbols c.obj)

private theorem present (c : Scoped j src libraries (some exe)) : c.hosts.isEmpty = false := by
  simpa using c.supplied.symm

/-- The executable's starts closure precedes the plugin's new files.
No unused snapshot can satisfy a host import. -/
theorem starts (c : Scoped j src libraries (some exe)) :
    ∃ o, Mixed.image (source exe) = .ok o ∧
      Discovery (node o) ((c.files.map image).map node) (c.hosts.map (·.dir.soname)) ∧
      c.symbols = (Runtime.entries c.hosts).map Runtime.Entry.sym ++
        scopeOf (localObjects c.hosts c.objects) := by
  obtain ⟨o,read,_,d,_⟩ := discovery c.loaded
  exact ⟨o,read,d,rfl⟩

theorem reachable (c : Scoped j src libraries (some exe)) {s : Relr.Dynamic.Symbol}
    (sup : Supplied j (k) i c.hosts c.objects s) :
    ∃ o x, Mixed.image (source exe) = .ok o ∧
      x ∈ Runtime.entries c.hosts ∧ Selected c.symbols s x.sym ∧
      Reach (node o) ((c.files.map image).map node) x.sym.owner := by
  obtain ⟨o,read,d,_⟩ := starts c
  obtain ⟨x,hx,_,_,_,chosen,_,_,h,mem,owner,_⟩ := sup
  exact ⟨o,x,read,hx,(selected_iff ..).mp chosen,(d.exact _).mp
    (List.mem_map.mpr ⟨h,mem,owner.symm⟩)⟩

theorem settled (c : Scoped j src libraries (some exe)) (calls : List Relr.Dynamic.Request) :
    Lazy.Valid policy c.symbols c.obj (c.after calls) := by
  have mem : c.obj ∈ c.objects := by rw [c.ordered]; exact List.mem_cons_self
  have ok := List.all_eq_true.mp c.valid c.obj mem
  have live := (Bool.and_eq_true _ _ |>.mp ok).2
  rw [present,ite_eq_left c.newRoot] at live
  exact Lazy.history live calls

def value (c : Scoped j src libraries (some exe)) (r : Relr.Dynamic.Request) (calls : List Relr.Dynamic.Request) :=
  let st := c.after calls
  match r.expr with
  | .jump _ => (Lazy.invoke policy c.symbols c.obj st r).1
  | _ => some (peek 8 st.mem r.site)

def offset (r : Relr.Dynamic.Request) : Nat :=
  match r.expr with
  | .absolute _ a => a
  | _ => 0

theorem word (c : Scoped j src libraries (some exe)) {s : Relr.Dynamic.Symbol} {v : Nat}
    (win : resolve c.symbols s = some v) {r : Relr.Dynamic.Request}
    (site : r ∈ c.obj.rs) (ref : r.expr.ref = some s) (calls : List Relr.Dynamic.Request) :
    value c r calls = some ((v+offset r)%2^64) := by
  have live := settled c calls
  have holds := live.rows _ site
  obtain ⟨p,e⟩ := r
  cases e with
  | relr | relative => contradiction
  | jump t =>
    cases ref
    have call := Lazy.target live site
    have w : resolveWith policy.dynamicWeak c.symbols s = some v := win
    rw [w] at call
    exact call
  | glob t | absolute t =>
    cases ref
    obtain ⟨u,hu,eq⟩ := holds
    have h := (resolve_iff ..).mpr hu
    rw [win] at h
    cases h
    exact congrArg some eq

theorem selectedBinding (c : Scoped j src libraries (some exe)) (row : (k,i) ∈ j.rows)
    {s : Relr.Dynamic.Symbol} (sym : c.obj.symbols[k]? = some s)
    (use : required j i ∨ selectedHost c.hosts c.objects s) :
    ∃ x ∈ Runtime.entries c.hosts, publicRow x.sym ∧ Kind j (k) i x.raw ∧
      Selected c.symbols s x.sym ∧
      ∀ r ∈ c.obj.rs, r.expr.ref = some s → ∀ calls,
        value c r calls = some ((x.sym.addr+offset r)%2^64) := by
  obtain ⟨t,ht,_,_,host⟩ := c.requiredRows _ row
  have eq : c.obj.symbols[k]? = some t := by simpa using ht
  cases Option.some.inj (eq.symm.trans sym)
  have ne : c.hosts ≠ [] := by intro h; have := present c; simp [h] at this
  obtain ⟨x,hx,pub,ty,_,chosen,win,_⟩ := host ne use
  exact ⟨x,hx,pub,ty,(selected_iff ..).mp chosen,
    fun _ entry ref => word c win entry ref⟩

theorem binding (c : Scoped j src libraries (some exe)) (row : (k,i) ∈ j.rows)
    (req : required j i) :
    ∃ s, c.obj.symbols[k]? = some s ∧ s.name = i.name ∧
      (∃ r ∈ c.obj.rs, r.expr.ref = some s) ∧
      ∃ x ∈ Runtime.entries c.hosts, publicRow x.sym ∧ Kind j (k) i x.raw ∧
        Selected c.symbols s x.sym ∧
        ∀ r ∈ c.obj.rs, r.expr.ref = some s → ∀ calls,
          value c r calls = some ((x.sym.addr+offset r)%2^64) := by
  obtain ⟨_,s,hs,name,_,_,_,_,_,site,_⟩ := obligation c row req
  exact ⟨s,hs,name,site,selectedBinding c row hs (.inl req)⟩

end Scoped

variable {j : Job} {b exe : ByteArray} {i : Import} {k : Nat}

theorem linked {host : Option ByteArray} (ok : link j host = .ok b) :
    (plan j).Present b ∧ ∃ c, audit j b host = .ok c := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨built made,c,read⟩
  · contradiction

private theorem row_mem (row : j.imports[k]? = some i) : (k+1,i) ∈ j.asked.rows :=
  List.mem_map.mpr ⟨(k,i),List.mk_mem_indexed_iff_getElem?.mpr row,rfl⟩

theorem obligation {h : Option ByteArray} (c : Certificate j b h)
    (row : j.imports[k]? = some i) (req : required j i) :
    i.version = none ∧ ∃ s, c.obj.symbols[k+1]? = some s ∧ s.name = i.name ∧
      s.versionName = none ∧ s.defined = false ∧ s.weak = false ∧ s.visibility = 0 ∧
      s.bindLocal = false ∧ (∃ r ∈ c.obj.rs, r.expr.ref = some s) ∧
      (c.hosts ≠ [] → Supplied j (k+1) i c.hosts c.objects s) :=
  c.toScoped.obligation (row_mem row) req

abbrev Certificate.symbols (c : Certificate j b (some exe)) := c.toScoped.symbols

abbrev Certificate.after (c : Certificate j b (some exe)) (calls : List Relr.Dynamic.Request) :=
  c.toScoped.after calls

/-- The executable's startup closure precedes the plugin's new files.
No unused snapshot can satisfy a host import. -/
theorem startup (c : Certificate j b (some exe)) :
    ∃ o, Mixed.image (source exe) = .ok o ∧
      Discovery (node o) ((c.files.map image).map node) (c.hosts.map (·.dir.soname)) ∧
      c.symbols = (Runtime.entries c.hosts).map Runtime.Entry.sym ++
        scopeOf (localObjects c.hosts c.objects) :=
  c.toScoped.starts

theorem reachable (c : Certificate j b (some exe)) {s : Relr.Dynamic.Symbol}
    (sup : Supplied j (k+1) i c.hosts c.objects s) :
    ∃ o x, Mixed.image (source exe) = .ok o ∧
      x ∈ Runtime.entries c.hosts ∧ Selected c.symbols s x.sym ∧
      Reach (node o) ((c.files.map image).map node) x.sym.owner :=
  c.toScoped.reachable sup

theorem valid (c : Certificate j b (some exe)) (calls : List Relr.Dynamic.Request) :
    Lazy.Valid policy c.symbols c.obj (c.after calls) :=
  c.toScoped.settled calls

abbrev read (c : Certificate j b (some exe)) (r : Relr.Dynamic.Request) (calls : List Relr.Dynamic.Request) :=
  c.toScoped.value r calls

theorem word (c : Certificate j b (some exe)) {s : Relr.Dynamic.Symbol} {v : Nat}
    (win : resolve c.symbols s = some v) {r : Relr.Dynamic.Request}
    (site : r ∈ c.obj.rs) (ref : r.expr.ref = some s) (calls : List Relr.Dynamic.Request) :
    read c r calls = some ((v+Scoped.offset r)%2^64) :=
  c.toScoped.word win site ref calls

theorem selectedBinding (c : Certificate j b (some exe)) (row : j.imports[k]? = some i)
    {s : Relr.Dynamic.Symbol} (sym : c.obj.symbols[k+1]? = some s)
    (use : required j i ∨ selectedHost c.hosts c.objects s) :
    ∃ x ∈ Runtime.entries c.hosts, publicRow x.sym ∧ Kind j (k+1) i x.raw ∧
      Selected c.symbols s x.sym ∧
      ∀ r ∈ c.obj.rs, r.expr.ref = some s → ∀ calls,
        read c r calls = some ((x.sym.addr+Scoped.offset r)%2^64) :=
  c.toScoped.selectedBinding (row_mem row) sym use

theorem binding (c : Certificate j b (some exe)) (row : j.imports[k]? = some i)
    (req : required j i) :
    ∃ s, c.obj.symbols[k+1]? = some s ∧ s.name = i.name ∧
      (∃ r ∈ c.obj.rs, r.expr.ref = some s) ∧
      ∃ x ∈ Runtime.entries c.hosts, publicRow x.sym ∧ Kind j (k+1) i x.raw ∧
        Selected c.symbols s x.sym ∧
        ∀ r ∈ c.obj.rs, r.expr.ref = some s → ∀ calls,
          read c r calls = some ((x.sym.addr+Scoped.offset r)%2^64) :=
  c.toScoped.binding (row_mem row) req

end LinkReference.Dynamic.Host
