import LinkDefiningSymbol

/-! Transfer the fields of the binding translation into the SIZE
reader translation. A linker assignment needs no file access.
The static input profile excludes dynamic and discarded definitions. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
open Relr.Extracted.Reader LinkReference.Extracted LinkReference.Batch
open Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

abbrev Native := bald_resolve_binding.bald_resolve_types.Global
abbrev NativeDef := bald_resolve_binding.bald_resolve_types.Definition
abbrev SymbolId := bald_resolve_binding.bald_input_types.InputSymbolId

def definition (id : SymbolId) : Definition :=
  if id.sym = 0#u32 then .LinkerDefined else .Section ⟨id.file,id.sym⟩

def convert : NativeDef → Result Definition
  | .WeakUndef => ok .WeakUndef
  | .Section id => ok (definition id)
  | .Common sz align => ok (.Common sz align)
  | _ => fail .panic

def convertLost : bald_resolve_binding.bald_resolve_types.LostCopy → LostCopy
  | .None => .None
  | .Weak => .Weak
  | .Strong => .Strong
  | .Unique => .Unique

def project (g : Native) (v : Definition) : Global :=
  { name_start := ⟨g.name_start.addr.val⟩
    name_len := g.name_len
    strong := g.strong
    «def» := v
    rank := g.rank
    undef_type := g.undef_type
    visibility := g.visibility
    tls := g.tls
    lost_copy := convertLost g.lost_copy
    version_alias := g.version_alias
    variant_cc := g.variant_cc
    unique := ⟨g.unique.val⟩ }

def useSymbols (r : Request) (j : Job) (g : Native) : Inputs := ⟨symbol r j,fun _ => false,g⟩

def bySpelling (lld : Bool) (r : Request) (j : Job) (addr : NameAddress)
    (word : Binding.Bytes) : Result Global := do
  let init ← Globals.bald_resolve_types.Global.impl.undefined word
  let borrowed ← Globals.bald_resolve_types.Global.impl.name init
  let g ← selectorInput addr init
  let cur ← resolve lld r j (useSymbols r j g) (key (spellingOf borrowed))
  if cur.2.1 then fail .panic
  else
    let v ← convert cur.2.2.def
    ok (project cur.2.2 v)

inductive View (r : Request) (j : Job) (k : Nat) : Option Defn → Definition → Std.U8 → Prop
  | missing : View r j k none .WeakUndef 0#u8
  | regular (d : Defn) (origin : Ordinary d) :
      View r j k (some d) (definition (symbol r j d)) (if d.weak then 1#u8 else 3#u8)
  | common (size align : Nat) : View r j k (some (Common.defn ⟨k,[],size,align,false⟩))
      (.Common (scalar size) (scalar align)) 2#u8

variable {r : Request} {j : Job} {k : Nat} {word : Binding.Bytes} {addr : NameAddress}
    {o : Option Defn} {v : NativeDef} {rank : Std.U8} {lld : Bool}

theorem Selected.view {g : Native} (h : Selected (useSymbols r j g) k o v rank)
    (init : g.def = .WeakUndef) :
    ∃ t, convert v = ok t ∧ View r j k o t rank := by
  cases h with
  | missing =>
    change ∃ t, convert g.def = ok t ∧ _
    rw [init]
    exact ⟨_,rfl,.missing⟩
  | regular d origin => exact ⟨_,rfl,.regular d origin⟩
  | common => exact ⟨_,rfl,.common _ _⟩

structure Chosen (r : Request) (j : Job) (addr : NameAddress) (word : Binding.Bytes) (g : Global) : Prop where
  pointer : g.name_start.token = (addr word).val
  length : g.name_len.val = word.val.length
  winner : View r j (key (spellingOf word)) (lookup j.source.input (key (spellingOf word))) g.def g.rank

theorem chosen (ready : prepare r = .ok j) (sound : Sound j.source.input)
    (host : Binding.InMemory r) (addr : NameAddress) (small : word.val.length < 2^32)
    (plain : lld → OrdinaryName j (key (spellingOf word))) :
    ∃ g, bySpelling lld r j addr word = ok g ∧ Chosen r j addr word g := by
  obtain ⟨cur,call,no,fields⟩ :=
    replayed ready sound host (useSymbols r j (initialInput addr word)) _ plain
  obtain ⟨v,cast,view⟩ := fields.selected.view rfl
  refine ⟨project cur.2.2 v,?_,?_,?_,?_⟩
  · rw [bySpelling,GlobalValue.undefined_global small,bind_ok,(GlobalValue.initialized_name small).2.1,
      bind_ok,initial_fields,bind_ok,call,bind_ok,no,ite_eq_right (by decide),cast,bind_ok]
  · simp only [project,fields.pointer]; rfl
  · simp only [project,fields.length]
    exact Keys.narrow_val small
  · rw [lookup_oracle]
    exact view

end LinkReference.Defining
