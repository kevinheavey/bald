/-! The successful Rust `finish` constructor, projected to the observations
of DriverPcRetentionLayout. DriverHeaderJoinMir checks the program below
against fresh rustc MIR. Places start with a MIR local followed by Rust
field indices. Named aggregates retain just the requested fields, in
the order in `fields`. The last three roots are call results, not copies.

This slice assumes the normal path, with no memtag update or script
header iteration and no intervening writes to the observed places.
The segment vector is read after the mutable borrow by stated. -/
namespace DriverHeaderJoin

abbrev Place := List Nat
abbrev Moves := List (Nat × Place)
abbrev Records := List (Nat × List (String × Place))

def fields : List (String × List String) :=
  [("target", ["lld", "arch", "output_machine"]), ("script", ["script_phdrs"]),
   ("sections", ["outsecs", "order"]), ("synthetic", ["eh_hdr_sec", "interp_phdr", "tls", "tp_addr"]),
   ("dynamic", ["info", "relro_addr", "relro_offset", "relro_size"]),
   ("image", ["segments", "phnum", "spare_program_headers", "stack_exec", "gnu_stack",
     "s390_pgste", "openbsd_nobtcfi", "openbsd_wxneeded", "phdr", "load_align", "note_segs"])]

def moves : Moves :=
  [(0,[224]), (7,[2,3]), (10,[2,6]), (21,[10,0]), (22,[10,1]), (23,[10,2]), (27,[10,6]),
   (29,[10,7,1]), (30,[10,7,2]), (31,[10,7,3]), (32,[10,7,4]), (33,[10,7,5]),
   (34,[10,7,6]), (35,[10,7,7]), (37,[10,7,9]), (38,[10,7,10]), (39,[10,7,11]),
   (40,[10,7,12]), (45,[10,8,3]), (314,[7,1]), (49,[314,1]), (327,[7,1]), (226,[327,2]),
   (254,[7,2]), (266,[45]), (277,[27]), (296,[35]), (299,[133]), (341,[7,0]), (302,[341,22]),
   (342,[7,0]), (303,[342,23]), (343,[7,0]), (304,[343,24]), (344,[7,0]), (305,[344,21]),
   (312,[22])]

def records : Records :=
  [(224,[("target",[225]), ("script",[262]), ("sections",[269]), ("synthetic",[271]),
         ("dynamic",[275]), ("image",[294]), ("metadata",[312])]),
   (225,[("lld",[254]), ("arch",[49]), ("output_machine",[226])]),
   (262,[("script_phdrs",[266])]),
   (269,[("outsecs",[21,1]), ("order",[21,2])]),
   (271,[("eh_hdr_sec",[23,10]), ("interp_phdr",[23,11]), ("tls",[23,17]), ("tp_addr",[23,18])]),
   (275,[("info",[276]), ("relro_addr",[37]), ("relro_offset",[38]), ("relro_size",[39])]),
   (294,[("segments",[296]), ("phnum",[33]), ("spare_program_headers",[34]),
         ("stack_exec",[40]), ("gnu_stack",[305]), ("s390_pgste",[302]),
         ("openbsd_nobtcfi",[303]), ("openbsd_wxneeded",[304]), ("phdr",[32]),
         ("load_align",[144]), ("note_segs",[299])])]

/-- Follow copies back through projected places. An unknown destination
cannot be used as a leaf except at an explicitly allowed boundary. -/
def chase (ms : Moves) (roots : List Nat) : Nat → Place → Option Place
  | 0, _ | _, [] => none
  | fuel+1, x::xs => do
    if x ∈ roots then return x::xs
    let p ← ms.lookup x
    chase ms roots fuel (p ++ xs)

def readField (rs : Records) (p : Place) (name : String) : Option Place := do
  let [x] := p | none
  (← rs.lookup x).lookup name

def project (ms : Moves) (rs : Records) : Option (List Place) := do
  let root ← chase ms (rs.map Prod.fst) 6 [0]
  let source := chase ms [2,276,144,133] 6
  let groups ← fields.mapM fun (name,keys) => do
    let row ← readField rs root name
    keys.mapM fun k => do source (← readField rs row k)
  let metadata ← source (← readField rs root "metadata")
  -- Inputs to Box::new under Option::map, note collection and stated.
  let args ← [[277],[30],[35],[29],[31],[49]].mapM source
  return groups.flatten ++ [metadata] ++ args

def image (i : Nat) : Place := [2,6,7,i]
def synthetic (i : Nat) : Place := [2,6,2,i]
def option (i : Nat) : Place := [2,3,0,i]

/-- In field order above, then the whole metadata (including gnu_property
and sframe), then the call operands. 2.6 is FinishInputs.prepared,
2.3 is FinishInputs.options. No header separation decision occurs here. -/
def origins : List Place :=
  [[2,3,2], [2,3,1,1], [2,3,1,2], [2,6,8,3],
   [2,6,0,1], [2,6,0,2], synthetic 10, synthetic 11, synthetic 17, synthetic 18,
   [276], image 9, image 10, image 11,
   image 7, image 5, image 6, image 12, option 21, option 22, option 23, option 24,
   image 4, [144], [133], [2,6,1],
   [2,6,6], image 2, image 7, image 1, image 3, [2,3,1,1]]

set_option maxHeartbeats 4000000 in
theorem constructor : project moves records = some origins := by decide +kernel

#print axioms constructor
end DriverHeaderJoin
