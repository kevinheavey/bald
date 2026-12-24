# Bald's Rayon-core patch

This directory vendors `rayon-core` 1.13.0 under its upstream MIT/Apache-2.0
licenses. The default worker wait policy retains the upstream 32-round idle
search through 32 workers. Wider pools use a separate 256-round search loop
before entering the same condition-variable sleep protocol.

The package and `links` identities are `bald-rayon-core`; the library name
remains `rayon_core`. The sibling `bald-rayon` package depends on this directory
directly. This avoids requiring consumer Cargo patches and permits a host's
upstream Rayon to retain its own registry and global pool.
The package description marks this private fork as unsupported for external use.

Bald runs many short dependent parallel phases. On a 96-thread pool the
upstream window repeatedly parked workers just before the next phase published
work. The longer wide-only window reduced fixed-96 cold links by roughly 17%
on W8, 21% on W10, and 27% on the dense-archive workload, while the preserved
narrow path was neutral in a 200-pair 24-thread gate.

`ThreadPoolBuilder::short_idle_search(true)` opts pools into a separate
two-round search loop. Wasm archive pools select it through 32 workers.
RISC-V selects it for two small direct inputs. Eager Wasm input parsing reuses
the same small-link policy when all inputs are direct and there is at most one
input per four workers. These serial intervals leave most workers idle. Other
wide pools keep the 256-round window.
The builder default preserves the existing policy. All three paths use the same latch, sleep-announcement and wakeup protocol.

Keep separately dispatched loops when updating Rayon: a pool-width branch
inside `Sleep::no_work_found` measured about 1% slower at normal widths even
after retraining PGO. The new policy also chooses its loop outside that path.

Partial wakeups after a jobs-counter change must return to the selected policy's
sleep-announcement threshold (2, 32 or 256), not always the upstream threshold.
Otherwise the short path skips renewal of its dummy jobs counter and can keep
searching until another job or latch completion, while the wide path repeats
224 unnecessary ready rounds. The sleep helper carries the caller's threshold;
deterministic tests cover publication between the sleepy announcement and sleep
registration for each policy, alongside the threaded wakeup tests.

A sleeping worker is notified after its lock is released, not before as
upstream does: on macOS it otherwise woke only to block on that lock. The
sleeping count drops before the lock is released, so it never exceeds the
inactive count when the worker wakes early. Cold Mach-O links on an Apple M4
took 0.973 of the time on ruff debug (95% interval 0.965-0.980), and no
measurable change on ripgrep and a release rust-analyzer.

`get_num_threads()` exposes the builder's resolved worker budget. Arena sizing
uses the pool's selected width, including automatic workload routing, rather
than the host's available CPU count.

All search windows can combine with `skip_empty_stealers`. Separately
dispatched loops reuse the existing empty-queue check without a policy branch
inside the hot loop; the original narrow helper retains its compiled identity. Wasm selects the check at all widths, including its short direct-input
search; other wide Wasm pools retain the 256-round response window. Pools without the opt-in retain their existing steals and
sleep window.

RISC-V pools select empty-queue checks at all widths. Initial, deferred and
refined pool construction share that policy. Requested worker counts and
search-round thresholds are unchanged. Native ELF retains ordinary epoch-pinned
steal attempts at every width: shortening its cheap idle searches regressed
some many-core wall times despite reducing total instructions.

Normal and wide empty-queue searches use Crossbeam's bounded CPU spin backoff
and yield once every four ready rounds. Yielding after every cheap empty scan shifted
work into the kernel scheduler, as inclusive instruction and cycle profiles
showed. Sleep announcement still yields, and the 32/256-round thresholds and
wakeup protocol are unchanged. The backoff resets after executing a job.
Ordinary searches and short searches retain their
existing waits. The sleep rearming test covers both wide specializations.

The shared Bald pool constructor releases startup workers through one
`OnceLock` guarded by RAII, including construction failure and unwind. RISC-V
workers poll it with the existing bounded backoff; Wasm workers park on it.
Native ELF pool construction is unchanged. This retains responsive RISC-V
archive startup without duplicating construction,
arena seeding, or publication logic.

Both stealing policies share one const-generic traversal over rotated slices
of worker references, avoiding repeated indexed address arithmetic and bounds
checks. Only the empty-queue policy performs the synchronized empty snapshot.
Random victim order, self-exclusion, retry handling and queue synchronization
stay unchanged; ordinary steals still attempt every victim as before.

Within an empty-queue search, the outer loop has already drained local jobs.
The search checks the separate broadcast queue before reusing the existing
local/broadcast pop helper, avoiding repeated empty local pops and broadcast
steals. Only the owner can push local jobs, and every executed job returns to
the outer loop. Broadcast priority, retry handling and wakeups are preserved.

The same opt-in search uses the injector's existing synchronized emptiness
query before attempting its steal loop. A concurrent push still announces
work through the unchanged jobs counter and sleep protocol.

The rotated victim traversal splits out the caller's queue before walking
contiguous slices. Each other worker is visited once in the original cyclic
order, without repeating the owner comparison for every victim. Exhaustive
owner/start tests cover narrow and wide pool sizes.

The manifest excludes `Cargo.toml.orig` from the published package, since
Cargo reserves that name for the manifest it writes.

`set_default_num_threads` sets the width of pools built without
`num_threads`, ahead of `RAYON_NUM_THREADS` and the CPU count. Bald sets it to
each pool it builds, so a parallel call from a thread outside them (a stage
thread writing the output) starts a global pool no wider than the link's
instead of one thread per CPU: a 1 MB Mach-O link on a 96-CPU host ran 148
threads and 0.5 s of CPU for 15 ms of wall time.

Idle searches time their yields. A yield that takes more than 100 µs was
descheduled: another program had the CPU, which then went to it for a whole
time slice while the link's next phase published work nobody was there to
take. For the next 50 ms idle workers wait with a short CPU spin (64 pause
hints) instead of yielding, then return to yielding. Beside one busy loop per
CPU on a 32-CPU i9, Firefox release took 1.18 s and links in 0.47 s this way
(Godot debug 1.79 -> 1.21 s, Clang debug 3.90 -> 3.59 s); always spinning
instead cost idle links 1-3% (w8 +2.8%), and this policy is neutral there
(w6/w8/w10 paired ratios 1.008, 1.001, 1.004). The sleep thresholds, the
announcement protocol and the wakeups are unchanged.

On Windows a descheduled yield alone does not show that another program is
busy: a pool as wide as the machine, beside the link's helpers and main
thread, deschedules its own idle workers. Read that way, a 48-CPU EPYC
(24 cores) spun its idle workers through most of every link, taking the
cores' second hardware threads from the work: Clang release linked in
0.71 s against 0.58 s, LLD in 0.52 s against 0.37 s, and the link used
twice the CPU. There a descheduled yield starts the spin only if, over the
last window of at least 50 ms, the machine's busy time less the process's
own (`GetSystemTimes`, `GetProcessTimes`; both advance only at the clock
tick) came to a quarter of its CPUs (`src/sleep/load.rs`). Idle links then
time as with no spinning at all; elsewhere the policy is unchanged.
The same reading is public as `rayon_core::others_busy` (re-exported by
`rayon`): Bald keeps helper threads at normal priority while it is true.

Where the system refuses a thread, the implicit global pool is built again
with one worker, for up to 100 ms: the workers that did start count toward the
limit until they have exited. If that is refused too, one `error[environment]`
line says so and the caller unwinds without a panic message, as does any later caller:
upstream panics that the pool "has not been initialized", which reads as a
bug in the linker.
The error of a refused thread names what failed; the system's message is its
source, where upstream repeats that message as both.
