# Many-core weak-case optimization trials

Baseline: 664deee0308e532e47a78265b161e2918a91e4d5, with qualified ffce804f linker binaries from /tmp/bald-reuse-three/compact-pgo/use/release. Published baseline: scripts/results/many-core-2026-09-16/summary.md. Comparator binaries and workload inputs are unchanged.

Every screen is diagnostic: 12 interleaved samples, before/candidate/relevant baseline rivals, runtime preflight and byte-identical Bald output. No diagnostic is claimed as qualification. Raw rows and logs are retained. Source snapshots are saved for candidate PGO builds and screen14; not every transient diagnostic source tree was archived.

Rejected: broad wide-pool short-search/empty-stealer policy changes (dense-archive regression), condition-variable construction gate (startup overhead), two-stage few-input archive bootstrap (extra pool overhead). Original Rayon idle defaults remain; only the existing short-search opt-in is widened for small two-direct-input RISC-V links. Wasm retains its earlier <=32 short-search selection.

Retained: defer tiny Wasm thin-archive executor creation until actual member bytes justify it; size compact RISC-V arena seeds by actual pool width; parallel independent relaxation files; cache immutable pair indexes across layout retries; direct bounded scans for tiny pair tables; reuse fast global records with RISC-V offset remapping; use existing SectionRemapper for large local tables; inline single-high relocation index, one reserved spill for larger tables.

screen12: cached local-name count reduces several instruction regressions, but GC cases remain above guard. screen13: experimental Rayon construction gate with yield_now improves wide timings but adds scheduler work. screen14: spin_loop construction guard improves further. screen15: move guard into shared Bald build_seeded using existing start handler and RAII cleanup; select existing short idle search for wide small two-direct-input RISC-V links. Every original weak cell has a lower candidate median than relevant rivals, but largest GP lead remains small.

pgo: first private source-matched candidate, correctness passes, diagnostic instruction regressions remain. pgo2: local-name count combined with input validation and combined absolute-GP/TLS planning scan; all correctness checks pass, diagnostics retain 4%/6% GC instruction regressions. This candidate is not qualified.

pgo3: eliminate local-name pre-count and added input metadata entirely. Start RISC-V local-record capacity at eight; on first overflow count remaining eligible names and use existing arena slices to grow once. Preserve prefix records and origin indices. Large-local alias integration test exercises overflow and relaxed offsets. No acceptance workload is added to PGO training.

Full qualification remains pending. Predeclared full-grid protocol: 24 primary / 48 confirmation samples, 3 RSS samples, 4000 bootstrap resamples, 1/4/8/16/32/48/96/auto, 53 Wasm and 19 RISC-V workloads, before-arm 3% instruction and output-size guards. Failed/inconclusive observations must remain visible. Fresh source-matched profiles and binary hashes are required before qualification.

pgo3 blocker screen: c-64-gc instruction ratio 1.013; auto c-256-gc 1.0305, narrowly outside the unchanged guard. GP16384/96 median 12.726 ms versus Mold 13.834 ms. screen17 tried density-based planning batches: automatic GC guard cleared, but c-256-release/32 rose to 1.040. Replace that broad batching rule with a single-task plan only when total surviving executable code is at most one page; retain original four-file splitting for substantial code. screen18 also permits the already-existing empty-stealer check for explicitly short-search wide pools (small two-input RISC-V), preserving the default wide dense-archive policy.

pgo4: all 21 original weak cells clear the 3% instruction screen. GP16384/96 still trades places with Mold (13.005 vs 12.621 ms in this screen). screen20 tested four-batch parallel OS thread creation via Rayon's spawn handler, preserving 96 workers and handling partial creation failure; it regressed badly (GP96 24.305 ms) and was fully reverted to source-matched pgo4. No parallel-spawn production code or tests remain.

A main-thread-only profile with BALD_CACHE=0 attributes 53% of sampled user cycles to relaxation planning. The first exploratory cache-enabled profile/stats are explicitly not full-link measurements; corrected artifacts use gp4-full-* names. screen21 hoists section-cache lookup out of the pair loop, prunes immutable high collisions once, and compacts low-alias links: GP96 12.401 vs Mold13.463 ms. pgo5 additionally stores the common single low directly in the existing offset map, allocating secondary vectors only for multiple-low aliases. Unit coverage compares direct/indexed rules across PCREL, GOT, TLS GOT and TLS GD high collisions and rotated relocation order.

pgo5: all original21 weak cells have better diagnostic medians and satisfy instruction guards. GP16384/96 is12.446ms vsMold13.905ms. Correctness:22RISC integration,8cross-ELF,186Wasm (9skips),46GC32+46GC64,2694malformed,publication checks pass. Full152-cell before/candidate RISC screen preserves output bytes everywhere; its only instruction flags are gp-pairs-no-relax-gp at1/4/8/16/auto (1.057/1.055/1.049/1.033/1.055). pgo6 adds an early disabled-GP guard before reachability caching and avoids unused pair-cache slots in that mode. No other algorithm or scheduling policy changed.

## Native pgo6 qualification
48 cells in each pass completed, identical outputs. Six 3% instruction guard failures retained in native/report.json; full comparator runs did not start. Specialize the shared local-symbol helper on compact allocation at compile time so native ELF emits no RISC-V growth branch. Train fresh pgo7; retain all pgo6 results.

## Native pgo7 investigation
Const COMPACT isolates local-record growth from native loops. Six-cell/24-sample screen still has four instruction flags; every elapsed CI spans1. Instruction profiles of24W1/32 links show before39.30% vs candidate36.95% samples in Rayon wait_until_cold; no new compute hotspot. Identical-binary A/A control uses the exact before binary in both arms, same six cells and24samples: W1/32 guard fails at1.0799 despite identical code. Retain all native flags and A/A evidence; these guards have measurable scheduling noise and are not passed. Full comparative RISC/Wasm qualification now proceeds independently with unchanged3%guards and fixed24/48samples, pgo7. No more speculative native code changes on noisy counters.

## pgo7 rejected; pgo6 restored
Full RISC-V t1 completed19cells in24primary/48confirmation samples. The COMPACT specialization introduced stable~3.2% instruction increases in four C release/GC cells in both passes. Rejected pgo7 entirely; R/riscv and pgo7 artifacts retained. compare7 wrapper paused while t1 finished, then stopped before Wasm; governor restoration verified. Source restored exactlyto pgo6/source-key. New fixed12-sample diagnosticcompact-rejection6 confirmsfourcells ratios1.0225/1.0228/1.0250/1.0259, all within unchanged3%guard. New fullcomparative campaigns use uniqueR/riscv6,R/wasm6 andinputs-pgo6, same24/48plan.

## Full pgo6 RISC-V qualification
All152cells/24primary+48confirmation complete, all3%instruction/outputguards and bytechecks passed. Wild/WildPGO/Reld144wins+8unavailable each;LLD152wins;Mold143wins+1inconclusive+8unavailable. OnlyGP16K/96 remains inconclusive (primary ratio0.979 CI[0.960,1.011],confirmation0.942 CI[0.923,0.971]). No confirmedbefore-arm losses. Allgovernorsrestored. Wasm campaignheld beforestarting.

## Additional Wasm boundary
The firstone-large-thinmemberfixturemadebyLLD-r had1.5MiBarchiveindex anddidnotexercise deferredpool; setupabortedbeforetiming. llvm-objcopy cannotlocalizeWasm symbols. Reusedexistinglarge-code-above C fixture asoneTU withstatic functions andstaticvolatiledata (preserveobservableexecution,preventconstantfolding); archiveindex260bytes/member5.5MiB. Fixed12samples at1/8/96, allruntime/bytechecks pass. Old/new6 medians30.687/30.979ms,27.530/32.875ms,32.430/34.286ms: genuine8-workerregression. Fixsingle substantial pending membertoactivateexistingpool.

## pgo8
FreshGP6profileunderperformance governor: relaxationplanner44.22%maincycles,30.11%ofplanner samplesonlow-mapkeycompare. DenseRange extractedfromexistingWasmTableIndicesintoexistingbald-ragged-table crate, reusedbyWasmfunctiontablesandRISC-Vlow-pairindex. RISCslots normalizehalfwordoffsets, boundspanbyactualmembership, preservehashfallbackforodd/sparsekeys andexistingaliasextras/collisionpruning. Testscompareindexedlookupagainstunindexedrulesacrossrotation,aliases,collisions,odd/wide/end-of-u64labels. Sourcechanged; usefreshprivatepgo8, neveroldprofilesasqualified. No candidate8measurements yet.

pgo8 built with fresh/retained private profiles; source and binary identities verified. All correctness suites pass: 22 RISC integration, 8 differential, 186 Wasm (9 skips), 46 each GC32/64, 2694 malformed, publication checks. New shared dense and pair-boundary units pass. Fixed12 single-large-thin boundary screen: before/new medians30.914/30.740ms at1,28.963/29.508 at8,33.264/33.358 at96; 96 instruction ratio1.0369 fails guard. The old8-worker~19% regression is substantially recovered, but this screen is not fully passed. Original29 weak+disabledGP screen has instruction flags c-256-release/32 andc-256-gc/auto; all elapsed medians improve versus relevant rivals. GP16K/96 is12.269ms vsMold12.961ms. Full152-cell RISC regression screen ongoing; retain every flag. Predeclared24/48 full campaign wrapper compare8.sh prepares Wasm first, then RISC, unique roots; no test corpus used for profile training.

While Wasm8 qualification runs, read-only disassembly explains GP8's small gain: labels are2,12,22,... (10-byte pairs with compressedadd). Normalizingby2 requires~5slots/low, exceedingpgo8's4slot budget; it still useshashing. pgo8doesnotactivate theintendeddensepathforthisworkload. Do notclaimGP improvementfromdense8. compare8wrapper(1377666)SIGSTOPped topreventRISC8start;Wasmchild(1377704)continuesfull53x8gridunchanged. AfterWasmfinish/audit/governorrestore, stopwrapperwithoutstartingRISC8, revise bounded densitybudgetgenerally(notGPpatternspecialcase), freshRISCbuild/profileandretainedtests. RebuildWasmunderfinalsourceandonlyreuseWasm8qualificationifbinaryidentityisexactlyunchanged;otherwisenewfullWasmqualificationrequired. Source/harnessremainfrozenwhileWasm8runs.

PGO9: wide Wasm queue checks preserve the normal wide wait window; 24 diagnostic cells pass instruction guards, single-large-thin boundary passes1/8/96. RISC152-cell regression has four wide instruction flags due shared builder opt-in change. GP9 cycles profile shows repeated aux prepass and high membership hashing. PGO10 restores RISC caller gating and reuses bounded LabelIndex for highs; caches immutable absolute/TLS presence. Initial10 build stopped before training to remove unrelated cargo-fmt-only changes; aborted source/log retained under pgo10-formatting-aborted. No acceptance timings used. Focused units passed.

PGO10 passes correctness and all24wideWasm plus3singlethin checks. Originalweak screen has2instructionflags; fullRISC152 has11 flags mostly32/auto C/archive. Widearchive/glibc9flags removed by restoredcallerpolicy. Fixed24C64release/32instructionprofile: before~291Mwait samples vs10~390Mincludingoutlinedfindwork; total930Mvs973M. Relocation compute decreased. PGO11 restores original non-generic small-pool wait helper verbatim; wide emptycheck has separate helper preserving256roundpolicy. No retry of unchangedbinary. All10failures retained.

PGO11 retains32/autoRISCinstructionflags despite restorednormalhelper identity. Wasm11wide screen aborted before any measurement: draft helper name replacement changed100pct to110pct; failedlog preserved, no results. Singlethin11 notrun. PGO12 reuses existing short-idle search forRISC pools<=32 (includingprimed routes), matchingexistingWasm smallpoolpolicy; widepolicy unchanged. New12script uses exact path replacements. Testfullgrids beforeaccepting because idle overhead reduction can tradeoffwake latency.

PGO12 rejected: shortidle<=32 clearsinstructionguards but slows denseC16/32 by14–37% vsbefore. RevertRISCpolicies to11. Instructionannotation10 shows~80%ofwaitsamplesinemptyvictimtraversal. PGO13 changesonlyskip-empty traversal to rotated slices of references, preservingrandomorder/selfexclusion/retry/fences; removes indexaddress arithmetic/repeatedboundschecks. No waitingwindowchanges.

FullRISC13 complete152cells24/48; Wild/WildPGO/Reld144wins8unavailable,LLD152wins,Mold143wins1inconclusive8unavailable. No confirmedbeforewalllosses. 22instructionflags retained16/32/96/auto. GP16K96 primary.95425CI[.90983,1.00966],confirmation.93968CI[.90683,.97043]. Therefore notclearwin; do notresample13. FullWasm13/native13 notstarted. GP13 profilelayout2.18ms/output1.12ms; plannerinitialauxscan andoutputhighhash measurable. PGO14 cheap first-pass any(auxiliarykind) before expensive aux scan; reuseDenseRange foroutputhighindex with actualmappedspan countedonlyoninline spill, sparse/odd fallback,lastwritewins. Focusedunits pass. Freshprivatebuild same recipe as13.

PGO14 fullcorrectness passes; GP96direct12sample12.197ms vs13=12.325/Mold13.135. All24wideWasm and3singlethin passguards; full152RISCscreen6instructionflags. Noformal14run (gaininsufficientheadroom). Profile14 layout2.080ms/write1.048ms. PGO15 movesauxfactintoexistingper-sectioncache; GP-onlysectionswithrepeatedtargetscanreuseexistingSectionDels iff freshlyrecomputedper-targetreachabilitybooleansallmatch. CALL/ALIGN/absolute/TLS sectionsexcluded; no address-dependent decisions cachedunchecked. Unitinvalidation/exclusiontests andnewend-to-end GP-reachabilitytransitiontest pass1/8threads,byteidentity,QEMU21. FirsttestfixturescustomGPassignmentfailedonold/newalike; finalfixtureusesbuiltin.sdataGPanchorand600shrinkingcalls makingfarrodatatargetreachable,nextlayoutmustreplan. NoGPtestfixtureaddedtoPGOtraining.

PGO15 correctness23RISC+allWasm passes; 152RISC diagnostic5instructionflags, all24wideWasm and3singlethin guards pass. GP96 blocker12.282vsMold12.824/14=12.235, no meaningful added headroom. Profile15 planner46.4M cycles (14=53.5M) but first-index construction dominates; dense hole retention and high membership storage are unnecessary. PGO16 removes colliding low labels directly by walking high relocations, preserving wrapping offset and alias semantics; no second high index or hole scan. SharedDenseRange replaces unusedretain withremove. Focused index tests include rotated aliases/odd/sparse/overflow offsets; first edit compile failed due leftover oldretain lines, corrected before build. No qualification15 repeated.

PGO16 build+23RISC/8cross/allWasm correctness passes; all24wideWasm/3singlethin guards pass. BlockerGP96 new12.049ms vs15=12.204/Mold13.698. Originalweak29 oneinstructionflagautoGC; fullRISC152eightinstructionflags retained. Formalfixed24/48 campaign started16: RISC152thenWasm424then native48(12/24). Rootfailedguardreports will remain failed while completecomparisons are audited. NootherCPUworkduringtiming.

FullRISC16 complete152cells24/48:144wins+8unavailable eachWild/WildPGO/Reld;152LLDwins;Mold143wins+1inconclusiveGP4096/96. GP16K96nowwin primary.93244CI[.91251,.98396],confirmation.95175CI[.93022,.97701];4K96primary.96148CI[.88894,1.00758],confirmation.91222CI[.88424,.96001].12instructionflags(32=8,auto=4);no beforetimelosses. Governorsrestored;wrapper2327818stoppedthen terminatedafterchildfinished, noWasm16/native16started. ProfileGP4K16 firstallkernelinherit distortedbyperf_event_alloc; CPUwideprofile avoidsper-taskinherit:77.62%allworkerCPUstartupspin, mainkernelmemory/schedulercontention prominent. Statsstartup4.499ms/layout.713/write.348. PGO17 testsLinux50us timedwaitatconstructiongate insteadbusyspin; std::thread::sleep reused, no newdependency orpoolwidth/workstealingpolicychange. OtherOS retains spin due timergranularity differences. No resampling16.

PGO17 rejected: noGPheadroom (4K96new9.490vs16=9.479;16K12.040vs12.004;5128.848vs8.681). Correctness/allwideWasm/singlethin guards passed; allRISC/weakobservations retained. Reverted50ussleep. SystemwideGP16kernelcallstacks reveal18.21%workerCPU native_queued_spin_lock_slowpath, predominantlydo_group_exit/do_exit/taskstats_exit/exit_notify/seccomp_filter_release. PGO18 retainsmaininitialexecutor untilallcompletion/report/cacheworkthen dropswideLinuxpools normally, usingRayonexistingterminate/wakepath; forknotification remainsbeforeteardown. ProcessLifetime adds explicitinto_inner toallowfinalownershiprelease; no newshutdownprotocol/threadcap. Deferredpools preservepriorpolicy. No formal17orWasm16/native16 were run.

PGO18 ordinarydrop didnothelp GP4K96(9.506vs16=9.491) and16K96slower(12.332vs11.994). Allcorrectness/diagnostics retained, noformal18. PGO19 reusesexistingRayonterminationreferences/latches plusdefaultspawnerJoinHandles (widepoolsretainhandlesratherthandetach). Newfinish_one_shot consumes/retainsregistry andterminates+joinsidleworkers in groupsof8, skipcallerownedlane, customspawners useexistingstoppedlatch. Ifunscopedjobsremain, preservenormalasynchronousterminationreferencebehavior. Maincallsafterallreports/cache/forknotification. Existing unsafe latch setter reused; no new raw-memory primitives orworker caps. Focusedcaller/noncaller1/48,liveunscopedwork,customspawner48 tests passed; fullvendoredRayon suite106unit+integrations+27docs passed(twoexistingignored). Rootcargo test-p rayoncannotrun devdeps nonworkspace, retainederror; ranvendormanifest instead. Fresh19PGO samecorpusrecipe.

PGO19 fullcorrectness/allwideWasm/singlethin diagnostics passed; GP4K96new9.404vs16=9.267. Criticalroutingcorrection: smallGP linksdeferinitialpool, so18/19main-initialpoolshutdown NEVERREACHED theGPexecutor; those diagnostics do not test shutdown benefit onGPcases. PGO20 addsinvocation-ownedOneShotPools inexistingbald-pool, carriedbyexistingLinkRuntime. Initial/deferred/refined/retainedfastcheck ELFpools registerwithsameowner; mainfinishesafterallreport/cache/forknotifywork. Narrow/nonLinux/error paths retainprocess-lifetime behavior. ExistingPEhelperremainsforindependentPEdriver. Nestedcaller+deferred33/34pooltest verifiesall66actualworkers exitonlyonowner.finish. UnusedELFdriverProcessLifetimedependencyremoved. Fresh20samePGOrecipe.

Candidate20 rejected: deferred GP pool grouped shutdown regresses GP4096/96 to10.992ms versus16 9.173ms. Weak29 completed; wrapper terminated before full regression. Candidate21 removes custom Rayon retirement and tests ordinary Drop using the shared invocation owner, including deferred pools. Previous18 did not reach deferred GP pool.

Candidate21 ordinary shutdown rejected after all correctness checks and fixed five-cell screen. GP4096/96:10.169ms vs16 9.301; GP16384:12.710vs12.023; GP512:9.537vs8.526. Restored candidate16 source for all ownership/retirement changes; neither custom joins nor ordinary Drop retained.

Candidate22: all21 shutdown changes reverted, source16 check passed before new edit. Current32 instruction profile: idle search332M/954M total vsbefore285M/921M; symbol work172Mvs254M. Adaptive relaxation batches reuse symbol-assignment policy min(files/workers,4), preserving serial tiny-output planning. Fixed4 could expose only16 tasks for64files on32–96workers.

Candidate22 full correctness and24wideWasm/3singlethin guards pass;152RISCdiagnostic retains6instructionflags(32three/auto3). GPwallnear16; adaptivebatching retained forworkercoverage. Candidate23 reuses existing take_local_job only when broadcast queue nonempty inside idle searches, whose outer loop already drained localdeque. No job executes without returningouter; broadcastempty check usesexistingCrossbeam protocol. Added broadcast+nestedwork test4/48widthnormal/short.

Candidate23: fullcorrectness,24wideWasm/3thin guards pass.152RISCdiagnostic onlyc64release32instructionflag1.036; othersincludingauto pass. GP4K96 9.359msvs16 9.407/Mold10.413,16K12.265vs16 12.093/Mold13.183.24extends idleempty check toexistingregistry.has_injected_job beforepop; synchronizedCrossbeamInjector::is_empty reused unchanged. Added externallyinjectedspawncoverage tobroadcasttest. No formal23.

Disk housekeeping: removed only rebuildablepgo16–22/training outputs after completed builds/profiles. Retained recipes,rawprofiles,mergedprofiles,sourcepatches,binaryidentities,andalltimedbinaries. No timing ran during cleanup.

Candidate24: fullcorrectness/24wideWasm/3thin guards pass.152RISCdiagnostic onlyc64release32flag1.046. Profile24 user instructionsreducedidlework; CPUwidekernelstacks showdominantsched_yield cost (update_curr/pick_next_task_fair). Initialprofileparserfailed oncallchains; rawbotharms preserved, parse-c64-system24.py uses--hide-call-graph toparseexistingdata; norecordrerun.25narrowoptin32-roundloopusesexistingCrossbeamBackoff.snooze inpresleep rounds, delegatesexistingno_work_foundforannouncement/rearming. Default/wide/short unchanged. Newdeterministicbackoffrearm test andexistingbroadcast/injectiontests exerciseit.

Candidate25 rejected: full152RISCdiagnostic increases flags (c64release32=1.0918; several16/32/96flags). Wrapperstopped then terminatedafterRISCchildcompleted/governorsrestored; no25wideWasm/thin/formal. Restored24sourceexactly; noBackoff change retained.

Candidate26 restores24exactsource(hashpassed), then splitsowner outofrotatedvictimsonce, walks3contiguoussliceswithoutper-victimfilter. Originalcyclicrandomorder/retry/Crossbeamemptycheck unchanged. Exhaustiveallowner/startorder testwidth1/2/3/4/16/32/48/96 plusfullRayon.

Candidate26 fullcorrectness andall152RISC/24wideWasm/3thin diagnosticguards pass. c64release32 instructionsratio.8671, wall7.861vsbefore7.721ms (noformalclaim). Retain3-slicerotation. Full26qualificationpredeclared:Wasm424cells24/48thenRISC152cells24/48then48nativecells12/24; allRSS3/bootstrap4000; preserveallguardfailurescontinuegrids. Source/binariesverifiedandfrozen.

Candidate26 full qualification complete:41/42originalweak wins; remaining
Wasmdebug96/LLD,CPP-PIE8&32/Reld,GP16384-96/Mold. Wasm16instructionflags,
RISC0,native9wideinstructionflags. Native no confirmed wall losses.
Audits transitions26/native-audit26 retain every result. All governors restored.
CPU-wide profiles after failed/throttled/phase-aliased diagnostics identify
validator hashing (Wasm), DSO confirmation work (CPP), planner setup (GP),
and idle search (native). See profile26-system*/profile26-remaining* records.
Candidate27 tests existing parser backend, Bloom reuse, combined planner scan,
serialtinyinputsets, wide ELF queuechecks, configured-budgetcompactactivation,
and spin-only startup backoff. Unit27 passed, privatePGO27built; validation
and fixed diagnostics nowrunning. No formal27 results yet.

## Candidate 27 native qualification and scheduler diagnostics

All six fixed backend diagnostic groups passed instruction/output guards.
Native primary48/confirmation48 complete: three instruction flags, all in
confirmation at32threads (musl,w5,w1). Both passes show wall losses forw1
at48threads (~4.3%/~3.5%) and96threads (~15.7%/~13.7%). Candidate27 was not
advanced to full Wasm/RISC qualification. All observations retained.

CPU-wide cycles profiles showw1-96 empty-search CPU cost falling, but scheduler
and wakeup cost increasing. Fixed idle-probe28 compares unchanged27 controls
with wide Backoff::spin and then all-native emptychecks. Wide backoff recovers
w1 but slowsWasmdebug96 andlarge-code96; broad version is not accepted.
All-native emptychecks eliminate32-thread instruction flags in this diagnostic.
Next diagnostic narrows wide spin to workers that executed work. Probe binaries
use27profile only for exploratory isolation; not source-qualified PGO candidates.

The active-worker-only backoff did not improve Wasm and was rejected. Replacing
yields with spin also failed: nativew1-96 andmusl96 instruction counts rose
~34%/~36%, and timings regressed. Both variants and all fixed observations are
retained underidle-probe28{,-active,-instead}.

Broad backoff-plus-yield had mixed Wasm diagnostics: the same binary's first
debug96 observation was slower, later controls were near27 or faster. It
consistently recovered nativew1-96. This supports fresh PGO testing, not a claim
of qualification. Candidate28 selects that simpler variant plus all-ELF empty
checks. Removed unused architecture argument frombuild_primed_route_pool and
all callers. No new public or user-facing policy switches.

## Candidate 28 qualification and candidate 29 revision

All correctness checks and six fixed backend diagnostics passed, including
152RISC-V cells and24wideWasm cells. Native48cells at12/24samples passed all
instruction guards, butw10/t32 slowed in bothpasses: primary1.01875
CI[1.00205,1.03262], confirmation1.01424CI[1.00049,1.03189].
No fullWasm/RISC28qualification was launched. Native musl16/32 warnings did
not meet the two-pass loss rule; those observations remain available.

Candidate29 restores native<=32 original remote stealing policy. Rather than
skipping empty victims there, ordinary steals now reuse the same rotated
three-slice traversal already used by the empty-check path. One const-generic
steal function implements both policies; false still attempts every victim.
Random victim order, self-exclusion and retries are unchanged. Wide backoff
from28 remains. The primed-pool architecture argument is meaningful again and
is restored consistently. No new public policy switch was added.

## Probe30 fast decoder and shared two-direct search
Fixed20cells12samples before/29/once/fast completed; source+binary identities, runtime/output identity and governor restoration retained in fast-probe30. Bulk-bounds discarded Reader passed103Wasm units but FAILED Rust collections instruction guards (~19.63M vs17.39M t1,19.84M vs17.59M auto), and was fully reverted. Do not qualify it. Shared short_direct_search retained for eager two-direct-input Wasm: comdat96 fast10.545ms vs29 11.032 / once10.969; screening only. GP16K96 flat/worse12.992/12.854/13.029ms. Native controls mixed, no instruction flags infast. Candidate29 control comdat96 instructionflag preserved.
Next experiment factors existing SectionRemapper deletion query from base-register walk, reuses it in high-part indexing; tests extend interleaved deletion-only/full/backtracking semantics.

## Probe30 remap completed
20cells12samples, before/29/fast/remap, runtime and output hashes verified, allremap instruction guards pass. GP16K96 candidate29 12.923ms/99.97Minstructions, fast12.751/33.38M, remap12.551/32.12M. Remap change cuts~1.26Minstructions vsfast; screening only. c64release32 wall8.69 vsbefore8.32 remains concerning despite instructions44.36M vsbefore50.53M. CoreRust instructions restored17.27M vsbefore17.39M after decoder revert. Retain OnceLock, capacity64, sharedWasmshortdirect, remap split for freshPGO30 qualification. Removed now-unused direct bald-pool crossbeam-utils dependency; Rayon still uses it transitively.

## Explicit stopping condition clarified with user
A complete fixed campaign must show every supported external rival comparison a win in both24/48sample passes (95% paired CI upper<1), all correctness/output/instruction guards, no two-pass timing losses against older Bald in native/Wasm/RISC. Unavailable stays unavailable. Completion alone is not acceptance. Scratch accept30.py now implements final checks after full campaign+audit, produces acceptance30.json/nonzero when unresolved. Do not modify production scripts during frozen campaign. Current30t1 has two confirmedbeforelosses (core-data-16mib,rust-collections), so30 cannot yet satisfy finalacceptance. t1/t4/t8 all external supportedcomparisonswins andallguards clear;16underway.

## Workflow correction and bounded probe31 (rejected)
User complained excessive benchmarking. Stopped broadRISC30 (t1 19primary/13confirmation) withSIGINT, preservedallrecords, verifiedallgovernors restored. Wasm30completedall424guards andALLsupportedexternalwins;native30passed. Superseded overlybroadallrivals/zerotinyoldBald gate accept30.py; primarygoalWild+Reld withcorrectness/materialregressionprotection. Fullmatrixonlyfinalvalidation, NOTeachhypothesis.
ProfileONLYmostlydead48:64linksperarm cycles, alloutputhashescheck. Totalcycles582Mbefore/401M30;main26.0M/22.9M. Usefulworkdecreased, idle/wakeupdominates. Threephase traces retained(notqualification). Probe31 reusedexistingTopologySnapshot tospinstartup onphysicalcapacity andparkoversubscribed. Builtwith30profile diagnosticONLY (noPGOretrain/fullgrid);pool3unitspass. Sixcells,sixsamples,allruntime/output/instructionguards pass. Mostlydead48 worsened30 9.371ms->probe9.650 andinstructions98.87M->121.89M;mostlydead96 12.954->13.473;GP16K96 12.187->12.472. REJECTED,all31productionchangesfullyreverted;sourcekey30verified. Diagnostic30fasterthanold onmostlydead DOESNOTerase earlierformalregression. No jobsremain.

## Focused completion checks (2026-09-17)

Candidate 30 production source remains unchanged after probe 31 was reverted. A bounded 64-link cycle profile of Wasm large-code-below/32 found 286.36M sampled cycles/link for older Bald and 290.52M for candidate 30; clear_page_erms accounted for 28.74% and 27.83%. This did not identify an extra parser/copy cost or justify a wait-policy change. Existing formal older-Bald losses remain unresolved.

One predeclared five-case RISC-V diagnostic (12 samples, one RSS measurement per arm) covered GP16K/96, cpp-static/8 and /32, and C64 release/debug/32 against older Bald, Wild, Wild PGO, Reld, Mold and LLD. All runtime checks, Bald output identity and instruction/output guards passed. Candidate 30 medians were lower than every external comparator in these five cases; this is diagnostic evidence, not new two-pass qualification. C64 release remained 2.2% slower than older Bald. See focused-final30/results.json.

Publication separates completed Wasm30, native30 and RISC-V29 qualification, interrupted RISC-V30, and diagnostics. The rejected startup experiment is absent from production source. No full matrix was restarted. Material Wasm older-Bald losses and full RISC-V30 qualification remain open; accept30.py's abandoned all-rivals/no-small-regression criterion is superseded.
