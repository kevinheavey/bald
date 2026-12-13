use super::{ExpandedWorkload, MAX_THREADS, PRODUCTION, SinglePoolWorkload, Workload};

fn workload() -> Workload {
    let command_inputs = kani::any();
    // This count comes from a slice. usize::MAX is the disabled gate
    // sentinel in the wide post-expansion route.
    kani::assume(command_inputs <= isize::MAX as usize);
    Workload { command_inputs, estimated_bytes: kani::any() }
}

fn capacity() -> usize {
    let n = kani::any();
    kani::assume(n > 0 && n <= MAX_THREADS);
    n
}

#[kani::proof]
fn automatic_expansion_respects_capacity_and_volume() {
    let shape = workload();
    let n = shape.command_inputs;
    let cap = capacity();
    let bytes: u64 = kani::any();
    let units: usize = kani::any();
    let route = PRODUCTION.automatic_route(shape, cap);
    let estimate = shape.estimated_bytes.unwrap_or(0);
    let dense = n >= 512 && (estimate == u64::MAX || estimate / 4096 >= n as u64);
    let moderate = (300..500).contains(&n);
    let large = estimate >= 24 << 20;
    let admitted = if large { n >= 16 && !moderate && !dense } else { moderate };
    assert!(route.is_some() == (cap >= 12 && admitted));
    if let Some(plan) = route {
        assert!(plan.bootstrap_workers == 8);
        assert!(plan.post_workers == if large { 12 } else { 8 });
        assert!(plan.post_workers <= cap);
        assert!(plan.late_post.is_some() == (cap >= 16));
        if let Some(late) = plan.late_post {
            let threshold = if large {
                1 << 30
            } else if n >= 336 {
                64 << 20
            } else {
                256 << 20
            };
            let widen = late.applies(n, units, bytes);
            assert!(widen == (units >= 1024 && bytes >= threshold));
            assert!(late.workers == 16 && late.workers <= cap);
            kani::cover!(large && units == 1024 && bytes == 1 << 30 && widen, "wide volume boundary");
            kani::cover!(!large && n == 336 && bytes == 64 << 20 && widen, "narrow fan-in boundary");
            kani::cover!(!large && n == 335 && bytes == 256 << 20 && widen, "narrow volume boundary");
        }
    }
    kani::cover!(cap == 11 && admitted && route.is_none(), "capacity too small");
    kani::cover!(cap == 12 && route.is_some() && large, "minimum wide capacity");
    kani::cover!(dense && cap == 16 && large, "dense fallback");
    kani::cover!(shape.estimated_bytes.is_none() && route.is_some(), "unknown volume");
}

#[kani::proof]
fn fallback_and_explicit_widths_stay_within_budget() {
    let shape = workload();
    let cap = capacity();
    let policy = PRODUCTION;
    let full = policy.cap_default_workers(cap, kani::any());
    let single = SinglePoolWorkload { workload: shape, two_direct_files: kani::any(), small_dynamic_link: kani::any() };
    let workers = policy.single_workers(single, full);
    assert!(workers > 0 && workers <= full && full <= cap);
    let expanded = ExpandedWorkload { command_inputs: shape.command_inputs, units: kani::any(), bytes: kani::any() };
    let next = policy.expanded_refinement(workers, expanded, cap);
    if let Some(wider) = next {
        assert!(workers <= 4 && workers < wider && wider <= cap);
        assert!(expanded.units >= 512 && expanded.bytes >= 64 << 20);
        kani::cover!(wider == 12 && shape.command_inputs < 96, "archive expansion");
        kani::cover!(wider == 16, "large expansion");
    }
    let explicit = policy.explicit_wide_route(Some(cap), shape);
    let n = shape.command_inputs;
    assert!(explicit.is_some() == (n >= 64 && cap > if n < 512 { 64 } else { 32 }));
    if let Some(plan) = explicit {
        assert!(plan.bootstrap_workers > 0 && plan.bootstrap_workers <= plan.post_workers);
        assert!(plan.post_workers <= cap && plan.late_post.is_none());
        kani::cover!(n == 512 && cap == 33 && plan.post_workers == 33, "restore explicit width");
    }
    kani::cover!(workers == 1 && cap == 1, "single worker");
    kani::cover!(full == 24 && cap == MAX_THREADS, "SMT ceiling");
}
