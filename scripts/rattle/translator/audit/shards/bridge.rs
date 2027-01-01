#[link(name = "host")]
unsafe extern "C" {
    fn shards_open(n: usize, trace: bool);
    fn shards_width() -> usize;
    fn shards_close();
    fn shards_trace(out: *mut usize);
    fn shards_sections(
        bounds: *const usize,
        count: usize,
        order: *mut usize,
        capacity: usize,
        context: usize,
        job: extern "C" fn(usize, usize) -> u64,
    ) -> usize;
    fn shards_pair(context: usize, job: extern "C" fn(usize, usize) -> u64);
    fn shards_block(enter: bool);
    fn shards_swap(
        dst: *mut u8,
        len: usize,
        width: usize,
        context: usize,
        job: extern "C" fn(usize, usize, usize, usize) -> u64,
    );
    fn shards_encode(
        src: *const u8,
        len: usize,
        width: usize,
        context: usize,
        job: extern "C" fn(usize, usize, usize, usize) -> u64,
    );
    fn shards_execute(
        src: *const u8,
        len: usize,
        out: *mut u8,
        capacity: usize,
        width: usize,
        bounds: *const usize,
        count: usize,
        sums: *mut u32,
        combine: bool,
        context: usize,
        job: extern "C" fn(usize, usize, usize, usize, usize, usize) -> u64,
    ) -> bool;
}

pub fn open_pool(n: usize, trace: bool) {
    unsafe { shards_open(n, trace) }
}

pub fn pool_width() -> usize {
    unsafe { shards_width() }
}

pub fn close_pool() {
    unsafe { shards_close() }
}

pub fn read_trace(output: &mut [usize]) {
    assert_eq!(output.len(), 11);
    unsafe { shards_trace(output.as_mut_ptr()) }
}

pub fn execute_shards(
    input: &[u8],
    out: &mut [u8],
    width: usize,
    bounds: &[usize],
    sums: &mut [u32],
    combine: bool,
    context: usize,
    job: extern "C" fn(usize, usize, usize, usize, usize, usize) -> u64,
) -> bool {
    assert!(width > 0 && bounds.len().is_multiple_of(2));
    let count = bounds.len() / 2;
    assert_eq!(count, out.len().div_ceil(width));
    assert_eq!(sums.len(), if combine { count } else { 0 });
    // All slices remain borrowed until every job has returned. The host
    // splits the output with Par::chunks_mut and never retains a pointer.
    unsafe {
        shards_execute(
            input.as_ptr(),
            input.len(),
            out.as_mut_ptr(),
            out.len(),
            width,
            bounds.as_ptr(),
            count,
            sums.as_mut_ptr(),
            combine,
            context,
            job,
        )
    }
}

pub fn encode_shards(
    input: &[u8],
    width: usize,
    context: usize,
    job: extern "C" fn(usize, usize, usize, usize) -> u64,
) {
    assert!(width > 0);
    unsafe { shards_encode(input.as_ptr(), input.len(), width, context, job) }
}

pub fn grouped_sections(
    bounds: &[usize],
    order: &mut [usize],
    context: usize,
    job: extern "C" fn(usize, usize) -> u64,
) -> usize {
    assert!(bounds.len().is_multiple_of(2));
    let count = bounds.len() / 2;
    let selected = unsafe { shards_sections(bounds.as_ptr(), count, order.as_mut_ptr(), order.len(), context, job) };
    assert!(selected <= order.len());
    selected
}

pub fn read_pair(context: usize, job: extern "C" fn(usize, usize) -> u64) {
    unsafe { shards_pair(context, job) }
}

pub fn mark_blocking(enter: bool) {
    unsafe { shards_block(enter) }
}

pub fn swap_chunks(
    bytes: &mut [u8],
    width: usize,
    context: usize,
    job: extern "C" fn(usize, usize, usize, usize) -> u64,
) {
    assert!(width > 0);
    unsafe { shards_swap(bytes.as_mut_ptr(), bytes.len(), width, context, job) }
}
