use bald_input_types::InputSectionId;
use bald_output_apply_types::settle_empty_jobs;
use bald_output_apply_types::{Job, OutputRange};

fn job(start: usize, len: usize) -> Job {
    // SAFETY: test ranges are only compared, never written through.
    Job {
        section: InputSectionId::from_usize_unchecked(0, 1),
        output: unsafe { OutputRange::new_unchecked(start, len) },
        addr: 0,
    }
}

fn ranges(jobs: &[Job]) -> Vec<(usize, usize)> {
    jobs.iter().map(|job| (job.output.start(), job.output.end())).collect()
}

#[test]
fn an_empty_job_sorted_after_its_tie_moves_to_where_that_job_ends() {
    // The emptied input and the next one share offset 8; the sort put the
    // non-empty one first.
    let mut jobs = [job(0, 8), job(8, 8), job(8, 0), job(16, 8)];
    settle_empty_jobs(&mut jobs, 0);
    assert_eq!(ranges(&jobs), [(0, 8), (8, 16), (16, 16), (16, 24)]);
}

#[test]
fn ordered_jobs_and_empty_jobs_in_place_are_left_alone() {
    let mut jobs = [job(4, 0), job(4, 8), job(12, 0), job(12, 4)];
    settle_empty_jobs(&mut jobs, 4);
    assert_eq!(ranges(&jobs), [(4, 4), (4, 12), (12, 12), (12, 16)]);
}
