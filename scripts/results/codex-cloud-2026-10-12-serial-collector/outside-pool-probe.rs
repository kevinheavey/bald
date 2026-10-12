use anyhow::Result;
use rayon::iter::{IntoParallelIterator,ParallelIterator};
fn original_collect<T, I>(iter: I) -> Result<Vec<T>>
where
    I: rayon::iter::IndexedParallelIterator<Item = Result<T>>,
    T: Send,
{
    let tmp: Vec<Result<T>> = iter.collect();
    let mut out = Vec::with_capacity(tmp.len());
    for r in tmp {
        out.push(r?);
    }
    Ok(out)
}


fn main() -> Result<()> {
 assert!(rayon::current_thread_index().is_none());
 let expected = original_collect((0..257).into_par_iter().map(|_| Ok(rayon::current_thread_index())))?;
 let actual = bald_input_storage::par_collect_ok((0..257).into_par_iter().map(|_| Ok(rayon::current_thread_index()))).unwrap();
 assert!(expected.iter().all(|v| *v == Some(0)));
 assert_eq!(actual, expected);
 println!("Outside-pool one-worker callback context matches the original collector for all 257 items");
 Ok(())
}
