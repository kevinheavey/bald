use crate::Reference;
use bald_failure::Failure;
fn key(row: &Reference) -> (u32, u32) {
    (row.section, row.ordinal)
}
pub fn merge(rows: &mut Vec<Reference>, mut additions: Vec<Reference>) -> Result<(), Failure> {
    if additions.is_empty() {
        return Ok(());
    }
    additions.sort_unstable_by_key(key);
    if rows.windows(2).any(|r| key(&r[0]) >= key(&r[1])) || additions.windows(2).any(|r| key(&r[0]) == key(&r[1])) {
        return Err(Failure::Malformed);
    }
    let mut result = Vec::with_capacity(rows.len().checked_add(additions.len()).ok_or(Failure::DoesNotFit)?);
    let mut old = rows.iter().peekable();
    for new in additions {
        while old.peek().is_some_and(|row| key(row) < key(&new)) {
            result.push(old.next().ok_or(Failure::Malformed)?.clone());
        }
        if old.peek().is_some_and(|row| key(row) == key(&new)) {
            return Err(Failure::Malformed);
        }
        result.push(new);
    }
    result.extend(old.cloned());
    *rows = result;
    Ok(())
}
