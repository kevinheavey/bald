//! Archive arrival positions across inputs dropped before claiming.

/// Keep original arrival frontiers after unclaimed IR inputs are removed.
pub(super) fn remap_arrivals(deferred: &[(usize, usize)], positions: &[Option<usize>]) -> Vec<(usize, usize)> {
    if deferred.is_empty() {
        return Vec::new();
    }
    let mut retained = 0;
    let mut frontiers = Vec::with_capacity(positions.len() + 1);
    for position in positions {
        frontiers.push(retained);
        retained += usize::from(position.is_some());
    }
    frontiers.push(retained);
    deferred
        .iter()
        .filter_map(|&(member, at)| {
            let member = positions.get(member).copied().flatten()?;
            let at = positions.get(at).copied().flatten().unwrap_or(frontiers[at.min(positions.len())]);
            Some((member, at))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deferred_arrivals_remap_removed_inputs_and_the_final_boundary() {
        let positions = [Some(0), None, Some(1), None, Some(2)];
        assert_eq!(remap_arrivals(&[(0, 2), (0, 3), (2, 5), (1, 4)], &positions), [(0, 1), (0, 2), (1, 3)]);
    }
}
