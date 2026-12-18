#[derive(Default)]
pub struct RegionChecks {
    exhausted: Vec<bool>,
    failures: Vec<String>,
}
impl RegionChecks {
    /// Match GNU's first failing section per region, then report final totals.
    fn check(&mut self, region: &Region, index: usize, section: &[u8]) {
        let end = u128::from(region.origin) + u128::from(region.length);
        if u128::from(region.cursor) <= end {
            return;
        }
        if self.exhausted.len() <= index {
            self.exhausted.resize(index + 1, false);
        }
        if !self.exhausted[index] {
            self.exhausted[index] = true;
            self.failures.push(format!(
                "section `{}' will not fit in region `{}'",
                String::from_utf8_lossy(section),
                region.name
            ));
        }
    }
    pub fn place(
        &mut self,
        region: &mut Region,
        index: usize,
        section: &[u8],
        (address, size): (u64, u64),
        (advances, overlay, lld): (bool, bool, bool),
    ) -> Result<()> {
        if !lld {
            check_start(region, address, section)?;
        }
        if advances {
            // The region continues after this section, wherever it was put,
            // as in GNU ld: LLD kept the highest end seen so far, so a
            // section placed below an earlier one reported a spurious
            // overflow (LLD #47197).
            // LLD's region also grows by a section placed outside it (below
            // it: ITCM at 0 in FLASH), from wherever its cursor stands.
            let inside = (region.origin..=region.origin.saturating_add(region.length)).contains(&address);
            region.cursor = if lld && !inside {
                region.cursor.max(address).saturating_add(size)
            } else {
                address.saturating_add(size).max(if overlay { region.cursor } else { 0 })
            };
        } else if !lld {
            region.cursor = region.cursor.max(address);
        }
        self.check(region, index, section);
        Ok(())
    }
    pub fn finish(mut self, regions: &[Region], defer: bool) -> Result<()> {
        if defer {
            return Ok(());
        }
        if self.failures.is_empty() {
            return Ok(());
        }
        for region in regions {
            let end = u128::from(region.origin) + u128::from(region.length);
            if u128::from(region.cursor) > end {
                self.failures.push(format!(
                    "region `{}' overflowed by {} bytes",
                    region.name,
                    u128::from(region.cursor) - end
                ));
            }
        }
        Err(bald_error::invalid_invocation(format!("linker script: {}", self.failures.join("\n"))))
    }
}
/// An address below the region is invalid even if its end would fit.
fn check_start(region: &Region, address: u64, section: &[u8]) -> Result<()> {
    if address < region.origin {
        return Err(bald_error::invalid_invocation(format!(
            "linker script: address {address:#x} of section `{}' is not within region `{}'",
            String::from_utf8_lossy(section),
            region.name
        )));
    }
    Ok(())
}

/// RISC-V alignment/call relaxation can shrink a provisional MEMORY overflow.
/// Reject exhaustion only after the final layout has applied its deletions.
pub fn check_spent(regions: &[bald_layout_script_types::MemoryRegionUsage]) -> Result<()> {
    let failures: Vec<_> = regions
        .iter()
        .filter(|r| r.used > r.length)
        .map(|r| format!("region `{}` overflowed by {} bytes", r.name, r.used - r.length))
        .collect();
    if !failures.is_empty() {
        return Err(bald_error::invalid_invocation(format!("linker script: {}", failures.join("\n"))));
    }
    Ok(())
}
